import Lean

open Lean

/-- A source-independent fingerprint of the parsed syntax; not an elaborated type. -/
partial def shape : Syntax → Json
  | .missing => .null
  | .atom _ val => .arr #[toJson "atom", toJson val]
  | .ident _ raw _ _ => .arr #[toJson "ident", toJson raw.toString]
  | .node _ kind children => .arr #[toJson kind.toString, .arr (children.map shape)]

def fragment (ctx : Parser.InputContext) (first last : Syntax) : String :=
  match first.getPos?, last.getTailPos? with
  | some start, some stop => (ctx.substring start stop).toString
  | _, _ => ""

def srcLine (ctx : Parser.InputContext) (stx : Syntax) : Nat :=
  (ctx.fileMap.toPosition (stx.getPos?.getD { byteIdx := 0 })).line

def issue (ctx : Parser.InputContext) (stx : Syntax) (reason : String) : Json :=
  Json.mkObj [("line", toJson (srcLine ctx stx)), ("reason", toJson reason)]

-- Keep dotted selectors injective: a literal dot inside a quoted identifier
-- is not a namespace separator. Do not reinterpret it as one.
def namePart? (ident : Syntax) : Option String := do
  guard ident.isIdent
  let .str .anonymous part := ident.getId | none
  guard (!part.isEmpty && !part.contains '.' && part != "_root_")
  return part

def theoremJson (ctx : Parser.InputContext) (decl : Syntax)
    (scope : Option String) : Except String Json := do
  if decl.getKind != ``Parser.Command.declaration then
    throw s!"unsupported command {decl.getKind}"
  if decl[0].getPos?.isSome then
    throw "declaration modifiers, attributes and docstrings are not supported"
  let thm := decl[1]
  if thm.getKind != ``Parser.Command.theorem then
    throw s!"unsupported declaration {thm.getKind}"
  let ident := thm[1][0]
  if !ident.isIdent || thm[1][1].getPos?.isSome then
    throw "unsupported theorem identifier or explicit universe suffix"
  let some leaf := namePart? ident | throw "expected a simple theorem identifier without dots"
  let name := scope.elim leaf (fun ns => ns ++ "." ++ leaf)
  let signature := thm[2]
  let rhs := thm[3]
  if rhs.getKind != ``Parser.Command.declValSimple ||
      rhs[1].getKind != ``Parser.Term.byTactic ||
      rhs[2].getPos?.isSome || rhs[3].getPos?.isSome then
    throw "only plain := by proof bodies without where or termination suffixes are supported"
  return Json.mkObj [
    ("name", toJson name),
    ("line", toJson (srcLine ctx thm)),
    ("statement", toJson (fragment ctx thm[0] signature)),
    ("statement_ast", shape signature),
    ("proof", toJson (fragment ctx rhs rhs)),
    ("proof_ast", shape rhs[1])]

partial def scanCommands (ctx : Parser.InputContext) (env : Environment)
    (start : Parser.ModuleParserState) (initial : MessageLog) : Json := Id.run do
  let mut ps := start
  let mut msgs := initial
  let mut scope : Option String := none
  let mut entries := #[]
  let mut issues := #[]
  repeat
    let (stx, next, nextMsgs) := Parser.parseCommand ctx { env := env, options := {} } ps msgs
    ps := next
    msgs := nextMsgs
    if msgs.hasErrors then
      issues := issues.push (issue ctx stx "parser rejected input in standalone mode")
      break
    if stx.getKind == ``Parser.Command.eoi then
      if let some ns := scope then
        issues := issues.push (issue ctx stx s!"unclosed namespace {ns}")
      break
    if stx.getKind == ``Parser.Command.«namespace» then
      match scope, namePart? stx[1] with
      | none, some ns => scope := some ns
      | _, _ => issues := issues.push (issue ctx stx "expected a single non-nested namespace name")
    else if stx.getKind == ``Parser.Command.«end» then
      match scope, namePart? stx[1][0] with
      | some ns, some closing =>
        if ns == closing then scope := none
        else issues := issues.push (issue ctx stx s!"expected end {ns}")
      | _, _ => issues := issues.push (issue ctx stx "expected a matching named namespace end")
    else
      match theoremJson ctx stx scope with
      | .ok entry => entries := entries.push entry
      | .error reason => issues := issues.push (issue ctx stx reason)
    if Parser.isTerminalCommand stx then
      break
  return Json.mkObj [("theorems", .arr entries), ("unsupported", .arr issues)]

def parseFile (path : String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (loadExts := true) #[{ module := `Init }] {}
  let source ← IO.FS.readFile path
  let ctx := Parser.mkInputContext source path
  let (header, start, messages) ← Parser.parseHeader ctx
  let report :=
    if header.raw.getPos?.isSome || messages.hasErrors then
      Json.mkObj [("theorems", .arr #[]),
        ("unsupported", .arr #[issue ctx header.raw "module headers and imports are not supported"])]
    else
      scanCommands ctx env start messages
  IO.println report.compress


def describeType (type : Expr) : MetaM Json := Meta.forallTelescope type fun fvars conclusion => do
  let binders ← fvars.mapM fun fvar => do
    let localDecl ← Meta.getFVarLocalDecl fvar
    let ty ← Meta.ppExpr localDecl.type
    let role := if ← Meta.isProp localDecl.type then "assumption" else "parameter"
    let mode := match localDecl.binderInfo with
      | .default => "explicit"
      | .implicit => "implicit"
      | .strictImplicit => "strict-implicit"
      | .instImplicit => "instance"
    return Json.mkObj [
      ("name", toJson localDecl.userName.toString), ("type", toJson ty.pretty),
      ("role", toJson role), ("mode", toJson mode)]
  return Json.mkObj [("binders", .arr binders),
    ("conclusion", toJson (← Meta.ppExpr conclusion).pretty)]

def compiledTypes (root moduleName : String) (names : List String) : IO Unit := do
  initSearchPath (← findSysroot) [root]
  let env ← importModules (loadExts := true) #[{ module := Name.mkSimple moduleName }] {}
  let ctx : PPContext := { env }
  let ans ← names.mapM fun name => do
    let some (.thmInfo info) := env.find? ((name.splitOn ".").foldl Name.str .anonymous)
      | throw (IO.userError s!"compiled theorem not found: {name}")
    return (name, ← ctx.runMetaM (describeType info.type))
  IO.println (Json.mkObj ans).compress

unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  match args with
  | [path] => parseFile path
  | "types" :: root :: moduleName :: names => compiledTypes root moduleName names
  | _ => throw (IO.userError "expected an input filename or a checked module and theorem names")
