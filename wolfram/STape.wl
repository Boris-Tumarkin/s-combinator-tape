(* ::Package:: *)

(* STape.wl

   Wolfram Language port of the construction in "A tape in pure S reduction"
   (technical draft, 12 December 2026).

   What is here
     encoder    SLibrary, SEncode          input word  ->  S initial condition P[X]
     evolution  SInnermostStep             one parallel innermost tick on a raw expression
                STick                      the same tick on the shared term store
                SDirectedRun               innermost contractions fired only where the reading needs them
     detector   SDetector, SDetect         a finite bottom-up tree automaton on a raw snapshot
                                           (plain: section 5; guarded: section 7)
     witness    SWitnessRun                a finite reduct that the guarded detector accepts
     example    SOuterStepExample          one step outside innermost order fools the plain detector
     decoder    SReadTrace, SDecodeOutput  read-only path reading of the transitions and the output
     compiler   STuringCompile             Turing machine table -> finite control for the detector

   The S initial condition depends on the tape alphabet and the input word only.
   The machine's transition table is used by the detector and the decoder only.

   Scope.  The plain detector (section 5) is for INNERMOST evaluation: a rule fires only when
   its three arguments are normal.  It is not sound for other orders; SOuterStepExample shows
   one outer step that fools it.  The guarded detector (section 7) is sound for every finite
   reduction in any order.  It accepts a witness reduct (SWitnessRun builds one); it need not
   keep accepting after further steps.

   Status: runs in Wolfram Language 15.0.0 (Wolfram Engine, Windows 64-bit).  STapeSelfTest[]
   passes all 68 checks in about one minute (12 December 2026; run_selftest.wls prints them).
   The file is a function-by-function transliteration of stape_ref.py in the same folder.
   That Python twin agrees with the draft's two detectors clause for clause and produced
   every number used in STapeSelfTest.

   Terms.  s is the S combinator; application is f[x]; the rule is s[x_][y_][z_] :> x[z][y[z]].
   Large terms are kept in a store of shared nodes: id 0 is s, every other id n is the
   application of node lft[n] to node rgt[n].  A snapshot after a few crossings has billions
   of leaves as a raw expression but only thousands of distinct nodes. *)

BeginPackage["STape`"];

s::usage = "s is the S combinator. The only rule is s[x_][y_][z_] :> x[z][y[z]].";
SRule::usage = "SRule is the S combinator rule.";
SNormalQ::usage = "SNormalQ[expr] gives True if the raw S expression contains no redex.";
SInnermostStep::usage = "SInnermostStep[expr] fires every innermost redex of a raw S expression once.";
SReset::usage = "SReset[] empties the term store.";
SFromExpression::usage = "SFromExpression[expr] stores a raw S expression and gives its id.";
SToExpression::usage = "SToExpression[id] gives the raw S expression of a stored term.";
SLeafCount::usage = "SLeafCount[id] gives the LeafCount the stored term has as a raw expression.";
SStoreSize::usage = "SStoreSize[] gives the number of distinct nodes in the store.";
STick::usage = "STick[id] gives the stored term after one parallel innermost tick.";
SLibrary::usage = "SLibrary[alphabet] builds the closed values for an alphabet (a list of strings, one per tape symbol).";
SEncode::usage = "SEncode[lib, word] gives the id of the start term P[X] for the input word (a list of strings from the alphabet).";
STuringCompile::usage = "STuringCompile[table] gives <|\"controls\", \"move\", \"table\"|> for a table <|{state, symbol} -> {write, \"L\" or \"R\", next state, output string}|>. States without entries halt.";
SDetector::usage = "SDetector[alphabet, blank, controls, move, start] compiles the halting detector of section 5 (innermost evaluation), a finite tree automaton given as clauses {bit, label, left bit, right bit}. SDetector[alphabet, blank, controls, move, start, True] compiles the guarded detector of section 7 (any reduction order).";
SDetect::usage = "SDetect[det, id] runs the automaton bottom-up on a stored snapshot; True means the machine has halted.";
SReadTrace::usage = "SReadTrace[id, control, move, lib, blank, limit] reads the crossings visible in a snapshot. It never changes the term.";
SDecodeOutput::usage = "SDecodeOutput[table, state, trace] gives the output string of the transitions in a trace.";
SDirectedRun::usage = "SDirectedRun[id, control, move, lib, blank, limit] performs innermost contractions along the reading path and gives <|\"tree\", \"trace\", \"contractions\"|>. The tree is an innermost reduct of the start term.";
SWitnessRun::usage = "SWitnessRun[id, control, move, lib, blank, limit] is SDirectedRun, except that a menu entry that was tried and found incompatible is undone. Every fork arm that is not read stays an untouched redex, which is what the guarded detector asks for.";
SScriptMove::usage = "SScriptMove is the control of a script machine. A control is a list of crossings {side, write, required read}; the empty list halts; a wrong read leads to the control \"loop\", which never halts.";
SOuterStepExample::usage = "SOuterStepExample[] builds, on input 1, a reduct with one contraction that is not innermost. The plain detector accepts a false halt on it and the guarded detector rejects it.";
SIncrementMachine::usage = "SIncrementMachine[] is a Turing machine table that adds one to a binary number.";
STapeSelfTest::usage = "STapeSelfTest[] runs the checks whose expected numbers come from the Python mirror; it gives a list of name -> True or False. It empties the term store first, so ids made earlier become invalid.";

Begin["`Private`"];

(* ------------------------------------------------------------------ raw expressions *)

SRule = s[x_][y_][z_] :> x[z][y[z]];

(* 0, 1, 2: normal, head s with that many arguments.  -1: not normal. *)
arity[s] = 0;
arity[f_[x_]] := With[{a = arity[f]}, If[(a === 0 || a === 1) && arity[x] >= 0, a + 1, -1]];

SNormalQ[e_] := Block[{$RecursionLimit = Infinity}, arity[e] >= 0];

fire[s[a_][b_], z_] := a[z][b[z]];

(* {expression after one parallel innermost tick, arity status before it} *)
tickPair[s] = {s, 0};
tickPair[f_[x_]] := Module[{tf = tickPair[f], tx = tickPair[x], af, ax},
   af = tf[[2]]; ax = tx[[2]];
   Which[
     (af === 0 || af === 1) && ax >= 0, {f[x], af + 1},
     af === 2 && ax >= 0, {fire[f, x], -1},
     True, {tf[[1]][tx[[1]]], -1}]];

SInnermostStep[e_] := Block[{$RecursionLimit = Infinity}, First[tickPair[e]]];

(* ------------------------------------------------------------------ the store *)

SReset[] := (
   Clear[idOf, lft, rgt, ar, tickOf, leafOf, exprOf, stateOf, deltaOf];
   $count = 0; $leafDone = 0; $stateDone = 0; $stateDet = None;
   ar[0] = 0; leafOf[0] = 1; stateOf[0] = 1;
   Null);

SStoreSize[] := $count;

mk[l_Integer, r_Integer] := Module[{v = idOf[l, r], al},
   If[IntegerQ[v], v,
     al = ar[l];
     $count = $count + 1;
     lft[$count] = l; rgt[$count] = r;
     ar[$count] = If[(al === 0 || al === 1) && ar[r] >= 0, al + 1, -1];
     idOf[l, r] = $count]];

(* s[a][b][z] -> a[z][b[z]] at the root of node n *)
contract[n_Integer] := With[{f = lft[n], z = rgt[n]},
   mk[mk[rgt[lft[f]], z], mk[rgt[f], z]]];

tick[n_Integer] := Module[{v = tickOf[n]},
   If[IntegerQ[v], v,
     tickOf[n] = Which[
        ar[n] >= 0, n,
        ar[lft[n]] === 2 && ar[rgt[n]] >= 0, contract[n],
        True, mk[tick[lft[n]], tick[rgt[n]]]]]];

STick[n_Integer] := Block[{$RecursionLimit = Infinity}, tick[n]];

(* children always have smaller ids than their parent, so id order is bottom-up *)
SLeafCount[n_Integer] := (
   Do[leafOf[v] = leafOf[lft[v]] + leafOf[rgt[v]], {v, $leafDone + 1, $count}];
   $leafDone = $count;
   leafOf[n]);

label[n_Integer] := If[n === 0, "-",
   With[{ln = ar[lft[n]] >= 0, rn = ar[rgt[n]] >= 0},
     Which[ln && rn, "-", ln, "R", rn, "L", True, "F"]]];

toExpr[n_Integer] := If[n === 0, s,
   Module[{v = exprOf[n]},
     If[Head[v] =!= exprOf, v, exprOf[n] = toExpr[lft[n]][toExpr[rgt[n]]]]]];

SToExpression[n_Integer] := Block[{$RecursionLimit = Infinity}, toExpr[n]];

fromExpr[s] = 0;
fromExpr[f_[x_]] := mk[fromExpr[f], fromExpr[x]];

SFromExpression[e_] := Block[{$RecursionLimit = Infinity}, fromExpr[e]];

(* ------------------------------------------------------------------ closed values (section 3) *)

box[u_Integer] := mk[0, u];                    (* [u]   = s[u]    *)
pair[u_Integer, v_Integer] := mk[mk[0, u], v]; (* <u,v> = s[u][v] *)
dwrap[v_Integer] := pair[0, v];                (* D(v)  = <s, v>  *)

(* tags (symbol, tail pointer, other pointer); tag number i is position i + 1 *)
tagList[alphabet_List] :=
  Flatten[Table[{c, t, o}, {c, alphabet}, {t, {"L", "R"}}, {o, {"E", "L", "R"}}], 2];

menuOf[{k_}] := k;
menuOf[list_List] := With[{h = Quotient[Length[list], 2]},
   pair[menuOf[Take[list, h]], menuOf[Drop[list, h]]]];

SLibrary[alphabet_List] := Module[{g, b, tags, iv, ks},
   g = pair[box[0], box[0]];
   b = pair[box[0], 0];
   tags = tagList[alphabet];
   iv = NestList[dwrap, pair[g, g], Length[tags] - 1];
   ks = Map[pair[box[pair[b, box[box[#]]]], 0] &, iv];
   <|"P" -> pair[g, menuOf[ks]], "I" -> iv, "tags" -> tags, "alphabet" -> alphabet|>];

(* section 4: the word goes on the right stack, last symbol first *)
SEncode[lib_Association, word_List] := Module[{x = lib["P"], pos},
   Do[
     pos = Position[lib["tags"], {sym, "R", "E"}, {1}][[1, 1]];
     x = dwrap[pair[lib["P"], pair[box[lib["I"][[pos]]], box[x]]]],
     {sym, Reverse[word]}];
   mk[lib["P"], x]];

(* ------------------------------------------------------------------ Turing machines (section 1) *)

(* A control is {state, phase}.  A right move is one crossing.  A left move is the written
   crossing to the right followed by two crossings to the left that write back what they read. *)
STuringCompile[table_Association] := Module[{live, states, move},
   live = Union[Keys[table][[All, 1]]];
   states = Union[live, Values[table][[All, 3]]];
   move[{st_, ph_}] := Which[
      ph > 0, {"L", Function[sym, {sym, {st, ph - 1}}]},
      ! MemberQ[live, st], None,
      True, {"R", Function[sym,
          With[{e = table[{st, sym}]}, {e[[1]], {e[[3]], If[e[[2]] === "L", 2, 0]}}]]}];
   <|"controls" -> Flatten[Table[{st, ph}, {st, states}, {ph, 0, 2}], 1],
     "move" -> move, "table" -> table|>];

SDecodeOutput[table_Association, q0_, trace_List] := Module[{state = {q0, 0}, out = ""},
   Do[
     If[state[[2]] === 0, out = out <> table[{state[[1]], step[[1]]}][[4]]];
     state = step[[2]],
     {step, trace}];
   out];

SIncrementMachine[] := Association[Join[
    Table[{"scan", c} -> {c, "R", "scan", ""}, {c, {"0", "1"}}],
    {{"scan", "_"} -> {"_", "L", "carry", ""}, {"carry", "1"} -> {"0", "L", "carry", ""}},
    Table[{"carry", c} -> {"1", "L", "home", ""}, {c, {"0", "_"}}],
    Table[{"home", c} -> {c, "L", "home", ""}, {c, {"0", "1"}}],
    {{"home", "_"} -> {"_", "R", "print", ""}},
    Table[{"print", c} -> {c, "R", "print", c}, {c, {"0", "1"}}],
    {{"print", "_"} -> {"_", "R", "halt", ""}}]];

(* ------------------------------------------------------------------ the detector (section 5) *)

(* A clause {k, label, l, r} puts bit k on a node whose label matches and whose children
   carry bits l and r.  Bit 0 is true everywhere.  The label of a node says which of its two
   children are not normal: F both, R right only, L left only, - neither. *)
If[! IntegerQ[$detCount], $detCount = 0];

SDetector[alphabet_List, blank_, controls_List, move_, start_, guarded_ : False] := Module[
   {bits = <|"true" -> 0|>, rules = <||>, tags = tagList[alphabet], m, new, put, up, cell, go, back,
    redex = 0, special = 0,
    startBit, root, resume, act, physical, rule, side, dest, w, tail, other, seek, fork,
    symbol, ptr, alt, act2, miss, g, a, jj, size, route},
   m = Length[tags];
   new[key_] := (If[! KeyExistsQ[bits, key], AssociateTo[bits, key -> Length[bits]]]; bits[key]);
   If[guarded, redex = new[{"innermost"}]; special = new[{"cell-witness"}]];
   (* guarded: a fork arm that a clause does not read must be an untouched innermost redex *)
   put[k_, lab_, l0_, r0_] := (
      AssociateTo[rules,
        {k, lab, If[guarded && lab === "F" && l0 === 0, redex, l0],
         If[guarded && lab === "F" && r0 === 0, redex, r0]} -> True];
      Null);
   up[lab_, child_, right_] := Module[{v = new[{"up", lab, child, right}]},
      If[right, put[v, lab, 0, child], put[v, lab, child, 0]];
      v];
   (* exactly cnt right-unary nodes between two forks, with an optional extra R in front *)
   cell[cnt_, target_] := Module[{a1, b1, c1},
      a1 = up["F", target, False];
      Do[a1 = up["R", a1, True], {cnt}];
      b1 = new[{"bare", cnt, target}];
      put[b1, "F", a1, special];     (* guarded: the unread arm of a cell passes the stricter test *)
      c1 = new[{"cell", cnt, target}];
      put[c1, "F", a1, special];
      put[c1, "R", 0, b1];
      c1];
   go[qq_, oo_] := new[{"go", qq, oo}];
   back[qq_, oo_] := new[{"back", qq, oo}];
   startBit = go[start, "R"];
   Do[
     root = go[q, o];
     resume = back[q, o];
     put[resume, "R", 0, up["F", resume, False]];
     act = move[q];
     If[act === None,
       put[root, "F", 0, 0]; put[resume, "F", 0, 0],
       {physical, rule} = act;
       side = If[physical === o, "R", "L"];
       dest = If[physical === "R", "L", "R"];
       Do[
         {w, tail, other} = tags[[i + 1]];
         If[tail =!= side,
           seek = Association[Map[# -> new[{"seek", q, o, i, #}] &, {"L", "R", "E"}]];
           Do[
             fork = new[{"fork", q, o, i, d}];
             put[seek[d], "R", 0, fork];
             If[d === "E", put[fork, "F", seek["E"], 0]];
             Do[
               {symbol, ptr, alt} = tags[[j + 1]];
               If[d === "L", put[fork, "F", seek[alt], cell[j, 0]]];
               If[d === "R" && ptr === other,
                 act2 = rule[symbol];
                 If[act2 =!= None && act2[[1]] === w,
                   g = up["R", up["F", back[act2[[2]], dest], False], True];
                   put[fork, "F", 0, cell[j, g]]]],
               {j, 0, m - 1}];
             miss = rule[blank];
             If[other === "E" && miss =!= None && miss[[1]] === w,
               g = up["R", up["F", back[miss[[2]], dest], False], True];
               put[seek[d], "F", up["R", cell[i, g], True], 0]],
             {d, {"L", "R", "E"}}];
           a = up["F", up["R", up["L", seek[side], False], True], False];
           jj = i; size = m; route = {};
           While[size > 1,
             AppendTo[route, jj >= Quotient[size, 2]];
             If[Last[route],
               jj = jj - Quotient[size, 2]; size = size - Quotient[size, 2],
               size = Quotient[size, 2]]];
           Do[a = up["F", a, rt], {rt, Reverse[route]}];
           put[root, "F", 0, a];
           put[resume, "F", 0, a]],
         {i, 0, m - 1}]],
     {q, controls}, {o, {"L", "R"}}];
   $detCount = $detCount + 1;
   <|"id" -> $detCount, "bits" -> bits, "rules" -> Keys[rules], "start" -> startBit,
     "guarded" -> guarded, "redex" -> redex, "special" -> special,
     "byLabel" -> Association[Table[
        lab -> Cases[Keys[rules], {k_, lab, l_, r_} :> {2^k, 2^l, 2^r}],
        {lab, {"F", "R", "L"}}]]|>];

(* transition function of the automaton on bit vectors, kept as integers *)
delta[det_Association, lab_String, left_Integer, right_Integer] :=
  Module[{v = deltaOf[lab, left, right]},
   If[IntegerQ[v], v,
     deltaOf[lab, left, right] = Fold[
        If[BitAnd[left, #2[[2]]] != 0 && BitAnd[right, #2[[3]]] != 0, BitOr[#1, #2[[1]]], #1] &,
        1, det["byLabel"][lab]]]];

(* State of a node whose two children are normal.  The guarded detector marks an innermost
   redex <a,b>.z (flag IR) and the stricter form with a = s or a = s[x], z = <u,v>, u a pair
   (flag IR+).  These are local arity tests; no subtree is compared with another. *)
localState[det_Association, v_Integer] := Module[{f = lft[v], z = rgt[v], st = 1},
   If[det["guarded"] && ar[f] === 2 && ar[z] >= 0,
     st = BitOr[st, 2^det["redex"]];
     If[MemberQ[{0, 1}, ar[rgt[lft[f]]]] && ar[z] === 2 && ar[rgt[lft[z]]] === 2,
       st = BitOr[st, 2^det["special"]]]];
   st];

(* one bottom-up pass over the store; nodes already done for this detector are kept *)
SDetect[det_Association, n_Integer] := Module[{lab},
   If[$stateDet =!= det["id"],
     Clear[stateOf, deltaOf];
     stateOf[0] = 1; $stateDone = 0; $stateDet = det["id"]];
   Do[
     lab = label[v];
     stateOf[v] = If[lab === "-", localState[det, v],
        delta[det, lab, stateOf[lft[v]], stateOf[rgt[v]]]],
     {v, $stateDone + 1, $count}];
   $stateDone = $count;
   BitAnd[stateOf[n], 2^det["start"]] != 0];

(* ------------------------------------------------------------------ the decoder: read-only path reading *)

at[v_Integer, k_String] :=
  If[v =!= 0 && label[v] === k, {lft[v], rgt[v]}, Throw[Null, "early"]];

menuPath[v_Integer, i0_Integer, m_Integer] := Module[{x, i = i0, size = m, lr},
   x = at[v, "F"][[2]];
   While[size > 1,
     lr = at[x, "F"];
     If[i < Quotient[size, 2],
       x = lr[[1]]; size = Quotient[size, 2],
       x = lr[[2]]; i = i - Quotient[size, 2]; size = size - Quotient[size, 2]]];
   x = at[x, "F"][[1]];
   x = at[x, "R"][[2]];
   at[x, "L"][[1]]];

(* gives {tag number, node of the call G . <V, W>} *)
readCell[v0_Integer, m_Integer] := Module[{v = v0, j = 0, result = None},
   If[label[v] === "R", v = at[v, "R"][[2]]];
   v = at[v, "F"][[1]];
   While[result === None && j < m,
     If[label[v] === "F",
       result = {j, at[v, "F"][[1]]},
       v = at[v, "R"][[2]]; j = j + 1]];
   If[result === None, Throw[Null, "early"]];
   result];

(* gives {symbol read, pointer to the rest of that stack, node of the call G . A'} *)
seekTop[v0_Integer, side0_String, tags_List, blank_] :=
  Module[{v = v0, side = side0, found = None, a, lr, cellRes, tag, g, w},
   While[found === None && label[v] =!= "F",
     a = at[v, "R"][[2]];
     lr = at[a, "F"];
     If[side =!= "E",
       cellRes = readCell[lr[[2]], Length[tags]];
       tag = tags[[cellRes[[1]] + 1]];
       If[side === "R",
         found = {tag[[1]], tag[[2]], cellRes[[2]]},
         side = tag[[3]]]];
     If[found === None, v = lr[[1]]]];
   If[found =!= None,
     found,
     g = at[v, "F"][[1]];
     w = at[g, "R"][[2]];
     {blank, "E", readCell[w, Length[tags]][[2]]}]];

restartPath[g_Integer] := Module[{a, v},
   a = at[g, "R"][[2]];
   v = at[a, "F"][[1]];
   While[label[v] =!= "F",
     v = at[v, "R"][[2]];
     v = at[v, "F"][[1]]];
   v];

(* gives None or {next machine boundary, symbol read, next control} *)
crossingStep[v_Integer, side_String, rule_, tags_List, blank_] :=
  Module[{result = None, i = 0, m = Length[tags], w, tail, other, attempt},
   While[result === None && i < m,
     {w, tail, other} = tags[[i + 1]];
     If[tail =!= side,
       attempt = Catch[
          Module[{x, found, action},
           x = menuPath[v, i, m];
           found = seekTop[x, side, tags, blank];
           action = rule[found[[1]]];
           If[found[[2]] =!= other || action === None || action[[1]] =!= w,
             None,
             {restartPath[found[[3]]], found[[1]], action[[2]]}]],
          "early", None &];
       If[attempt =!= None, result = attempt]];
     i = i + 1];
   result];

SReadTrace[v0_Integer, control0_, move_, lib_Association, blank_, limit_Integer] :=
  Module[{v = v0, control = control0, orient = "R", out = {}, done = False,
    command, physical, rule, side, ans, tags = lib["tags"]},
   While[! done && Length[out] < limit,
     command = move[control];
     If[command === None,
       done = True,
       {physical, rule} = command;
       side = If[physical === orient, "R", "L"];
       ans = crossingStep[v, side, rule, tags, blank];
       If[ans === None,
         done = True,
         v = ans[[1]]; control = ans[[3]];
         AppendTo[out, {ans[[2]], ans[[3]]}];
         orient = If[physical === "R", "L", "R"]]]];
   <|"trace" -> out, "boundary" -> v, "control" -> control,
     "halted" -> (move[control] === None && label[v] === "F")|>];

(* ------------------------------------------------------------------ directed innermost evaluation *)

(* A complete parallel tick grows the whole tree of possible tape operations: the first
   crossing needs about 30 ticks and 10^8 leaves.  SDirectedRun fires innermost redexes only
   on the path the reading follows.  Every step is an innermost contraction, so the result
   is an innermost reduct of the start term (an unfair one).  Paths are lists of 1 (left)
   and 2 (right) below the current machine boundary $t. *)

subAt[t_Integer, path_List] := Fold[If[#2 === 1, lft[#1], rgt[#1]] &, t, path];

replaceAt[t_Integer, path_List, new_Integer] := If[path === {}, new,
   If[First[path] === 1,
     mk[replaceAt[lft[t], Rest[path], new], rgt[t]],
     mk[lft[t], replaceAt[rgt[t], Rest[path], new]]]];

innermostPath[x0_Integer] := Module[{x = x0, p = {}, more = True},
   While[more,
     Which[
       ar[lft[x]] < 0, AppendTo[p, 1]; x = lft[x],
       ar[rgt[x]] < 0, AppendTo[p, 2]; x = rgt[x],
       True, more = False]];
   p];

labelAt[path_List] := label[subAt[$t, path]];

fireAt[path_List] := (
   $t = replaceAt[$t, path, contract[subAt[$t, path]]];
   $fired = $fired + 1;
   Null);

expectAt[path_List, lab_String] := Module[{ok = False, tries = 0, x, cur},
   While[! ok,
     x = subAt[$t, path];
     If[x === 0 || ar[x] >= 0, Throw[Null, "early"]];
     cur = label[x];
     Which[
       cur === lab, ok = True,
       cur === "-", fireAt[path],
       cur === "L" && lab === "R", fireAt[Join[path, {1}, innermostPath[lft[x]]]],
       True, Throw[Null, "early"]];
     tries = tries + 1;
     If[tries > 40, Throw[Null, "early"]]];
   Null];

settleAt[path_List] := Module[{k = 0, x, more = True},
   While[more && k < 4,
     x = subAt[$t, path];
     If[x === 0 || ar[x] >= 0 || label[x] =!= "-",
       more = False,
       fireAt[path]; k = k + 1]];
   Null];

devMenu[path0_List, i0_Integer, m_Integer] := Module[{p = path0, i = i0, size = m},
   expectAt[p, "F"];
   p = Append[p, 2];
   While[size > 1,
     expectAt[p, "F"];
     If[i < Quotient[size, 2],
       p = Append[p, 1]; size = Quotient[size, 2],
       p = Append[p, 2]; i = i - Quotient[size, 2]; size = size - Quotient[size, 2]]];
   expectAt[p, "F"];
   p = Append[p, 1];
   expectAt[p, "R"];
   p = Append[p, 2];
   expectAt[p, "L"];
   Append[p, 1]];

devCell[path0_List, m_Integer] := Module[{p = path0, j = 0, result = None},
   settleAt[p];
   If[labelAt[p] === "R", p = Append[p, 2]; settleAt[p]];
   expectAt[p, "F"];
   p = Append[p, 1];
   While[result === None && j < m,
     settleAt[p];
     If[labelAt[p] === "F",
       result = {j, Append[p, 1]},
       expectAt[p, "R"]; p = Append[p, 2]; j = j + 1]];
   If[result === None, Throw[Null, "early"]];
   result];

devSeek[path0_List, side0_String, tags_List, blank_] :=
  Module[{p = path0, side = side0, found = None, atBase = False, a, cellRes, tag, g},
   While[found === None && ! atBase,
     settleAt[p];
     If[labelAt[p] === "F",
       atBase = True,
       expectAt[p, "R"];
       a = Append[p, 2];
       expectAt[a, "F"];
       If[side =!= "E",
         cellRes = devCell[Append[a, 2], Length[tags]];
         tag = tags[[cellRes[[1]] + 1]];
         If[side === "R",
           found = {tag[[1]], tag[[2]], cellRes[[2]]},
           side = tag[[3]]]];
       If[found === None, p = Append[a, 1]]]];
   If[found =!= None,
     found,
     g = Append[p, 1];
     expectAt[g, "R"];
     {blank, "E", devCell[Append[g, 2], Length[tags]][[2]]}]];

devRestart[g_List] := Module[{v, atBase = False},
   expectAt[g, "R"];
   expectAt[Append[g, 2], "F"];
   v = Join[g, {2, 1}];
   While[! atBase,
     settleAt[v];
     If[labelAt[v] === "F",
       atBase = True,
       expectAt[v, "R"];
       expectAt[Append[v, 2], "F"];
       v = Join[v, {2, 1}]]];
   v];

$rollback = False;

(* gives {path of the next machine boundary, symbol read, next control} *)
devCrossing[side_String, rule_, tags_List, blank_] :=
  Module[{m = Length[tags], opposite, probe, x, found, action, i, t0 = $t, fired0 = $fired},
   opposite = If[side === "R", "L", "R"];
   probe = First[Select[Range[0, m - 1], tags[[# + 1, 2]] =!= side &]];
   x = devMenu[{}, probe, m];
   found = devSeek[x, side, tags, blank];
   action = rule[found[[1]]];
   If[action === None, Throw[Null, "early"]];
   i = Position[tags, {action[[1]], opposite, found[[2]]}, {1}][[1, 1]] - 1;
   If[i =!= probe,
     If[$rollback, $t = t0; $fired = fired0];
     x = devMenu[{}, i, m];
     found = devSeek[x, side, tags, blank]];
   {devRestart[found[[3]]], found[[1]], action[[2]]}];

SDirectedRun[start_Integer, control0_, move_, lib_Association, blank_, limit_Integer] :=
  Block[{$RecursionLimit = Infinity, $t = start, $fired = 0},
   Module[{v = start, control = control0, orient = "R", stack = {}, trace = {}, done = False,
     command, physical, rule, side, res, result, tags = lib["tags"]},
    While[! done && Length[trace] < limit,
      command = move[control];
      $t = v;
      If[command === None,
        Catch[expectAt[{}, "F"], "early", Null &];
        v = $t; done = True,
        {physical, rule} = command;
        side = If[physical === orient, "R", "L"];
        res = Catch[devCrossing[side, rule, tags, blank], "early", None &];
        If[res === None,
          v = $t; done = True,
          AppendTo[stack, {$t, res[[1]]}];
          AppendTo[trace, {res[[2]], res[[3]]}];
          v = subAt[$t, res[[1]]];
          control = res[[3]];
          orient = If[physical === "R", "L", "R"]]]];
    result = v;
    Do[result = replaceAt[stack[[k, 1]], stack[[k, 2]], result], {k, Length[stack], 1, -1}];
    <|"tree" -> result, "trace" -> trace, "contractions" -> $fired|>]];

SWitnessRun[start_Integer, control0_, move_, lib_Association, blank_, limit_Integer] :=
  Block[{$rollback = True}, SDirectedRun[start, control0, move, lib, blank, limit]];

(* ------------------------------------------------------------------ script machines, the outer-step example *)

SScriptMove[{}] := None;
SScriptMove["loop"] := {"R", Function[sym, {"0", "loop"}]};
SScriptMove[q_List] := With[{d = q[[1, 1]], wr = q[[1, 2]], need = q[[1, 3]], rest = Rest[q]},
   {d, Function[sym, {wr, If[sym === need, rest, "loop"]}]}];

(* Input 1, blank 0.  The script "pop right, write 0, read 0" is false: the first read is 1.
   Seventeen innermost steps open a stored cell.  Then ONE contraction is made at the cell
   fork while its last operand is not normal.  Ten more innermost steps follow.  The plain
   detector reads the result as a different tag and reports a halt.  The guarded detector
   rejects it, because the unread arm of that fork is no longer an untouched redex. *)
SOuterStepExample[] := Block[{$RecursionLimit = Infinity, $t, $fired = 0},
   Catch[
    Module[{lib, tags, x, fork, cellp, p, inner, q, controls, plain, guard},
     lib = SLibrary[{"0", "1"}];
     tags = lib["tags"];
     $t = SEncode[lib, {"1"}];
     x = devMenu[{}, Position[tags, {"0", "L", "L"}, {1}][[1, 1]] - 1, Length[tags]];
     expectAt[x, "R"];
     fork = Append[x, 2];
     expectAt[fork, "F"];
     cellp = Append[fork, 2];
     expectAt[cellp, "F"];
     expectAt[Append[cellp, 1], "R"];
     inner = $fired;
     fireAt[cellp];                    (* the one step that is not innermost *)
     p = Append[cellp, 1];
     Do[
       expectAt[p, step[[1]]];
       p = Append[p, step[[2]]],
       {step, Transpose[{Characters["RFRFRFRFF"], {2, 1, 2, 1, 2, 1, 2, 1, 1}}]}];
     q = {{"R", "0", "0"}};
     controls = {q, {}, "loop"};
     plain = SDetector[{"0", "1"}, "0", controls, SScriptMove, q];
     guard = SDetector[{"0", "1"}, "0", controls, SScriptMove, q, True];
     <|"plain" -> SDetect[plain, $t], "guarded" -> SDetect[guard, $t], "innerBefore" -> inner,
       "contractions" -> $fired, "leaves" -> SLeafCount[$t], "tree" -> $t|>],
    "early", $Failed &]];

(* ------------------------------------------------------------------ self-test *)

(* Expected numbers come from stape_ref.py (12 December 2026). *)
STapeSelfTest[] := Module[
   {results = {}, check, lib, table, comp, det, start, run, read, lib2, table2, comp2, det2,
    e0, ticks, counts, first, cases, detG, casesG, wits, ex},
   check[name_String, cond_] := (AppendTo[results, name -> TrueQ[cond]]; Null);
   SReset[];

   (* encoder *)
   lib = SLibrary[{"0", "1", "_"}];
   check["alphabet of 3 symbols gives 18 tags", Length[lib["tags"]] === 18];
   check["P has 707 leaves", SLeafCount[lib["P"]] === 707];
   check["start term of the empty word has 1414 leaves", SLeafCount[SEncode[lib, {}]] === 1414];
   check["start term of 101 has 3628 leaves",
     SLeafCount[SEncode[lib, {"1", "0", "1"}]] === 3628];

   (* detector of the increment machine *)
   table = SIncrementMachine[];
   comp = STuringCompile[table];
   det = SDetector[{"0", "1", "_"}, "_", comp["controls"], comp["move"], {"scan", 0}];
   check["increment detector has 4276 flags", Length[det["bits"]] === 4276];
   check["increment detector has 9637 clauses", Length[det["rules"]] === 9637];

   (* directed innermost runs: {word, output, crossings, contractions, leaves of the snapshot} *)
   cases = {{"0", "1", 10, 769, 31535432}, {"1", "10", 14, 1170, 203317812},
     {"10", "11", 15, 1223, 289771794}, {"11", "100", 19, 1545, 1551069690},
     {"101", "110", 20, 1598, 1775825296}};
   Do[
     start = SEncode[lib, Characters[c[[1]]]];
     check["increment " <> c[[1]] <> ": start term is not accepted", ! SDetect[det, start]];
     run = SDirectedRun[start, {"scan", 0}, comp["move"], lib, "_", 10^6];
     check["increment " <> c[[1]] <> ": snapshot is accepted", SDetect[det, run["tree"]]];
     check["increment " <> c[[1]] <> ": output " <> c[[2]],
       SDecodeOutput[table, "scan", run["trace"]] === c[[2]]];
     check["increment " <> c[[1]] <> ": crossings and contractions",
       {Length[run["trace"]], run["contractions"]} === {c[[3]], c[[4]]}];
     check["increment " <> c[[1]] <> ": leaves of the snapshot",
       SLeafCount[run["tree"]] === c[[5]]];
     read = SReadTrace[run["tree"], {"scan", 0}, comp["move"], lib, "_", 10^6];
     check["increment " <> c[[1]] <> ": read-only reading agrees",
       read["trace"] === run["trace"] && read["halted"]],
     {c, cases}];

   (* the guarded detector of section 7 on witnesses: {word, output, crossings, contractions, leaves} *)
   detG = SDetector[{"0", "1", "_"}, "_", comp["controls"], comp["move"], {"scan", 0}, True];
   check["guarded increment detector has 4278 flags and 9637 clauses",
     {Length[detG["bits"]], Length[detG["rules"]]} === {4278, 9637}];
   casesG = {{"0", "1", 10, 444, 17815020}, {"1", "10", 14, 681, 116654480},
     {"11", "100", 19, 899, 893910213}, {"101", "110", 20, 919, 1004522164}};
   wits = Table[
     With[{st0 = SEncode[lib, Characters[cg[[1]]]]},
      {cg, st0, SDirectedRun[st0, {"scan", 0}, comp["move"], lib, "_", 10^6]["tree"],
       SWitnessRun[st0, {"scan", 0}, comp["move"], lib, "_", 10^6]}],
     {cg, casesG}];
   Do[
     check["witness " <> wt[[1, 1]] <> ": guarded detector accepts", SDetect[detG, wt[[4]]["tree"]]];
     check["witness " <> wt[[1, 1]] <> ": guarded detector rejects the run that left probes open",
       ! SDetect[detG, wt[[3]]]];
     check["witness " <> wt[[1, 1]] <> ": guarded detector rejects the start term",
       ! SDetect[detG, wt[[2]]]];
     check["witness " <> wt[[1, 1]] <> ": output, crossings, contractions, leaves",
       {SDecodeOutput[table, "scan", wt[[4]]["trace"]], Length[wt[[4]]["trace"]],
         wt[[4]]["contractions"], SLeafCount[wt[[4]]["tree"]]} === Rest[wt[[1]]]],
     {wt, wits}];
   Do[
     check["witness " <> wt[[1, 1]] <> ": plain detector accepts it too", SDetect[det, wt[[4]]["tree"]]],
     {wt, wits}];
   ex = SOuterStepExample[];
   check["outer-step example: built", AssociationQ[ex]];
   check["outer-step example: plain detector accepts a false halt", ex["plain"] === True];
   check["outer-step example: guarded detector rejects it", ex["guarded"] === False];
   check["outer-step example: 17 innermost steps, one outer step, 10 innermost steps",
     {ex["innerBefore"], ex["contractions"]} === {17, 28}];
   check["outer-step example: 38570 leaves", ex["leaves"] === 38570];

   (* complete parallel innermost ticks on a small case *)
   lib2 = SLibrary[{"0", "1"}];
   table2 = <|{"q", "0"} -> {"0", "R", "halt", "0"}, {"q", "1"} -> {"1", "R", "halt", "1"}|>;
   comp2 = STuringCompile[table2];
   det2 = SDetector[{"0", "1"}, "0", comp2["controls"], comp2["move"], {"q", 0}];
   check["one-step detector has 1028 flags and 1961 clauses",
     {Length[det2["bits"]], Length[det2["rules"]]} === {1028, 1961}];
   e0 = SEncode[lib2, {"1"}];
   counts = {1238, 2074, 3746, 6256, 10438, 17964, 29676, 45984, 71068, 101180, 146388, 209652,
     288814, 398886, 558796, 770466, 1023878, 1332352, 1732018, 2279728, 3014858, 4067014,
     5662896, 7931052, 11082426, 15434520, 21514918, 30375768, 43055296, 60789194, 85682558};
   check["raw expressions: leaf counts of ticks 0 to 8",
     Map[LeafCount, NestList[SInnermostStep, SToExpression[e0], 8]] === Take[counts, 9]];
   check["raw expressions: the tick is a use of the S rule",
     With[{e = SToExpression[e0]}, SInnermostStep[e] === (e /. SRule)]];
   ticks = NestList[STick, e0, 30];
   check["store: leaf counts of ticks 0 to 30", Map[SLeafCount, ticks] === counts];
   first = Position[Map[SDetect[det2, #] &, ticks], True, {1}];
   check["parallel ticks: detector first accepts at tick 30",
     first =!= {} && first[[1, 1]] - 1 === 30];
   read = SReadTrace[Last[ticks], {"q", 0}, comp2["move"], lib2, "0", 10];
   check["parallel ticks: the snapshot at tick 30 reads symbol 1 and halts",
     read["trace"] === {{"1", {"halt", 0}}} && read["halted"] &&
      SDecodeOutput[table2, "q", read["trace"]] === "1"];
   results];

SReset[];
Protect[s];

End[];
EndPackage[];
