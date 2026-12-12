/-
Lean 4 formalization of "A tape in pure S reduction" (Proof.md).  README.md in this folder has
the statement table, the differences from the paper's wording and the list of what is not
formalized.  `lake build` checks everything; `lake env lean STape/Audit.lean` prints the axioms.
-/
import STape.Basic
import STape.Lemma0
import STape.Eval
import STape.Lemma1
import STape.Library
import STape.Check
import STape.Status
import STape.Reduct
import STape.Rows
import STape.Lemma2
import STape.Rows19
import STape.Lemma3
import STape.Detector
import STape.Machine
import STape.Lemma6
import STape.Sound
import STape.Complete
import STape.Lemma3a
import STape.Count
import STape.TM
import STape.Fair
import STape.Regular
import STape.Theorems
import STape.FairExists
import STape.Path
import STape.PathSound
import STape.Reader
import STape.Output
import STape.Whole
import STape.Mono
import STape.Fuel
import STape.OutputCheck
