import G3.Extension

/-! Suffixes beside the very same continuation (Rails §7). All negative
test hypotheses below concern the finite slot table. The packet's own
continuation is an actual shared word, not a fresh guessed candidate. -/
namespace G3.Seams
open Reading
open Certificate (lock lock_spec checked)

variable {k m i : Nat} {a b c d x y z v : Word} {ss ts us : Word}
  {first mark prev next : Bool}

def outA (k : Nat) (mark : Bool) (ss a : Word) : Word :=
  preA (k-1) mark ++ (lock 1 ++ (slots (lock 2) ss ++ (run (k-2) N ++ a)))

def body (ts : Word) : Word := bar (lock 1) ++ slots (bar (lock 2)) ts

def outB (k : Nat) (ts b : Word) : Word :=
  bar (lock 1) ++ (slots (bar (lock 2)) ts ++ (run (k-2) P ++ b))

theorem outA_real : RealA k (outA k mark ss a) := .body _ _
theorem outB_real : RealB (outB k ts b) := .body _

def startsN (b : Word) : Prop := ∃ t, b = N :: t

theorem tail_starts (hk : 10 ≤ k) (prev : Bool) (x : Word) : startsN (tail k prev x) := by
  cases prev
  · exact ⟨_,ncons (j := 3*k) (by omega) _⟩
  · exact ⟨_,ncons (j := 2*k) (by omega) _⟩

theorem u_starts (a : Word) : startsN (uCore k ++ a) := by
  simp only [uCore,List.append_assoc]
  exact ⟨_,ncons (j := 20) (by decide) _⟩

theorem out_iff (ok : checked) (hk : 10 ≤ k) (hb : startsN b)
    (len : ss.length = ts.length) :
    Reads (outA k mark ss a) (preB (k-1) ++ outB k ts b) ↔
    Compatible ss ts ∧ Reads a b := by
  obtain ⟨t,rfl⟩ := hb
  rw [outA,outB,Certificate.checked_token_iff ok _ _ (j := 1) (k := 1) (.inl rfl)
    (.inl rfl) len (protected_runs _ (by omega) a t),Reads.runs_iff]
  simp

theorem suffix_out (ok : checked) (hk : 10 ≤ k) (hi : i ≤ k) (hb : startsN b)
    (len : ss.length = ts.length)
    (ch : Choice k (decorated k next (outA k mark ss a)) x)
    (h : Reads x (run i P ++ suffix k first (outB k ts b))) :
    Compatible ss ts ∧ Reads a b := by
  have hit := (suffix_iff ok hk hi outA_real outB_real ch first).mp h
  exact (out_iff ok hk hb len).mp hit.2.2.2

/-- A nonlast B leads directly back to the same menu. This would force
A' to pass the vertical test against the B' in its own packet. -/
theorem no_nonlast (ok : checked) (hk : 10 ≤ k) (hi : i ≤ k)
    (len : ss.length = ts.length) (len' : ss.length = us.length)
    (same_row : ¬Compatible ss us) (hb : startsN b)
    (ch : Choice k (decorated k next (outA k mark ss (grants k (outB k us b)))) x) :
    ¬Reads x (run i P ++ suffix k first (outB k ts (tail k prev x))) := by
  intro h
  have r := (suffix_out ok hk hi (tail_starts hk prev x) len ch h).2
  have f := (ordinary ok hk outA_real outB_real ch prev).mp r.swap
  exact same_row ((out_iff ok hk hb len').mp f.2.2).1

/-- A D-last suffix must bring the very same A' up against the next D
header or terminal. A penultimate A can satisfy neither comparison. -/
theorem no_d_last (ok : checked) (hk : 6010 ≤ k) (hm : m < k) (hi : i ≤ k)
    (len : ss.length = ts.length) (hz : Body k z)
    (ch : Choice k (decorated k next (outA k mark ss
      (extra k z ++ (qFront k m ++ grant k y)))) x)
    (hy : QEnd k y)
    (bad_header : ∀ h b, y = h ++ (run (k-2) P ++ b) → Body k h →
      ∃ us, h = body us ∧ ss.length = us.length ∧ ¬Compatible ss us) :
    ¬Reads x (run i P ++ suffix k first (outB k ts
      ((uCore k ++ dFront k m) ++ (run (2*k) N ++ x)))) := by
  intro h
  have hs : 10 ≤ k := by omega
  have hb : startsN ((uCore k ++ dFront k m) ++ (run (2*k) N ++ x)) := by
    rw [List.append_assoc]
    exact u_starts _
  have r := (suffix_out ok hs hi hb len ch h).2
  have e := (extension_force hk hm hz ch hy false true r.swap).2
  have f := ((second_grant ok hy.real next).mp e).2
  cases hy with
  | stop =>
    rw [List.append_nil] at f
    exact no_truncated_dummy _ _ (lock_spec 1) f
  | dummy => exact Reads.dummy_excludes_lock _ _ (lock_spec 1) f
  | @header h a t hbody hc color =>
    obtain ⟨us,rfl,len',bad⟩ := bad_header _ _ rfl hbody
    rw [body,List.append_assoc] at f
    exact bad ((out_iff ok hs (tail_starts hs color t) len').mp f).1

/-- For a nonterminal Q-last suffix the extra header is real. Its A
partner has a first cell B in the same packet, hence the next ordinary
comparison would pair that first cell with a penultimate A. -/
theorem no_q_last (ok : checked) (hk : 6010 ≤ k) (hm : m < k) (hi : i ≤ k)
    (len : ss.length = ts.length) (hz : Body k z)
    (ch : Choice k (decorated k next (outA k mark ss
      ((extra k z ++ dFront k m) ++ (run (2*k) N ++ v)))) x)
    {ss' ts' us' : Word} {mark' next' : Bool}
    (hd : Body k (body ts')) (len' : ss'.length = ts'.length)
    (ch' : Choice k (decorated k next' (outA k mark' ss'
      (grants k (outB k us' b)))) v)
    (hb : startsN b) (same : ss.length = us'.length)
    (bad_first : Compatible ss ts → Compatible ss' ts' → ¬Compatible ss us') :
    ¬ Reads x (run i P ++ suffix k first (outB k ts
      (uCore k ++ (qFront k m ++ grant k (outB k ts' (tail k prev x)))))) := by
  intro h
  have hs : 10 ≤ k := by omega
  obtain ⟨p,r⟩ := suffix_out ok hs hi (u_starts _) len ch h
  have hy : QEnd k (outB k ts' (tail k prev x)) := by
    simpa only [body,outB,List.append_assoc] using QEnd.header hd ch prev
  have e := (extension_force hk hm hz ch' hy true false r).2
  have f := ((second_grant ok hy.real next').mp e).2
  obtain ⟨p',t⟩ := (out_iff ok hs (tail_starts hs prev x) len').mp f
  have g := (ordinary ok hs outA_real outB_real ch prev).mp t.swap
  exact bad_first p p' ((out_iff ok hs hb same).mp g.2.2).1

end G3.Seams

