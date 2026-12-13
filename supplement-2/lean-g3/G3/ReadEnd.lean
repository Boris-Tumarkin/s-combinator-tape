import G3.SeamsAt
import G3.Propose

namespace G3.Encoding
open Supply PacketRows RowWord
open Orbit (Machine)
open Reading (Reads preA preB)
open Vertical (Label slotsB color)
variable {m n i : Nat} {s c : Bool} {t u v w : Word} {M : Machine m n}
  {A B : Label m n} {q : Strip m n}

theorem Part.only {a : Reading.Word} (h : Part i s [.minus] a) : a = [] := by
  obtain ⟨p,b,e,h,rfl⟩ := h
  cases p with
  | nil => rfl
  | cons g p =>
    have eb := (List.append_eq_nil_iff.mp (List.cons.inj e).2.symm).2
    subst b
    cases s <;> simp [EndAt] at h

theorem ReadingAt.strip (h : ReadingAt i s (decorated (k m n) c t)
    (plain (preB (k m n-1)) ++ v)) (nt : t ≠ [])
    (tailOk : v = [.minus] ∨ ∃ (B : Label m n) (w : Word), v = outB (k m n) B w ∧ w ≠ []) :
    ReadingAt i s t (plain (preB (k m n-1)) ++ v) := by
  obtain ⟨x,y,f,g,r⟩ := h.unpack
  obtain ⟨a,fa,rfl⟩ := f.plain_left nt
  have nv : v ≠ [] := by
    rcases tailOk with rfl|⟨_,_,rfl,ne⟩
    · simp
    · simp [outB,ne]
  obtain ⟨b,gb,rfl⟩ := g.plain_left nv
  have rb : Seams.RealB b := by
    rcases tailOk with rfl | ⟨l,w,rfl,nw⟩
    · rw [gb.only]
      exact .stop
    · obtain ⟨_,_,rfl⟩ := gb.takeB nw
      exact Seams.outB_real
  have eq : Seams.decorated (k m n) c [] ++ a = Seams.decorated (k m n) c a := by
    cases c <;> simp [Seams.decorated,Seams.sepA]
  rw [eq] at r
  exact ReadingAt.pack fa g ((Seams.second_grant Certificate.checked_true rb c).mp r).2

theorem rem_ne (M : Machine m n) (q : Strip m n) (t : Word) :
    remA M q t 0 ≠ [] := by
  simp [remA,outA,plain,Reading.preA,Reading.lead]

theorem post_ne (M : Machine m n) (q : Strip m n) (ht : t ≠ []) :
    post M q t 0 ≠ [] := by
  have b : ∀ j, postB M q t j ≠ [] := by
    intro j
    unfold postB
    split
    · exact ht
    · simp [tail,suffix,Packets.front,pair,decorated,outA,outB,grants,ht]
  unfold post
  split
  · simp [grants,outB,b]
  · exact b _

theorem finish_mark (p : Packed M q) (ne : t ≠ [])
    (h : ReadingAt i s (decorated (k m n) c (remA M q t 0))
       (plain (preB (k m n-1)) ++ [.minus])) :
    (q.atPos 0).head.mark = some i := by
  obtain ⟨x,y,f,g,r⟩ := (h.strip (rem_ne _ _ _) (.inl rfl)).unpack
  obtain ⟨b,hb,rfl⟩ := g.plain_left (by simp)
  rw [hb.only,List.append_nil] at r
  rcases f.cut.outA (post_ne _ _ ne) with ⟨a,_⟩ | ⟨z,_,e⟩
  · have u := (p.head 0 p.pos).mpr rfl
    unfold mark at a
    simp only [Token.A,Token.datum,u,Token.kind] at a
    unfold Horizontal.Header.mark
    split <;> simp_all
  · rw [e] at r
    exact (Seams.no_truncated_dummy _ _ (Certificate.lock_spec 1) r).elim

theorem Frame.startQ (p : Frame M q) (hq : Q q) (x : Word) :
    suffix M q 0 x = Packets.front (k m n)
      (decorated (k m n) (shade (q.atPos 0).A) (remA M q x 0)) := by
  rw [p.lead_pair 0 p.pos hq x]
  simp only [pair,shade,remA,post,postB,show (q.atPos 0).role = true from hq,ite_true]

end G3.Encoding
