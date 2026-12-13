import G3.SeamsVisit

/-! The residual of a grant in the last B of an actual packet. -/
namespace G3.Encoding
open Supply
open Packets (front Avoid)
open Vertical (Label slotsA slotsB roleA color Place)
open Orbit (Machine Config)
open Reading (run N P preA preB)
variable {m n i : Nat} {M : Machine m n} {input : Config m n}
  {A B D H : Label m n} {s t v w : Word} {x y : Reading.Word}

theorem Cut.d_left (f : Cut i (dEnd m n ++ w) x) (ne : w ≠ []) :
    ∃ z, Cut i w z ∧ x = (Seams.uCore (k m n) ++ Seams.dFront (k m n) (r m n)) ++
      (run (2*k m n) N ++ z) := by
  have absent : Sign.plus (some i) ∉ dEnd m n := by
    simp only [dEnd,core,dFront,List.mem_append,plain_miss,false_or]
    simp [Packets.front]
  obtain ⟨z,hz,rfl⟩ := f.pull absent ne
  exact ⟨z,hz,by simp [dEnd,Packets.front,bit,N,run]⟩

theorem Cut.q_left (f : Cut i ((qEnd m n ++ header H) ++ w) x) (ne : w ≠ []) :
    ∃ z, Cut i w z ∧ x = Seams.uCore (k m n) ++
      (Seams.qFront (k m n) (r m n) ++ Seams.grant (k m n)
        (Seams.outB (k m n) (slotsB H) (Seams.tail (k m n) (color H.datum.kind) z))) := by
  have absent : Sign.plus (some i) ∉ qEnd m n ++ header H := by
    simp only [qEnd,header,core,qFront,grant,outB,tail,List.mem_append]
    simp [plain_miss]
  obtain ⟨z,hz,rfl⟩ := f.pull absent ne
  refine ⟨z,hz,?_⟩
  simp only [qEnd,header,List.map_append,bit_core,bit_qFront,bit_grant,bit_outB,
    bit_tail,List.map_nil,Seams.grant,Seams.outB,List.append_assoc]
  cases color H.datum.kind <;> simp [Seams.tail,Seams.sepA]

theorem Cut.dummy (f : Cut i (qEnd m n ++ (grant (k m n) [] ++ [.minus])) x) :
    x = Seams.uCore (k m n) ++ (Seams.qFront (k m n) (r m n) ++ Seams.grant (k m n) []) := by
  rw [← List.append_assoc] at f
  have absent : Sign.plus (some i) ∉ qEnd m n ++ grant (k m n) [] := by
    simp only [qEnd,core,qFront,grant,List.mem_append]
    simp [plain_miss]
  obtain ⟨_,⟨p,q,e,h,rfl⟩,rfl⟩ := f.pull absent (by simp)
  have zero : p = [] := by
    cases p with
    | nil => rfl
    | cons s p =>
      obtain ⟨_,u⟩ := List.append_eq_nil_iff.mp (List.cons.inj e).2.symm
      rcases h with rfl|⟨t,rfl⟩ <;> contradiction
  subst p
  simp [qEnd]

theorem Cut.choice (hv : (program M input i).Tail v) (f : Cut i v x) :
    ∃ a, Seams.Choice (k m n) a x := by
  obtain ⟨t,ne,rfl⟩ := hv.entry
  obtain ⟨_,_,rfl⟩ := f.front ne
  exact ⟨_,.intended _⟩

private theorem extra_word (k : Nat) (ss w : Reading.Word) :
    Seams.grants k (Seams.outB k ss (Seams.uCore k ++ w)) =
      Seams.extra k (Seams.body ss) ++ w := by
  simp only [Seams.grants,Seams.outB,Seams.extra,Seams.body,Seams.middle,
    Seams.sepB,Seams.grant,List.append_assoc]

theorem last_partner (h : Reading.Compatible (slotsA A) (slotsB D))
    (last : D.datum.pos = .last) :
    A.datum.pos = .pen ∧ roleA D.datum.kind 0 ≠ roleA A.datum.kind 0 := by
  rcases ((Vertical.slots_iff A D).mp h).1 with ⟨_,p,_⟩ | ⟨step,p,_⟩
  · rw [last] at p
    cases A.datum.pos <;> simp_all [Place.follows]
  · rw [last] at p
    refine ⟨?_,Vertical.opposite step 0⟩
    cases e : A.datum.pos <;> simp [e,Place.follows] at p ⊢

theorem no_header (a : A.datum.pos = .pen) (h : H.datum.pos = .header) :
    ¬Reading.Compatible (slotsA A) (slotsB H) := by
  intro t
  rcases ((Vertical.slots_iff A H).mp t).1 with ⟨_,p,_⟩|⟨_,p,_⟩ <;>
    rw [a,h] at p <;> contradiction

theorem Candidate.q_cut (cand : Candidate M input i A B t) (f : Cut i t x)
    (pen : A.datum.pos = .pen) (q : roleA A.datum.kind 0 = true) :
    ∃ z, Seams.QEnd (k m n) z ∧ Seams.ForbiddenEnd (k m n) (slotsA A) z ∧
      x = Seams.uCore (k m n) ++ (Seams.qFront (k m n) (r m n) ++ Seams.grant (k m n) z) := by
  rcases cand.q pen q with rfl | ⟨H,w,head,rfl,hv⟩
  · exact ⟨[],.stop,.stop,f.dummy⟩
  · rw [← List.append_assoc] at f
    obtain ⟨z,hz,e⟩ := f.q_left hv.entry.ne
    obtain ⟨a,ch⟩ := hz.choice hv
    refine ⟨_,?_,.header (Seams.tail_starts (by have := k_ge m n; omega) _ _)
      (Vertical.slot_lengths A H) (no_header pen head),e⟩
    simpa only [Seams.body,Seams.outB,List.append_assoc] using
      Seams.QEnd.header (bodyB H) ch (color H.datum.kind)

theorem avoid_d_last (hv : (program M input i).Tail v) (D : Label m n) (first : Bool)
    (last : D.datum.pos = .last) (d : roleA D.datum.kind 0 = false) :
    Avoid i ((piece first D ++ dEnd m n) ++ v) (v.drop (k m n)) := by
  have hk := k_ge m n
  have hs : 10 ≤ k m n := by omega
  obtain ⟨A,B,t,rfl,h⟩ := tail_pair hv
  have drop : (front (k m n) (pair A B t)).drop (k m n) = pair A B t := by simp [front]
  rw [List.append_assoc,drop]
  apply avoid_cuts
  intro x y cx cy read
  obtain ⟨_,f,rfl⟩ := cx.piece_left (by simp [hv.entry.ne])
  obtain ⟨_,f₁,rfl⟩ := f.d_left hv.entry.ne
  obtain ⟨z,g,rfl⟩ := f₁.front (pair_ne h.begins.ne)
  have hit := (Reading.Reads.runs (k m n)).append read
  rcases cy.pairEntry h.begins.ne h.marker with ⟨rfl,_⟩|⟨u,hu,rfl⟩
  · exact (Seams.Own.marked (.intended _)).reject hk hit
  have start : Seams.startsN ((Seams.uCore (k m n) ++ Seams.dFront (k m n) (r m n)) ++
      (run (2*k m n) N ++ (run (k m n) N ++ z))) := by
    rw [List.append_assoc]; exact Seams.u_starts _
  obtain ⟨c,r₁⟩ := Seams.suffix_out Certificate.checked_true hs (Nat.le_refl _) start
    (Vertical.slot_lengths A D) (.intended _) hit
  obtain ⟨pen,opp⟩ := last_partner c last
  have q : roleA A.datum.kind 0 = true := by
    cases e : roleA A.datum.kind 0
    · exact (opp (d.trans e.symm)).elim
    · rfl
  obtain ⟨o,endq,bad,rfl⟩ := h.q_cut hu pen q
  rw [extra_word] at r₁
  rcases g.pairEntry h.begins.ne h.marker with ⟨_,e⟩|⟨a,_,rfl⟩
  · exact (show Place.pen ≠ .header by decide) (pen.symm.trans e)
  have e := (Seams.extension_force hk (r_lt m n) (bodyB B)
    (.intended _) endq false true r₁.swap).2
  exact bad.reject hs ((Seams.second_grant Certificate.checked_true endq.real _).mp e).2

private theorem header_partner (h : Reading.Compatible (slotsA A) (slotsB H))
    (head : H.datum.pos = .header) : A.datum.pos = .header := by
  rcases ((Vertical.slots_iff A H).mp h).1 with ⟨_,p,_⟩|⟨_,p,_⟩ <;>
    rw [head] at p <;> cases e : A.datum.pos <;> simp [e,Place.follows] at p ⊢

private theorem not_first (p : A.datum.pos = .pen) (f : B.datum.pos = .first) :
    ¬Reading.Compatible (slotsA A) (slotsB B) := by
  intro t
  rcases ((Vertical.slots_iff A B).mp t).1 with ⟨_,h,_⟩|⟨_,h,_⟩ <;>
    rw [p,f] at h <;> contradiction

theorem avoid_q_last (hv : (program M input i).Tail v) (D H : Label m n) (first : Bool)
    (last : D.datum.pos = .last) (q : roleA D.datum.kind 0 = true)
    (head : H.datum.pos = .header) :
    Avoid i ((piece first D ++ (qEnd m n ++ header H)) ++ v) (v.drop (k m n)) := by
  have hk := k_ge m n
  have hs : 10 ≤ k m n := by omega
  obtain ⟨A,B,t,rfl,h⟩ := tail_pair hv
  have drop : (front (k m n) (pair A B t)).drop (k m n) = pair A B t := by simp [front]
  rw [List.append_assoc,drop]
  apply avoid_cuts
  intro x y cx cy read
  obtain ⟨_,f,rfl⟩ := cx.piece_left (by simp [hv.entry.ne])
  obtain ⟨_,f₁,rfl⟩ := f.q_left hv.entry.ne
  obtain ⟨z,g,rfl⟩ := f₁.front (pair_ne h.begins.ne)
  have hit := (Reading.Reads.runs (k m n)).append read
  rcases cy.pairEntry h.begins.ne h.marker with ⟨rfl,_⟩|⟨u,hu,rfl⟩
  · exact (Seams.Own.marked (.intended _)).reject hk hit
  obtain ⟨c,r₁⟩ := Seams.suffix_out Certificate.checked_true hs (Nat.le_refl _)
    (Seams.u_starts _) (Vertical.slot_lengths A D) (.intended _) hit
  obtain ⟨pen,opp⟩ := last_partner c last
  have d : roleA A.datum.kind 0 = false := by
    cases e : roleA A.datum.kind 0
    · rfl
    · exact (opp (q.trans e.symm)).elim
  obtain ⟨w,rfl,hw⟩ := h.d pen d
  obtain ⟨_,fu,rfl⟩ := hu.d_left hw.entry.ne
  have visit := g.visit h.begins.ne h.marker
  have endq := visit.endHeader (color H.datum.kind) (bodyB H)
  rw [List.append_assoc (Seams.uCore _),extra_word,← List.append_assoc (Seams.extra _ _)] at r₁
  obtain ⟨C,F,t',rfl,h'⟩ := tail_pair hw
  obtain ⟨_,ft,rfl⟩ := fu.front (pair_ne h'.begins.ne)
  have e := (Seams.extension_force hk (r_lt m n) (bodyB B) (.intended _) endq true false r₁).2
  rcases ft.pairEntry h'.begins.ne h'.marker with ⟨rfl,_⟩|⟨u',h₁,rfl⟩
  · exact Reading.Reads.mark_excludes_lock _ _ (Certificate.lock_spec 1).complement e
  have body := ((Seams.second_grant Certificate.checked_true endq.real _).mp e).2
  obtain ⟨pair,cross⟩ := (Seams.out_iff Certificate.checked_true hs (Seams.tail_starts hs _ _)
    (Vertical.slot_lengths C H)).mp body
  have firstB := h'.first (header_partner pair head)
  exact visit.reject hs (h₁.neg h'.begins) (Vertical.slot_lengths A F)
    (not_first pen firstB) cross.swap

end G3.Encoding

