import G3.Rules
namespace G3.Exclude
open STape STape.Tm Supply

variable {i n : Nat} {c : Config} {C : Data → Prop}
  {p q : Data} {f z x : Tm}

theorem Rules.succ (h : Rules c i C n) (cl : Closed c i C) : Rules c i C (n+1) := by
  constructor
  · intro f z p q rf rz cq can
    have sz := rz.sealedVal
    have hself := h.request rz cq
    cases rf with
    | bot => exact passive_tag 9 sz.norm sz.large hself
    | o => exact passive_O sz.norm hself
    | tag8 => exact passive_tag 8 sz.norm sz.large hself
    | d r => exact safe_D r.sealedVal sz.norm sz.large (h.use r rz cq can)
    | wrap r nw => exact safe_wrap r.sealedVal nw.norm sz.norm sz.large (h.use r rz cq can)
    | merge l r =>
      exact safe_join l.sealedVal r.sealedVal sz.norm sz.large
        (h.use l rz cq (can.sub (.left .self))) (h.use r rz cq (can.sub (.right .self)))
    | neg r =>
      exact negative r.sealedVal.norm sz
        (h.use (.d rz) (.d rz) cq (cl.ordinary _ cq))
    | @pos j t p r =>
      have req := can _ .self
      have k : C (.union p q) := req.2
      have rt := Rep.merge r rz
      rw [pos_eq]
      exact safe_M (sActor j) r.sealedVal.norm sz.norm (noPos rz req.1)
        (passive_actor j rt.sealedVal.norm rt.sealedVal.large (h.request rt k)).down
        (h.use rz rt k ((cl.ordinary _ k).sub (.right .self)))
    | wr r =>
      have req := can _ .self
      have rt := Rep.merge r rz
      exact safe_M (menu_safe c c.ys).1 r.sealedVal.norm sz.norm
        (noM ((menu_safe c c.ys).2 i)) (h.menuSafe cl rt req.2)
        (h.use rz rt req.1 ((cl.ordinary _ req.1).sub (.right .self)))
    | reserve =>
      have req := can _ .self
      have rt := Rep.merge Rep.tag8 rz
      exact safe_M (stock_safe c).1 (nTag 8) sz.norm
        (noM ((stock_safe c).2 i)) (h.stockSafe cl rt req.2)
        (h.use rz rt req.1 ((cl.ordinary _ req.1).sub (.right .self)))
  · intro f z p q rf rz cq part
    have sz := rz.sealedVal
    have nb : Normal (br z) := .one sz.norm
    have lb : inQ (br z) = true := sz.large
    have k : Clear i n (br z ⬝ br (br z)) := quiet (.two sz.norm (.one nb))
    cases rf with
    | bot => exact passive_tag 9 nb lb k
    | o => exact passive_O nb k
    | tag8 => exact passive_tag 8 nb lb k
    | d r => exact safe_D r.sealedVal nb lb (h.req r rz cq part)
    | wrap r nw => exact safe_wrap r.sealedVal nw.norm nb lb (h.req r rz cq part)
    | merge l r =>
      exact safe_join l.sealedVal r.sealedVal nb lb
        (h.req l rz cq (Part.trans (.left .self) part))
        (h.req r rz cq (Part.trans (.right .self) part))
    | neg r =>
      have req := cl.ask _ cq _ part
      exact open_step r.sealedVal sz (h.use rz (.wrap r sz) req.1 req.2)
    | @pos j t p r =>
      have req : C p := cl.ask _ cq _ part
      have rt := Rep.wrap r sz
      rw [pos_eq]
      exact safe_M (sActor j) r.sealedVal.norm nb noReq
        (passive_actor j rt.sealedVal.norm rt.sealedVal.large (h.request rt req)).down
        (quiet (.two sz.norm rt.sealedVal.norm))
    | wr r =>
      have req := cl.ask _ cq _ part
      have rt := Rep.wrap r sz
      exact safe_M (menu_safe c c.ys).1 r.sealedVal.norm nb noReq
        (h.menuSafe cl rt req.2) (quiet (.two sz.norm rt.sealedVal.norm))
    | reserve =>
      have req := cl.ask _ cq _ part
      have rt := Rep.wrap (Rep.tag8 (c := c)) sz
      exact safe_M (stock_safe c).1 (nTag 8) nb noReq
        (h.stockSafe cl rt req.2) (quiet (.two sz.norm rt.sealedVal.norm))

theorem rules (cl : Closed c i C) (n : Nat) : Rules c i C n := by
  induction n with
  | zero => constructor <;> intros <;> exact clear_zero
  | succ n ih => exact ih.succ cl

theorem exclusion (cl : Closed c i C) (r : Rep c x p) (cp : C p)
    (h : IRed (G ⬝ x) z) : ¬ Raw i z := by
  rw [hit_iff_enabled nG r.sealedVal.norm h]
  apply all_clear _ h
  intro n
  exact (g_reflect r.sealedVal ((rules cl n).use (.d r) (.d r) cp (cl.ordinary _ cp))).down

def initial (E : Word) : Data :=
  .union .h (.union .pass (.plus none (.minus (run (emit (E ++ [Sign.minus])) .stop))))

theorem initial_rep (c : Config) (E : Word) :
    Rep c (base c.d c.L (E ++ [Sign.minus])) (initial E) :=
  .merge .reserve (.merge .o (.pos (.neg (Rep.spelling .bot _))))

theorem no_hit (cl : Closed c i C) (E : Word) (init : C (initial E))
    (h : IRed (start c.d c.ys c.A E) z) : ¬ Raw i z :=
  exclusion cl (initial_rep c E) init h

end G3.Exclude
