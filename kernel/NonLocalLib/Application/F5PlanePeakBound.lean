module

public import NonLocalLib.Application.F5PlaneDoubling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preserving a common truncation as the penalty grows
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


variable [Nontrivial H]

omit [Nontrivial H] in
theorem Sub.shift (hf : Sub s f) (x : H) : Sub s (fun y => f (x+y)) := by
  intro a b l hl h e he
  have m : Above f (x+a) b l := by simpa [Above,add_assoc] using h
  simpa only [tail_shift] using hf (x+a) b l hl m e he

theorem Peak.bound {k e : ℝ} (hs : 0 < s) (hs' : s < 1)
    (ha : 0 ≤ α) (ha' : α < s)
    (hf : Continuous f) (pf : Grows α f) (lf : Sub s f)
    (hg : Continuous g) (pg : Grows α g) (lg : Sub s g)
    (hA : 0 < A) (hk : 0 < k) (ht : 0 < t) (hr : t < r) (he : 0 < e)
    (m : Peak f g v A k r y z) :
    -(2*e) ≤ tail s t f y + tail s t g z + 4*A*(t^(1-s)*charge H s) := by
  have u := lf _ _ _ (by positivity) (m.left (ht.trans hr)) e he
  have w := lg _ _ _ hk (m.right (ht.trans hr)) e he
  have hl' : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < q := self_mem_nhdsWithin
  have hu' : ∀ᶠ q in 𝓝[>] (0:ℝ), q < t :=
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds
  obtain ⟨q,⟨hqf,hqg⟩,hl,hu⟩ := ((u.and w).and (hl'.and hu')).exists
  let F : H → ℝ := fun a => f (y+a)
  let G : H → ℝ := fun a => g (z+a)
  have cF : Continuous F := by unfold F; fun_prop
  have cG : Continuous G := by unfold G; fun_prop
  have pF : Grows α F := pf.shift ha (ha'.trans hs').le y
  have pG : Grows α G := pg.shift ha (ha'.trans hs').le z
  have h : ∀ w, ‖w‖ < t → second (F+G) 0 w ≤ 4*A*‖w‖^2 := by
    intro a h
    simpa only [F,G,second_add,second_shift,add_zero] using m.both a (h.trans hr)
  have bnd := compare hs hs' ha ha' (cF.add cG) (pF.add pG) hl hu.le (by positivity) h
  rw [tail_add hs hs' ha ha' cF pF cG pG hl,tail_add hs hs' ha ha' cF pF cG pG ht] at bnd
  simp only [F,G,tail_shift,add_zero] at bnd
  linarith

end NonLocalLib.Application.F5.Planar
