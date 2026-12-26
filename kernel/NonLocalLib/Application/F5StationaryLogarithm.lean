module

public import NonLocalLib.Application.F5StationaryNormalized
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# F5, an integrability obstruction to uniform growth on all scales
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem Approx.no_uniform_rise (m : Approx b Ω E) (x : X) (hd : 0 < d)
    (hrise : ∀ᶠ r in 𝓝[>] (0:ℝ), d*r^n ≤ r*m.area (rate x r)) : False := by
  obtain ⟨R,hR,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hrise
  change 0 < R at hR
  let F (t : ℝ) := m.ratioArea x t - d*Real.log t
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt F (m.area (rate x t)/t^n - d*t⁻¹) t :=
    (m.ratioArea_deriv x ht).sub ((Real.hasDerivAt_log ht.ne').const_mul d)
  have hmono : MonotoneOn F (Ioo (0:ℝ) R) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hs := interior_subset ht
    have hp := hs.1
    rw [(hderiv t hp).deriv,sub_nonneg,← div_eq_mul_inv,div_le_div_iff₀ hp (pow_pos hp n),mul_comm _ t]
    exact hsub hs
  have ha := Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-F (R/2)/d))
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) (R/2) := Ioo_mem_nhdsGT (half_pos hR)
  obtain ⟨t,ht,hu⟩ := (hb.and ha).exists
  have hh := hmono (show t ∈ Ioo (0:ℝ) R from ⟨ht.1,by linarith [ht.2]⟩)
    (show R/2 ∈ Ioo (0:ℝ) R from ⟨half_pos hR,by linarith⟩) ht.2.le
  have hlt := (lt_div_iff₀ hd).mp hu
  change m.ratioArea x t - d*Real.log t ≤ _ at hh
  linarith [m.ratioArea_nn x ht.1]

#print axioms Approx.no_uniform_rise

end NonLocalLib.Application.F5.ClassicalArea
