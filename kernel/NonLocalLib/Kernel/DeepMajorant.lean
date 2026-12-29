module
public import NonLocalLib.Kernel.DeepSection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A measurable majorant obtained without choosing sections
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem Projection.deep_bound (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Ici 0) f)
    (hf : ContinuousOn f (Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U)) (he : 0 < ε) :
    Measurable (P.deepAction U q (extend f) w ε) ∧
    (∫⁻ p, P.deepAction U q (extend f) w ε p ∂lineMeasure (bondMeasure d C J) (direction q))
      ≤ P.insideCost (bondMeasure d C J) (direction q) U a b w := by
  have H := extended hc hf ha hr ht
  have h₀ : IsOpen (deep U ε) := isOpen_interior
  have h₁ := hb.subset (deep_inside he.le)
  have := weight_finite d hC hK hJ
  let r := fun i : Body d => ε*radius i
  have hm : Measurable r := measurable_const.mul radius_meas
  have hp : ∀ i, 0 < r i := fun i => mul_pos he (radius_pos i)
  have hh := P.meas_bond H (direction_meas q) hm hw
  have h := dir_unit hq
  have hi : P.deepAction U q (extend f) w ε =
      sectionSum (deep U ε) (direction q) (P.bond (direction q) r (extend f) w) :=
    funext fun p => P.split_bond H h₁ h hp hw p
  rw [hi]
  refine ⟨SliceLimit.section_meas (direction_meas q) h₀ hh,?_⟩
  have hs := P.core_upper hq hC hK hj hJ hc hf ha hr ht hU hb hw hu he h₀
    (fun _ hx => deep_ball hx)
  rw [← P.potential_extend he,← P.energy_eq H he C hj q hw,
    energy,← section_change (direction_meas q) h h₀ hh] at hs
  exact hs

#print axioms Projection.deep_bound

end NonLocalLib.Kernel.SliceLimit
