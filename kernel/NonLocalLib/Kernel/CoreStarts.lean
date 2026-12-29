module
public import NonLocalLib.Kernel.SliceClearUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy charged at starts that can see an entire ball of directions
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

/-- The comparison uses the derivative on U even when starts are
restricted to a smaller set O. Neither set has to be convex. -/
theorem Projection.core_upper (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Ici 0) f)
    (hf : ContinuousOn f (Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    (he : 0 < ε) (hO : IsOpen O) (h₀ : ∀ x ∈ O, closedBall x ε ⊆ U) :
    P.potential O C J f ε w ≤ P.insideCost (bondMeasure d C J) (direction q) U a b w := by
  have H := extended hc hf ha hr ht
  have := weight_finite d hC hK hJ
  let e := direction q
  let r := fun i : Body d => ε*radius i
  have h := dir_unit hq
  have hp : ∀ i, 0 < r i := fun i => mul_pos he (radius_pos i)
  have hm : Measurable r := measurable_const.mul radius_meas
  have hi := P.limit_mem (μ := bondMeasure d C J) (direction_meas q) h hU hw hu
  have hh := P.meas_bond H (direction_meas q) hm hw
  have hb' := hb.subset (show O ⊆ U from fun x hx => h₀ x hx (mem_closedBall_self he.le))
  rw [← P.potential_extend he,← P.energy_eq H he C hj q hw,
    energy,← section_change (direction_meas q) h hO hh,insideCost]
  apply lintegral_mono_ae
  obtain ⟨L,hL⟩ := hb'.exists_norm_le
  filter_upwards [hi,line_radius q C hj] with p hs hξ
  have := window_finite hb h p
  rw [← P.split_bond H hb' h hp hw,griffith]
  apply le_iInf
  intro R
  have hk : r p.1 ≤ ε := mul_le_of_le_one_right he.le hξ
  refine ENNReal.ofReal_le_ofReal (upper_on_larger R H (tangential_limit hc hf ha hr ht)
    (window_open hO e p) (window_open hU e p) (window_limits hL h p)
    (P.section_meas e hw p) (hs.integrable (by norm_num)) (hp _) ?_)
  intro x hx
  right
  intro t ht'
  apply h₀ (point e p x) hx
  change dist (point e p t) (point e p x) ≤ ε
  rw [dist_eq_norm,point,point,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
    show ‖e p.1‖ = 1 from h _,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht'.1)]
  exact (sub_le_iff_le_add'.mpr ht'.2).trans hk

#print axioms Projection.core_upper

end NonLocalLib.Kernel.SliceLimit
