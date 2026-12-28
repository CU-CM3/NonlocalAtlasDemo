module

public import NonLocalLib.Kernel.SliceUpperFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Actual physical upper bound with all boundary terms included -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}


theorem tangential_limit (hc : ConcaveOn ℝ (Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b)) :
    ∀ t ≥ 0, SliceLimit.extend f t ≤ a*t := by
  have H := extended hc hf ha hr ht
  have h : ConcaveOn ℝ (Ici 0) (SliceLimit.extend f) := by
    apply hc.congr
    exact fun t ht => by simp [SliceLimit.extend,max_eq_right (show 0 ≤ t from ht)]
  exact tangent H h

variable {J : ℝ → ℝ} {ε : ℝ} {q : Body d}

theorem Projection.convex_budget (P : Projection (Body d) V)
    (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hv : Convex ℝ U) (hb : Bornology.IsBounded U)
    (hw : Measurable w)
    (hs : P.sliceInput (bondMeasure d C J) (direction q) U a b w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε > (0:ℝ), P.potential U C J f ε w ≤ ENNReal.ofReal B := by
  have H := extended hc hf ha hr ht
  have := weight_finite d hC hK hJ
  obtain ⟨B,hB,hl⟩ := P.integral_upper H (tangential_limit hc hf ha hr ht) hU hv hb
    (direction_meas q) (dir_unit hq) hw hs
  refine ⟨B.toReal,ENNReal.toReal_nonneg,fun ε he => ?_⟩
  have hh := hl (fun i => ε*radius i) (measurable_const.mul radius_meas)
    (fun i => mul_pos he (radius_pos i))
  rw [P.energy_eq H he C hj q hw,P.potential_extend he] at hh
  rwa [ENNReal.ofReal_toReal hB.ne]

def Projection.fullCost (P : Projection ι V) (μ : Measure ι) (e : ι → Body d)
    (a b : ℝ) (w : Body d → V) :=
  ∫⁻ p, griffith univ a b (P.sectionAt e w p) ∂lineMeasure μ e

theorem Projection.global_upper [IsFiniteMeasure μ] (P : Projection ι V)
    (H : Potential f a b) (ht : ∀ s ≥ 0, f s ≤ a*s)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (he : Measurable e) (h : ∀ i, ‖e i‖ = 1)
    (hw : Measurable w)
    (hs : ∀ᵐ p ∂lineMeasure μ e, FiniteSBV univ (P.sectionAt e w p))
    (hm : Measurable r) (hp : ∀ i, 0 < r i) :
    P.energy μ U e r f w ≤ P.fullCost μ e a b w := by
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  rw [energy,← section_change he h hU (P.meas_bond H he hm hw),fullCost]
  apply lintegral_mono_ae
  filter_upwards [hs] with p hS
  obtain ⟨hi,R,_⟩ := hS
  rw [← P.split_bond H hb h hp hw,R.griffith_eq isOpen_univ]
  exact ENNReal.ofReal_le_ofReal (upper_on_larger R H ht (window_open hU e p)
    isOpen_univ (window_limits hL h p) (P.section_meas e hw p) hi (hp p.1)
    (fun _ _ => Or.inr (subset_univ _)))

#print axioms tangential_limit
#print axioms Projection.convex_budget
#print axioms Projection.global_upper
end NonLocalLib.Kernel.SliceLimit
