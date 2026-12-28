module

public import NonLocalLib.Kernel.SliceClearance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Direct upper bound at short horizons from a gap to the exterior -/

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

variable {J : ℝ → ℝ} {ε M : ℝ} {q : Body d} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

theorem line_radius (q : Body d) (C : ℝ) (hj : Measurable J) :
    ∀ᵐ p ∂lineMeasure (bondMeasure d C J) (direction q), radius p.1 ≤ 1 := by
  have hh : ∀ᵐ ξ ∂bondMeasure d C J, radius ξ ≤ 1 := by
    rw [bondMeasure,ae_withDensity_iff (weight_meas C hj)]
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ _
    rw [mem_ball,dist_zero_right] at hξ
    unfold radius
    split
    · exact le_rfl
    · exact hξ.le
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hh)

theorem Projection.clear_upper (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hu : MemLp w 2 (volume.restrict U))
    {ρ : ℝ} (h₀ : Clearance U w ρ) (he : 0 < ε) (hε : ε < ρ) :
    P.potential U C J f ε w ≤ P.insideCost (bondMeasure d C J) (direction q) U a b w := by
  have H := extended hc hf ha hr ht
  have := weight_finite d hC hK hJ
  let e := direction q
  let r := fun i : Body d => ε*radius i
  have h := dir_unit hq
  have hp : ∀ i, 0 < r i := fun i => mul_pos he (radius_pos i)
  have hm : Measurable r := measurable_const.mul radius_meas
  have hi := P.limit_mem (μ := bondMeasure d C J) (direction_meas q) h hU hw hu
  have hh := P.meas_bond H (direction_meas q) hm hw
  rw [← P.potential_extend he,← P.energy_eq H he C hj q hw,
    energy,← section_change (direction_meas q) h hU hh,insideCost]
  apply lintegral_mono_ae
  obtain ⟨L,hL⟩ := hb.exists_norm_le
  filter_upwards [hi,line_radius q C hj] with p hs hξ
  have := window_finite hb h p
  rw [← P.split_bond H hb h hp hw,griffith]
  apply le_iInf
  intro R
  have ho := window_open hU e p
  have hk : r p.1 < ρ := (mul_le_of_le_one_right he.le hξ).trans_lt hε
  refine ENNReal.ofReal_le_ofReal (upper_on_larger R H (tangential_limit hc hf ha hr ht)
    ho ho (window_limits hL h p) (P.section_meas e hw p) (hs.integrable (by norm_num))
    (hp _) ?_)
  exact fun _ _ => projection_interval P h p h₀ hk

#print axioms line_radius
#print axioms Projection.clear_upper
end NonLocalLib.Kernel.SliceLimit
