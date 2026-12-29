module
public import NonLocalLib.Kernel.SectionVolume
public import NonLocalLib.Kernel.CountEnds
public import NonLocalLib.Kernel.ScaledCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A boundary layer controls the number of ends on almost every line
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

theorem ThinLayer.ends_ae {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [IsFiniteMeasure μ]
    {e : ι → Body d} (he : Measurable e) (h : ∀ i, ‖e i‖ = 1) (hU : IsOpen U)
    (hl : ThinLayer U C) :
    ∀ᵐ p ∂lineMeasure μ e, (ends (windowSet U e p)).Finite := by
  let δ := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hd (n) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose O hO hcore hvol using fun n => hl.2 (δ n) (hd n)
  let A := fun n => U \ O n
  let F := fun n p => volume (windowSet (A n) e p) / ENNReal.ofReal (δ n)
  have hm (n) := section_volume (μ := μ) he h (show MeasurableSet (A n) from
    hU.measurableSet.diff (hO n).measurableSet)
  have hF (n) : Measurable (F n) := (hm n).1.div_const _
  have hb (n) : (∫⁻ p, F n p ∂lineMeasure μ e) ≤ μ univ * ENNReal.ofReal C := by
    unfold F
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hm n).1,(hm n).2,← div_eq_mul_inv,
      ENNReal.div_le_iff_le_mul (.inl (ENNReal.ofReal_pos.mpr (hd n)).ne') (.inl ENNReal.ofReal_ne_top),
      mul_assoc,← ENNReal.ofReal_mul hl.1]
    exact mul_le_mul_right (hvol n) _
  let G := fun p => liminf (fun n => F n p) atTop
  have hG : (∫⁻ p, G p ∂lineMeasure μ e) < ∞ := by
    refine (lintegral_liminf_le (u := atTop) hF).trans_lt ?_
    exact (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans_lt
      ((limsup_le_of_le (by isBoundedDefault) (.of_forall hb)).trans_lt
        (ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top))
  filter_upwards [ae_lt_top (Measurable.liminf hF) hG.ne] with p hp
  refine ends_finite (A := fun n => windowSet (A n) e p)
    (window_open hU _ _) hd ht ?_ hp
  intro n t htx r hr htr
  refine ⟨htx,fun ho => hr (hcore n _ ho ?_)⟩
  rw [mem_closedBall,dist_eq_norm,point,point,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,h,mul_one,← dist_eq_norm,dist_comm]
  exact htr.le

#print axioms ThinLayer.ends_ae

end NonLocalLib.Kernel.SliceLimit
