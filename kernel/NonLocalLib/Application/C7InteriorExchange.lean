module

public import NonLocalLib.Application.C7InteriorTruncated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · Exchange an integrable test with the singular projected energy
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7.Interior
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open C7Weighted C7Tripods C7Tails

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open C7Fubini

variable {s r a b : ℝ} {k : E → ℝ} {u v : Fields E E} {Ω Λ : Set E}

variable {g : E → ℝ}


theorem Admits.diff (hu : Admits k u) (K : Law s b k) (h : E) :
    Admits k (Interior.diff h u) := by
  apply (Integrable.const_mul hu 4).mono_nonneg
    (cost_meas K.meas _).aestronglyMeasurable (Eventually.of_forall (cost_nn K.nn _))
  filter_upwards with z
  unfold cost
  rw [bond_diff]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (diff_bound h (bond z u)) 2) (K.nn z)).trans_eq (by ring)

theorem Weight.admits (G : Weight s g) (K : Law s b k) (hu : Admits k u) :
    Admits k (op g u) := by
  apply (Integrable.const_mul hu (((∫ h, g h) * 4)^2)).mono_nonneg
    (cost_meas K.meas _).aestronglyMeasurable (Eventually.of_forall (cost_nn K.nn _))
  filter_upwards with z
  unfold cost
  rw [G.bond_op]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (G.bound (bond z u)) 2) (K.nn z)).trans_eq (by ring)

theorem mixed_meas (u : Fields E E) :
    Measurable (fun p : E × E => ‖bond p.2 (diff p.1 u)‖^2) := by
  let F (p : E × E) (x : E) := (projected u p.2 (x+p.1) - projected u p.2 x)^2
  have hm : Measurable (Function.uncurry F) := by
    have h := (Lp.stronglyMeasurable u).measurable
    unfold Function.uncurry F projected
    fun_prop
  have he (p : E × E) : ‖bond p.2 (diff p.1 u)‖^2 = ∫ x, F p x := by
    rw [bond_diff,← (sq_int _).2]
    apply integral_congr_ae
    filter_upwards [diff_ae p.1 (bond p.2 u),bond_ae p.2 u,
      (measurePreserving_add_right volume p.1).quasiMeasurePreserving.ae
        (bond_ae p.2 u)] with x hd hb ha
    rw [hd,hb,ha,Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem Weight.product (G : Weight s g) (K : Law s b k) (hu : Admits k u) :
    Integrable (Function.uncurry (fun h z => g h * cost k (diff h u) z))
      (volume.prod volume) := by
  have hi : Integrable (fun p : E × E => g p.1 * (4 * cost k u p.2)) (volume.prod volume) :=
    G.int.mul_prod (Integrable.const_mul hu 4)
  refine hi.mono_nonneg (G.meas.comp measurable_fst |>.mul
      ((K.meas.comp measurable_snd).mul (mixed_meas u))).aestronglyMeasurable
    (Eventually.of_forall (fun p => mul_nonneg (G.nn p.1) (cost_nn K.nn _ _))) ?_
  filter_upwards with p
  apply mul_le_mul_of_nonneg_left _ (G.nn _)
  unfold cost
  rw [bond_diff]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (diff_bound _ _) 2) (K.nn _)).trans_eq (by ring)

theorem Weight.exchange (G : Weight s g) (K : Law s b k) (hu : Admits k u) :
    Integrable (fun h => g h * form k (diff h u) (diff h u)) ∧
    (∫ h, g h * form k (diff h u) (diff h u)) = form k u (op g u) := by
  have hi := G.product K hu
  have he : (fun h => g h * form k (diff h u) (diff h u)) =
      fun h => ∫ z, g h * cost k (diff h u) z := by
    funext h
    rw [form_diag,integral_const_mul]
  rw [he,integral_integral_swap hi]
  refine ⟨hi.integral_prod_left,integral_congr_ae ?_⟩
  filter_upwards with z
  rw [G.bond_op,G.pos_pair,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with h
  rw [cost,bond_diff]
  ring

end NonLocalLib.Application.C7.Interior
