module

public import NonLocalLib.Kernel.SliceTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Test pairings on the enclosing box and on the whole line -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}
variable (q : Test D)

def Test.field : ScalarField := (q.cont.memLp_of_hasCompactSupport
  (p := 2) (μ := volume) q.compact).toLp q.φ

theorem Test.bound (A B : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc A (B+1)) q.continuous.continuousOn
  obtain ⟨M,hM⟩ := q.compact.exists_bound_of_continuous q.cont
  exact ⟨max 1 (max M K),by positivity,fun x hx =>
    ⟨(hM x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hK x hx).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

variable {K : ℝ}

theorem Test.lip (hK : ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K)
    {x y : ℝ} (ha : A ≤ x) (hb : y ≤ B+1) (hxy : x ≤ y) :
    |q.φ y-q.φ x| ≤ K*(y-x) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => q.deriv t) (q.continuous.intervalIntegrable _ _),← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hxy)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hxy] at ht
  exact (hK _ ⟨ha.trans ht.1.le,ht.2.trans hb⟩).2

theorem Grid.pair (P : Grid A B) (g : ℕ → ℝ) :
    ⟪P.vector g,q.field⟫ = ∫ x in A..P.stop, P.piece g x*q.φ x := by
  rw [L2.inner_def,intervalIntegral.integral_of_le (P.lt.le.trans P.right)]
  have hs : (∫ x in Ioc A P.stop, P.piece g x*q.φ x) = ∫ x, P.piece g x*q.φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [P.outside _ hx,zero_mul])
  rw [hs]
  apply integral_congr_ae
  filter_upwards [(P.mem g).coeFn_toLp,
    (q.cont.memLp_of_hasCompactSupport (p := 2) (μ := MeasureTheory.volume) q.compact).coeFn_toLp]
      with x hx hy
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) hx hy

theorem interval_pair (P : Grid A B) (hu : Integrable (D.indicator u)) (hd : D ⊆ Ioo A B)
    (hD : MeasurableSet D) (w : ℕ → ℝ) (hK : ∀ x ∈ Icc A (B+1), |q.φ x| ≤ K ∧ |q.d x| ≤ K) :
    |(∫ x in D, u x*q.d x) - (∫ x in A..P.stop, P.piece w x * q.d x)| ≤
      K * diff A P.stop (P.piece w) (D.indicator u) := by
  have hle := P.lt.le.trans P.right
  have h₁ : (∫ x in D, u x*q.d x) = ∫ x in Ioc A P.stop, D.indicator u x*q.d x := by
    rw [← integral_indicator (show MeasurableSet (Ioc A P.stop) from measurableSet_Ioc)]
    rw [← integral_indicator hD]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ D
    · have hr : x ∈ Ioc A P.stop := ⟨(hd hx).1,(hd hx).2.le.trans P.right⟩
      simp [hr,hx]
    by_cases hr : x ∈ Ioc A P.stop <;> simp [hx,hr]
  have hi : IntegrableOn (fun x => D.indicator u x*q.d x) (Ioc A P.stop) :=
    (hu.intervalIntegrable.mul_continuousOn q.continuous.continuousOn).1
  have hj : IntegrableOn (fun x => P.piece w x*q.d x) (Ioc A P.stop) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr
      (piece_integrable P w)).mul_continuousOn q.continuous.continuousOn).1
  rw [h₁,intervalIntegral.integral_of_le hle,← integral_sub hi hj,diff,← integral_const_mul,
    ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    ((int_abs (piece_integrable P w) hu.integrableOn).const_mul K)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [← sub_mul,Real.norm_eq_abs,abs_mul,abs_sub_comm,mul_comm]
  exact mul_le_mul_of_nonneg_right (hK _ ⟨hx.1.le,hx.2.trans P.end_le⟩).2 (abs_nonneg _)

#print axioms Test.bound
#print axioms Test.lip
#print axioms Grid.pair
#print axioms interval_pair
end NonLocalLib.Kernel.SliceLimit
