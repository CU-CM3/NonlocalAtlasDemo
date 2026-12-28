module

public import NonLocalLib.Kernel.SliceOffset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Comparing the cell reconstruction with a prescribed limit -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}

variable {g u v : ℝ → ℝ}

def diff (A B : ℝ) (v u : ℝ → ℝ) := ∫ x in Ioc A B, |v x-u x|

theorem int_abs (hv : IntegrableOn v (Ioc A B)) (hu : IntegrableOn u (Ioc A B)) :
    IntegrableOn (fun x => |v x-u x|) (Ioc A B) := (hv.sub hu).abs

theorem diff_nonneg (A B : ℝ) (v u : ℝ → ℝ) : 0 ≤ diff A B v u :=
  integral_nonneg fun _ => abs_nonneg _

theorem diff_mono (hv : IntegrableOn v (Ioc A B)) (hu : IntegrableOn u (Ioc A B))
    {R : ℝ} (hr : R ≤ B) : diff A R v u ≤ diff A B v u :=
  setIntegral_mono_set (int_abs hv hu) (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => Set.Ioc_subset_Ioc_right hr hx)

theorem diff_triangle (hv : IntegrableOn v (Ioc A B)) (hg : IntegrableOn g (Ioc A B))
    (hu : IntegrableOn u (Ioc A B)) : diff A B v u ≤ diff A B v g + diff A B g u := by
  rw [diff,diff,diff,← integral_add (int_abs hv hg) (int_abs hg hu)]
  exact integral_mono (int_abs hv hu) ((int_abs hv hg).add (int_abs hg hu)) fun _ =>
    abs_sub_le _ _ _

def Oscillation (A B h ε : ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc A (B+1), ∀ y ∈ Icc A (B+1), |x-y| ≤ h → |g x - g y| ≤ ε

theorem oscillate (hg : Continuous g) (A B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ h < r, Oscillation A B h ε g := by
  obtain ⟨r,hr,hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc A (B+1)) hg.continuousOn) _ he
  refine ⟨r,hr,fun h ht x hx y hy hxy => ?_⟩
  simpa only [Real.dist_eq] using (hh x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt ht)).le

theorem piece_integrable (P : Grid A B) (v : ℕ → ℝ) {R : ℝ} :
    IntegrableOn (P.piece v) (Ioc A R) :=
  ((P.mem v).restrict (Ioc A R)).integrable (by norm_num)

theorem Grid.close (P : Grid A B) {r : ℝ} (hr : r ∈ Icc 0 P.h) (w : ℕ → ℝ)
    (hg : Continuous g) {ε : ℝ} (he : 0 < ε) (ho : Oscillation A B P.h ε g) :
    diff A P.stop (P.piece w) g ≤
      P.h * (∑ i ∈ Finset.range P.N, |w i - g (P.t i+r)|) + (B+1-A)*ε := by
  have hint := int_abs (piece_integrable P w) (hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (B := P.stop)
  have h0 := P.lt.le.trans P.right
  unfold diff
  rw [← intervalIntegral.integral_of_le h0,P.split ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    h0).mpr hint)]
  calc
    _ ≤ ∑ i ∈ Finset.range P.N, P.h * (|w i - g (P.t i+r)|+ε) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [← P.constant i]
      have hv := mem_range.mp hi
      apply intervalIntegral.integral_mono_on_of_le_Ioo (P.strict.monotone (Nat.le_succ i))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le
          (P.strict.monotone (Nat.le_succ i))).mpr
          (hint.mono_set (Ioc_subset_Ioc (P.left _) (P.bounded i hv)))) intervalIntegrable_const
      intro x hx
      rw [P.on_cell w hv ⟨hx.1,hx.2.le⟩]
      have he' : x ∈ Icc A (B+1) :=
        ⟨(P.left i).trans hx.1.le,hx.2.le.trans ((P.bounded i hv).trans P.end_le)⟩
      refine (abs_sub_le _ (g (P.t i+r)) _).trans (add_le_add le_rfl
        (ho _ (P.contains hv hr) _ he' ?_))
      change P.t i < x ∧ x < P.t (i+1) at hx
      rw [P.succ] at hx
      exact abs_le.mpr ⟨by linarith [hx.2,hr.1],by linarith [hx.1,hr.2]⟩
    _ ≤ _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_range,nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right P.volume he.le]

#print axioms diff_mono
#print axioms diff_triangle
#print axioms oscillate
#print axioms Grid.close
end NonLocalLib.Kernel.SliceLimit
