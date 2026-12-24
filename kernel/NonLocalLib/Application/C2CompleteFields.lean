module

public import NonLocalLib.Application.C2CompleteComponent
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Divergence, gradient and curl as bounded field maps

Corollary 5.4, (5.14), PDF pp. 29–30. A vector field consists
of finitely many scalar fields. We use the maximum of the
component norms. Convergence is therefore componentwise. The
cyclic convention for curl is the usual oriented coordinate
frame in dimension three.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {b : ℝ}

def gradient (A : Fin n → E →L[ℂ] F) : E →L[ℂ] (Fin n → F) :=
  ContinuousLinearMap.pi A

def divergence (A : Fin n → E →L[ℂ] F) : (Fin n → E) →L[ℂ] F :=
  ∑ i, A i ∘L ContinuousLinearMap.proj i

def rotation (A : Fin 3 → E →L[ℂ] F) : (Fin 3 → E) →L[ℂ] (Fin 3 → F) :=
  ContinuousLinearMap.pi fun i =>
    A (i+1) ∘L ContinuousLinearMap.proj (i+2) - A (i+2) ∘L ContinuousLinearMap.proj (i+1)

theorem gradient_apply (A : Fin n → E →L[ℂ] F) (u : E) (i : Fin n) :
    gradient A u i = A i u := rfl

theorem divergence_apply (A : Fin n → E →L[ℂ] F) (v : Fin n → E) :
    divergence A v = ∑ i, A i (v i) := by
  unfold divergence
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

theorem rotation_apply (A : Fin 3 → E →L[ℂ] F) (v : Fin 3 → E) (i : Fin 3) :
    rotation A v i = A (i+1) (v (i+2)) - A (i+2) (v (i+1)) := rfl

/-- Explicit operator norm estimates for the first four maps. -/
theorem gradient_bounds {A : Fin n → E →L[ℂ] F} (hb : 0 ≤ b) (h : ∀ i, ‖A i‖ ≤ b) :
    ‖gradient A‖ ≤ b ∧ ‖-gradient A‖ ≤ b ∧
    ‖divergence A‖ ≤ (n:ℝ) * b ∧ ‖-divergence A‖ ≤ (n:ℝ) * b := by
  have hg : ‖gradient A‖ ≤ b := by
    refine ContinuousLinearMap.opNorm_le_bound _ hb (fun u => ?_)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
    exact ((A i).le_opNorm u).trans (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  have hd : ‖divergence A‖ ≤ (n:ℝ) * b := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [divergence_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, b * ‖v‖ := by
        apply Finset.sum_le_sum
        intro i _
        exact ((A i).le_opNorm (v i)).trans
          (mul_le_mul (h i) (norm_le_pi_norm v i) (norm_nonneg _) hb)
      _ = _ := by simp [mul_assoc]
  exact ⟨hg, by rw [norm_neg]; exact hg, hd, by rw [norm_neg]; exact hd⟩

theorem rotation_bound {A : Fin 3 → E →L[ℂ] F} (hb : 0 ≤ b) (h : ∀ i, ‖A i‖ ≤ b) :
    ‖rotation A‖ ≤ 2*b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)
  have hA (j l : Fin 3) : ‖A j (v l)‖ ≤ b * ‖v‖ :=
    ((A j).le_opNorm (v l)).trans
      (mul_le_mul (h j) (norm_le_pi_norm v l) (norm_nonneg _) hb)
  rw [rotation_apply, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hA _ _) (hA _ _))

/-- Joint strong convergence of operator and input, needed when a
bounded spatially dependent coefficient intervenes between two maps. -/
def Moving (A : ℝ → Fin n → E →L[ℂ] F) (B : Fin n → E →L[ℂ] F) : Prop :=
  ∀ i, ∀ {u : ℝ → E} {v : E}, Tendsto u (𝓝[>] 0) (𝓝 v) →
    Tendsto (fun r => A r i (u r)) (𝓝[>] 0) (𝓝 (B i v))

theorem Moving.gradient {A : ℝ → Fin n → E →L[ℂ] F} {B : Fin n → E →L[ℂ] F}
    (h : Moving A B) {u : ℝ → E} {v : E} (hu : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun r => Sobolev.gradient (A r) (u r)) (𝓝[>] 0) (𝓝 (Sobolev.gradient B v)) :=
  tendsto_pi_nhds.mpr fun i => h i hu

theorem Moving.divergence {A : ℝ → Fin n → E →L[ℂ] F} {B : Fin n → E →L[ℂ] F}
    (h : Moving A B) {u : ℝ → Fin n → E} {v : Fin n → E} (hu : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun r => Sobolev.divergence (A r) (u r)) (𝓝[>] 0) (𝓝 (Sobolev.divergence B v)) := by
  simp_rw [divergence_apply]
  exact tendsto_finsetSum _ fun i _ => h i (tendsto_pi_nhds.mp hu i)

theorem Moving.rotation {A : ℝ → Fin 3 → E →L[ℂ] F} {B : Fin 3 → E →L[ℂ] F}
    (h : Moving A B) {u : ℝ → Fin 3 → E} {v : Fin 3 → E} (hu : Tendsto u (𝓝[>] 0) (𝓝 v)) :
    Tendsto (fun r => Sobolev.rotation (A r) (u r)) (𝓝[>] 0) (𝓝 (Sobolev.rotation B v)) := by
  refine tendsto_pi_nhds.mpr (fun i => ?_)
  exact (h (i+1) (tendsto_pi_nhds.mp hu (i+2))).sub (h (i+2) (tendsto_pi_nhds.mp hu (i+1)))

#print axioms gradient_bounds
#print axioms rotation_bound

end NonLocalLib.Application.C2Complete.Sobolev
