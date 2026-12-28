module

public import NonLocalLib.Kernel.SliceGriffith
public import NonLocalLib.Kernel.SliceConcavity
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Passage between representatives and the uniform energy plus L∞ bound -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

theorem action_ae (h : ℝ) (hf : u =ᵐ[volume] v) : action D f h u = action D f h v := by
  have ht := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hf
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf,ae_restrict_of_ae ht] with x hx hx'
  change u (x+h) = v (x+h) at hx'
  rw [rate,rate,hx,hx']

/-- A finite uniform bound on the sum, expressed in extended
nonnegative reals so an infinite essential supremum cannot disappear. -/
def Uniform (D : Set ℝ) (f : ℝ → ℝ) (s : ℕ → ℝ) (z : ℕ → ℝ → ℝ) (M : ℝ) :=
  ∀ n, ENNReal.ofReal (action D f (s n) (z n)) + eLpNorm (z n) ∞ (volume.restrict D) ≤
    ENNReal.ofReal M

theorem from_uniform (H : Potential f a b) (hD : IsOpen D) (hd : D ⊆ Ioo A B)
    (hab : A < B) (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    (hz : ∀ n, AEMeasurable (z n) volume)
    (hu : MemLp u 2 (volume.restrict D))
    (hv : Tendsto (fun n => eLpNorm (z n - u) 2 (volume.restrict D)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hw : Uniform D f s z M) :
    FiniteSBV D u ∧ (∀ᵐ x ∂volume.restrict D, |u x| ≤ M) ∧
    griffith D a b u ≤ ENNReal.ofReal (lowerLimit D f s z) := by
  let y := fun n => (hz n).mk (z n)
  have hy (n : ℕ) : Measurable (y n) := (hz n).measurable_mk
  have he (n : ℕ) : z n =ᵐ[volume] y n := (hz n).ae_eq_mk
  have hr (n : ℕ) : z n =ᵐ[volume.restrict D] y n := ae_restrict_of_ae (he n)
  have h₁ (n : ℕ) : action D f (s n) (z n) = action D f (s n) (y n) := action_ae _ (he n)
  have T : Data D f M A B s y u := by
    refine ⟨hD,hd,hab,hs,ht,hy,hu,?_,hM,?_,M,?_⟩
    · exact hv.congr fun n => eLpNorm_congr_ae ((hr n).sub EventuallyEq.rfl)
    · intro n
      apply ae_abs_bound (hy n) hM
      rw [← eLpNorm_congr_ae (hr n)]
      exact le_trans le_add_self (hw n)
    · intro n
      rw [← h₁ n]
      exact (ENNReal.ofReal_le_ofReal_iff hM).mp ((le_add_of_nonneg_right bot_le).trans (hw n))
  have h₂ : lowerLimit D f s z = lowerLimit D f s y := by
    unfold lowerLimit
    simp_rw [h₁]
  rw [h₂]
  exact T.griffith_lower H

#print axioms action_ae
#print axioms from_uniform
end NonLocalLib.Kernel.SliceLimit
