module

public import NonLocalLib.Application.M1GridSpectrum
import Mathlib.Tactic.Ring

/-!
# M1 · From the tensor transform to the spatial convolution

Du, Ju, Li and Qiao (2018), §3.2–3.3, Lemmas 3.2 and 3.3,
PDF pp. 7–8. The Fourier transform of the kernel is unnormalized.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic
open NonLocalLib.Kernel.DoubleWell
variable {M N : ℕ} [NeZero M] [NeZero N]

/-- Translate a sampled field between periodic origins. In particular
the centered spatial data and the offset kernel grid use the same
frequency multipliers. -/
lemma shift_formula (x : Field M N) (k j : Site M N) :
    F (fun i => x (i-j)) k = phase k j * F x k := by
  rw [F_sum,F_sum, ← Equiv.sum_comp (Equiv.addRight j)
    (fun i => phase k i * (x (i-j):ℂ)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Equiv.coe_addRight,add_sub_cancel_right,phase_add]
  ring

namespace Grid
variable (m : Grid M N)

def convolution (x : Field M N) (i : Site M N) :=
  m.area * ∑ j, m.J (i-j) * x j

lemma convolution_const (i : Site M N) :
    m.convolution (fun _ => 1) i = m.area * ∑ j, m.J j := by
  simp only [convolution,mul_one]
  congr 1
  exact Equiv.sum_comp (Equiv.subLeft i) m.J

lemma convolution_formula (x : Field M N) (k : Site M N) :
    F (m.convolution x) k = (m.area:ℂ) * (F m.J k * F x k) := by
  rw [F_sum]
  calc
    _ = (m.area:ℂ) * ∑ i, ∑ j, phase k i * (m.J (i-j):ℂ) * (x j:ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [convolution,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm,F_sum x,Finset.mul_sum (a := F m.J k)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul,← F_sum (fun i => m.J (i-j)) k,shift_formula]
      ring

lemma convolution_difference (x : Field M N) :
    m.diffusion x = m.convolution (fun _ => 1) * x - m.convolution x := by
  have hc : m.convolution (fun _ => 1) * x = (m.area * ∑ i, m.J i) • x := by
    funext i
    rw [Pi.mul_apply,m.convolution_const,Pi.smul_apply,smul_eq_mul]
  rw [hc]
  apply F_injective
  funext k
  rw [F_diffusion,F_sub,F_smul,convolution_formula,eigenvalue_formula,F_zero,Complex.ofReal_mul]
  ring

def pairing (x y : Field M N) := m.area * dot x y

-- claim: M1-result-2@1
/-- Lemma 3.3. The self-adjointness and positivity use the weighted
physical inner product. All statements use the same sampled kernel. -/
theorem spectrum :
    (∀ k, (m.eigenvalue k:ℂ) = (m.area:ℂ) * (F m.J 0 - F m.J k) ∧
      0 ≤ m.eigenvalue k) ∧ m.eigenvalue 0 = 0 ∧
    (∀ x k, F (m.diffusion x) k = (m.eigenvalue k:ℂ) * F x k) ∧
    (∀ x, m.diffusion (m.laplacian x) = m.laplacian (m.diffusion x)) ∧
    (∀ x y, m.pairing (m.diffusion x) y = m.pairing x (m.diffusion y)) ∧
    (∀ x, 0 ≤ m.pairing (m.diffusion x) x) ∧
    (∀ x, m.diffusion x = m.convolution (fun _ => 1) * x - m.convolution x) := by
  refine ⟨fun k => ⟨m.eigenvalue_formula k,m.eigenvalue_nonneg k⟩,
    m.eigenvalue_zero,m.F_diffusion,m.diffusion_commutes,?_,
    fun x => mul_nonneg m.area_pos.le (m.diffusion_positive x),m.convolution_difference⟩
  intro x y
  rw [pairing,pairing,m.diffusion_symmetric]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

#print axioms shift_formula
#print axioms convolution_formula
#print axioms spectrum

end Grid
end NonLocalLib.Application.M1.Periodic
