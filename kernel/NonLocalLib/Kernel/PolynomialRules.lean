module
public import NonLocalLib.Kernel.PolynomialSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closure rules for polynomial restrictions to a line
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PolynomialSample
open Polynomial Set
variable {k l : ℕ} {f g : ℝ → ℝ}

theorem Degree.weaken (hf : Degree k f) (h : k ≤ l) : Degree l f := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,hp.trans h,he⟩

theorem Degree.const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) :=
  ⟨C c,by simp,fun t => eval_C⟩

theorem Degree.affine (a b : ℝ) : Degree 1 (fun t => a + b*t) := by
  refine ⟨C a + C b * X,natDegree_add_le _ _ |>.trans (max_le ?_ ?_),?_⟩
  · simp
  · exact (natDegree_mul_le).trans (by simp)
  intro t
  simp

theorem Degree.add (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun t => f t + g t) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le hp hq),
    fun t => by rw [eval_add,he,hh]⟩

theorem Degree.mul (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun t => f t * g t) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hh⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),
    fun t => by rw [eval_mul,he,hh]⟩

theorem Degree.const_mul (hf : Degree k f) (a : ℝ) :
    Degree k (fun t => a * f t) := by
  simpa only [zero_add] using (Degree.const 0 a).mul hf

#print axioms Degree.weaken
#print axioms Degree.const
#print axioms Degree.affine
#print axioms Degree.add
#print axioms Degree.mul
#print axioms Degree.const_mul

end NonLocalLib.Kernel.PolynomialSample
