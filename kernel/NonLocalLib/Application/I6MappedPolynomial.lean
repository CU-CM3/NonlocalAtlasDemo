module
public import NonLocalLib.Application.I6MappedNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · polynomial pullbacks and inverse bounds with nonconstant Jacobians
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth.Inverse
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
open H7Continue Reference
variable {d N M : ℕ} {h C A ρ s Y γ K L R : ℝ}
  {ι σ : Type*} [Fintype ι] [DecidableEq ι] {T : Board d h C N ι σ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {B : Base (Lp ℝ 2 (baseVol T)) F}

open NonLocalLib.Kernel.PolynomialSample Metric
variable {k l : ℕ} {f w : Plane d → ℝ} {g q : Plane d → Plane d}

variable {Ω : Set (Plane d)} {a : ℝ}
variable {m : MapCell Ω a}

structure Pullback (m : MapCell Ω a) (k : ℕ) (f : Plane d → ℝ)
    (g : Plane d → Plane d) : Prop where
  value : Continuous f
  gradient : Continuous g
  reference : ∃ w q, OnLines k w q ∧ ∀ x ∈ m.K.cell,
    f (m.φ x) = w x ∧ (m.jac x).adjoint (g (m.φ x)) = q x

namespace Pullback

theorem tensor {p t : First d} (ht : TensorHat t) (he : EqOn (p.u ∘ m.φ) t.u m.K.cell) :
    Pullback m d p.u p.grad :=
  ⟨p.cont,p.cgrad,_,_,ht.onLines,fun _ hx => ⟨he hx,m.transpose he hx⟩⟩

theorem zero (m : MapCell Ω a) (k : ℕ) :
    Pullback m k (fun _ => 0) (fun _ => 0) :=
  ⟨continuous_const,continuous_const,_,_,OnLines.const k 0,fun _ _ => ⟨rfl,map_zero _⟩⟩

theorem add (hf : Pullback m k f g) (hw : Pullback m k w q) :
    Pullback m k (fun x => f x+w x) (fun x => g x+q x) := by
  obtain ⟨f₁,g₁,h₁,t₁⟩ := hf.reference
  obtain ⟨f₂,g₂,h₂,t₂⟩ := hw.reference
  refine ⟨hf.value.add hw.value,hf.gradient.add hw.gradient,_,_,h₁.add h₂,?_⟩
  intro x hx
  rw [(t₁ x hx).1,(t₂ x hx).1,map_add,(t₁ x hx).2,(t₂ x hx).2]
  exact ⟨rfl,rfl⟩

theorem smul (hf : Pullback m k f g) (c : ℝ) :
    Pullback m k (fun x => c*f x) (fun x => c • g x) := by
  obtain ⟨w,q,h₁,t₁⟩ := hf.reference
  refine ⟨continuous_const.mul hf.value,(continuous_const (y := c)).smul hf.gradient,_,_,h₁.smul c,?_⟩
  intro x hx
  rw [(t₁ x hx).1,map_smul,(t₁ x hx).2]
  exact ⟨rfl,rfl⟩

theorem inverse (hf : Pullback m k f g) :
    a^2 * (∫ y in Ω, ‖g y‖^2) ≤ cellCost d k * ∫ y in Ω, f y ^ 2 := by
  obtain ⟨w,q,h₁,t₁⟩ := hf.reference
  have hx := m.gradient hf.gradient h₁.gradient (fun x hx => (t₁ x hx).2)
  have hy := m.value hf.value h₁.value (fun x hx => (t₁ x hx).1)
  have ht := mul_le_mul_of_nonneg_left (h₁.inverse m.K m.rad.le m.inside) m.pos.le
  rw [mul_assoc] at hx
  exact hx.trans <| ht.trans <| (le_of_eq (mul_left_comm _ _ _)).trans <|
    mul_le_mul_of_nonneg_left hy (cell_nonneg d k)

end Pullback

#print axioms Pullback.tensor
#print axioms Pullback.zero
#print axioms Pullback.add
#print axioms Pullback.smul
#print axioms Pullback.inverse

end NonLocalLib.Application.I6.Graded.Fifth.Inverse
