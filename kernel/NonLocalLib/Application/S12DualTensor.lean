module

public import NonLocalLib.Application.S12DualIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# S12 · Tensor products and the diagonal pairing of two grids
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set MeasureTheory Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [Fintype ι]
variable {h : ι → ℝ} {k l : ι → ℤ}


abbrev Atom := ℝ → ℝ → ℤ → ℝ

def tensorAtom (f : Atom) (h : ι → ℝ) (k : ι → ℤ) (x : ι → ℝ) :=
  ∏ i, f (h i) (x i) (k i)

def Coupled (f g : Atom) : Prop :=
  ∀ {d : ℝ}, 0 < d → ∀ a b : ℤ, Integrable (fun x => f d x a * g d x b)

theorem tensorAtom_integrable (hh : ∀ i, 0 < h i) {f g : Atom} (a : Coupled f g)
    (k l : ι → ℤ) :
    Integrable (fun x => tensorAtom f h k x * tensorAtom g h l x) := by
  simp only [tensorAtom,← Finset.prod_mul_distrib]
  exact Integrable.fintype_prod (μ := fun _ : ι => volume (α:=ℝ))
    (f:=fun i x => f (h i) x (k i) * g (h i) x (l i)) (fun i => a (hh i) _ _)

theorem tensorAtom_integral (h : ι → ℝ) (f g : Atom) (k l : ι → ℤ) :
    (∫ x, tensorAtom f h k x * tensorAtom g h l x) =
      ∏ i, ∫ t, f (h i) t (k i) * g (h i) t (l i) := by
  simp only [tensorAtom,← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (E := fun _ : ι => ℝ)
    (fun i t => f (h i) t (k i) * g (h i) t (l i))

theorem dual_pairing (hh : ∀ i, 0 < h i) {g : Atom} {A : ℝ}
    (a : ∀ {d : ℝ}, 0 < d → ∀ m n : ℤ,
      (∫ t, dualFactor d t m * g d t n) = if m=n then A*d else 0)
    (k l : ι → ℤ) :
    (∫ x, tensorAtom dualFactor h k x * tensorAtom g h l x) =
      if k=l then A^Fintype.card ι * (∏ i, h i) else 0 := by
  rw [tensorAtom_integral]
  split
  next e =>
    subst l
    simp only [a (hh _),ite_true,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  next e =>
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext e)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [a (hh i),ite_eq_right hi]

theorem coupled_factor : Coupled factor factor := by
  intro d hd a b
  exact cross_integrable (phi_measure _ _) (phi_measure _ _)
    (tensor_integrable_1d hd a).1 (tensor_integrable_1d hd b).1

theorem coupled_dual : Coupled dualFactor dualFactor := by
  intro d hd a b
  exact cross_integrable (test_measure _ _) (test_measure _ _)
    (test_integrable_1d hd a) (test_integrable_1d hd b)

theorem coupled_mixed : Coupled dualFactor factor := by
  intro d hd a b
  exact cross_integrable (test_measure _ _) (phi_measure _ _)
    (test_integrable_1d hd a) (tensor_integrable_1d hd b).1

theorem factor_L2 (hh : ∀ i, 0 < h i) (k : ι → ℤ) :
    (∫ x, tensorAtom factor h k x * tensorAtom factor h k x) ≤
      400^Fintype.card ι * (∏ i, h i) := by
  rw [tensorAtom_integral]
  calc
    _ ≤ ∏ i, 400*h i := Finset.prod_le_prod₀
      (fun i _ => integral_nonneg fun x => mul_self_nonneg _)
      (fun i _ => (tensor_integrable_1d (hh i) (k i)).2)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

end NonLocalLib.Application.S12.Interpolation
