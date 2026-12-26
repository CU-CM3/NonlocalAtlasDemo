module

public import NonLocalLib.Application.H7ContinueResponse
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H7 · Auxiliary time grids in the Hilbert space

A coercive shifted operator is onto by Lax–Milgram. Solving each
row recursively gives an actual sequence, including for the grid in
the original infinite-dimensional space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {α β c : ℝ} {F L : H →L[ℝ] H}

def Rows (α β : ℝ) (X Z : ℕ → H) : Prop :=
  ∀ j e, L1 α (fun k => ⟪e,X k⟫) j + β * ⟪e,Z j⟫ = 0

theorem shifted_onto [CompleteSpace H] (hc : 0 < c)
    (h : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪W α 0 • F z + β • L z,z⟫) :
    ∀ y, ∃ z, W α 0 • F z + β • L z = y := by
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let B := I.comp (W α 0 • F + β • L)
  have he (z t : H) : B z t = ⟪W α 0 • F z + β • L z,t⟫ := rfl
  have hb : IsCoercive B := by
    refine ⟨c,hc,fun z => ?_⟩
    rw [he,mul_assoc,← sq]
    exact h z
  intro y
  obtain ⟨z,hz⟩ := hb.continuousLinearEquivOfBilin.surjective y
  refine ⟨z,ext_inner_right ℝ fun t => ?_⟩
  rw [← he,← hb.continuousLinearEquivOfBilin_apply,hz]

def gridSolve (α : ℝ) (F : H →L[ℝ] H) (R : H → H) (x : H) (n : ℕ) : H :=
  Nat.strongRecOn (motive := fun _ => H) n fun j f =>
    R (W α j • x + ∑ i ∈ (range j).attach,
      (W α (j-(i.val+1))-W α (j-i.val)) • F (f i.val (mem_range.mp i.property)))

theorem grid_equation (α : ℝ) (F : H →L[ℝ] H) (R : H → H) (x : H) (j : ℕ) :
    gridSolve α F R x j = R (W α j • x +
      ∑ i ∈ range j, (W α (j-(i+1))-W α (j-i)) • F (gridSolve α F R x i)) := by
  rw [← sum_attach,gridSolve,Nat.strongRecOn_eq]
  rfl

theorem grid_exists [CompleteSpace H] (hc : 0 < c)
    (h : ∀ z, c * ‖z‖ ^ 2 ≤ ⟪W α 0 • F z + β • L z,z⟫) (x : H) :
    ∃ X Z : ℕ → H, X 0 = x ∧ (∀ j, X (j+1) = F (Z j)) ∧
      Rows α β X (fun j => L (Z j)) := by
  choose R hR using shifted_onto hc h
  let Z := gridSolve α F R x
  let X := fun i => Nat.casesOn (motive := fun _ => H) i x (fun j => F (Z j))
  refine ⟨X,Z,rfl,fun j => rfl,?_⟩
  intro j e
  have eq : W α 0 • F (Z j) + β • L (Z j) = W α j • x +
      ∑ i ∈ range j, (W α (j-(i+1))-W α (j-i)) • F (Z i) := by
    have hh := grid_equation α F R x j
    change Z j = R _ at hh
    rw [hh]
    exact hR _
  have ht := congrArg (fun z => ⟪e,z⟫) eq
  simp only [inner_add_right,inner_sum,real_inner_smul_right] at ht
  have he := row_history α 0 (fun k => ⟪e,X k⟫) j
  simp only [row,zero_mul,add_zero] at he
  rw [he]
  have e0 : X 0 = x := rfl
  have es (i : ℕ) : X (i+1) = F (Z i) := rfl
  simp only [e0,es]
  linarith only [ht]

#print axioms grid_exists

end NonLocalLib.Application.H7Continue
