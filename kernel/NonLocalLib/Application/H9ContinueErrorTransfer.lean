module

public import NonLocalLib.Application.H9ContinueErrorCoeffs
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The exact discrete solution operator for an arbitrary right hand side
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

def transfer (B : ℕ → E →L[ℂ] E) (u : ℕ → E) (j : ℕ) :=
  ∑ i ∈ range (j+1), B (j-i) (u i)

def spike (j i : ℕ) : ℂ := if i = j then 1 else 0

theorem spike_expansion (h : j ≤ n) : Expansion n (fun z => z^j) (spike j) := by
  have he : (fun z : ℂ => z^j) = prefixSum (spike j) n := by
    funext z
    simp [prefixSum,spike,mem_range.mpr (Nat.lt_succ_of_le h)]
  rw [he]
  exact Expansion.polynomial _ _

theorem spike_conv (i j : ℕ) (u : ℕ → E) :
    conv (spike i) u j = if i ≤ j then u (j-i) else 0 := by
  rw [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => spike i a • u b)]
  simp [spike,ite_smul]

theorem Expansion.action (h : Expansion n P B) (g : Expansion n F u) :
    Expansion n (fun z => P z (F z)) (transfer B u) := by
  have hp : Expansion n (fun z => ∑ i ∈ range (n+1), z^i • P z (u i))
      (fun j => ∑ i ∈ range (n+1), conv (spike i) (fun r => B r (u i)) j) :=
    Expansion.finite_sum (range (n+1)) (f := fun i z => z^i • P z (u i))
      (a := fun i => conv (spike i) (fun r => B r (u i)))
      fun i hi => (spike_expansion (Nat.le_of_lt_succ (mem_range.mp hi))).product
        (h.evaluate (u i))
  have hc (j : ℕ) (hj : j ≤ n) :
      (∑ i ∈ range (n+1), conv (spike i) (fun r => B r (u i)) j) = transfer B u j := by
    unfold transfer
    simp only [spike_conv]
    rw [← sum_subset (range_mono (Nat.succ_le_succ hj)) (f := fun i =>
      if i ≤ j then B (j-i) (u i) else 0)
      (fun i _ hi => ite_eq_right (by simpa using hi))]
    exact sum_congr rfl fun _ hi => ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))
  obtain ⟨L,hL,h₁⟩ := hp.replace hc
  obtain ⟨G,hG,h₂⟩ := g
  refine ⟨fun z => L z + P z (G z),hL.fun_add (h.differentiable.clm_apply hG),fun z hz => ?_⟩
  dsimp only
  rw [h₂ z hz,map_add,map_smul,prefixSum,map_sum]
  simp only [map_smul,h₁ z hz,add_assoc,smul_add]

theorem transfer_add (B : ℕ → E →L[ℂ] E) (u v : ℕ → E) (n : ℕ) :
    transfer B (fun j => u j+v j) n = transfer B u n + transfer B v n := by
  simp [transfer,sum_add_distrib]

theorem transfer_sum (B : ℕ → E →L[ℂ] E) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ → E) (n : ℕ) :
    transfer B (fun j => ∑ i ∈ s, f i j) n = ∑ i ∈ s, transfer B (f i) n := by
  simp only [transfer,map_sum]
  rw [sum_comm]

theorem transfer_eq (B : ℕ → E →L[ℂ] E) (he : ∀ j ≤ n, u j = v j) :
    transfer B u n = transfer B v n :=
  sum_congr rfl fun j hj => by rw [he _ (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem transfer_scalar (B : ℕ → E →L[ℂ] E) (c : ℂ) (w : ℕ → ℂ) (x : E) (n : ℕ) :
    transfer B (fun j => (c * w j) • x) n = (c • conv w B n) x := by
  change _ = evaluation x (c • conv w B n)
  rw [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => w i • B j)]
  simp only [transfer,map_sum,map_smul,Finset.smul_sum,mul_smul]
  rfl

variable [CompleteSpace E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem transfer_conv (hp : Expansion n P B) (hf : Expansion n f w) (u : ℕ → E) :
    transfer B (conv w u) n = transfer (conv w B) u n := by
  have h := hp.action (hf.product (Expansion.polynomial u n))
  have g := (hf.product hp).action (Expansion.polynomial u n)
  simp only [map_smul] at h
  exact h.unique g

theorem Admissible.solve {W AW : ℕ → E} (g : Admissible k τ α δ R θ M (inverseAt M))
    (hw : ∀ j ≤ n, graph M (W j) (AW j))
    (he : ∀ j ≤ n, conv (weights k τ α) W j - AW j = u j) :
    W n = transfer (coeff (response k τ α (inverseAt M))) u n :=
  (g.expansion hw (Expansion.polynomial u n) he).unique
    ((vector_expansion (g.holomorphic.mono Set.subset_union_left) n).action
      (Expansion.polynomial u n))

#print axioms Admissible.solve

end NonLocalLib.Application.H9Continue
