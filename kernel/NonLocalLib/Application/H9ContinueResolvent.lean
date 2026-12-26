module

public import NonLocalLib.Application.H9ContinueProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# H9 · The resolvent of the finite corrected recurrence

W and AW are the first entries of the graph of the spatial
operator. Only the action of the resolvent on these graph pairs
is needed. In particular the spatial operator need not be bounded.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open NonLocalLib.Application.H9Generating

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {W AW f : ℕ → E} {d : ℂ → ℂ} {w : ℕ → ℂ}
  {R : ℂ → E →L[ℂ] E} {F : ℂ → E}

def Resolves (n : ℕ) (d : ℂ → ℂ) (R : ℂ → E →L[ℂ] E) (W AW : ℕ → E) : Prop :=
  ∀ z ∈ disc, ∀ j ≤ n, R z (d z • W j - AW j) = W j

theorem Resolves.polynomial (h : Resolves n d R W AW) (z : ℂ) (hz : z ∈ disc) :
    R z (d z • prefixSum W n z - prefixSum AW n z) = prefixSum W n z := by
  simp only [prefixSum,Finset.smul_sum,← sum_sub_distrib,map_sum]
  apply sum_congr rfl
  intro i hi
  rw [smul_comm (d z),← smul_sub,map_smul,h z hz i (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- If the right side and symbol are known through degree n, the
finite recurrence forces the same expansion for its solution
through degree n. The exact tail is constructed explicitly. -/
theorem Resolves.expansion (h : Resolves n d R W AW) (hd : Expansion n d w)
    (hR : DifferentiableOn ℂ R disc) (hf : Expansion n F f)
    (step : ∀ j ≤ n, conv w W j - AW j = f j) :
    Expansion n (fun z => R z (F z)) W := by
  have hh := ((hd.product (Expansion.polynomial W n)).sub
    (Expansion.polynomial AW n)).replace step
  obtain ⟨G,hG,he⟩ := hh
  obtain ⟨H,hH,hs⟩ := hf
  refine ⟨fun z => R z (H z-G z),hR.clm_apply (hH.sub hG),fun z hz => ?_⟩
  have hsub : F z = d z • prefixSum W n z - prefixSum AW n z + z^(n+1) • (H z-G z) := by
    have hx := he z hz
    dsimp only at hx
    rw [hx,hs z hz,smul_sub]
    abel
  dsimp only
  rw [hsub,map_add,h.polynomial z hz,map_smul]

#print axioms Resolves.expansion

end NonLocalLib.Application.H9Continue
