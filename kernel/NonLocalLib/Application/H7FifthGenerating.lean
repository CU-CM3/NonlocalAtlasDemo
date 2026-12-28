module

public import NonLocalLib.Application.H7FifthOperator
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Finite reconstruction from the transformed rows
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
open NonLocalLib.Application.H9Generating (conv)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}

/-- The homogeneous difference sequence Yⱼ = X₀ − Xⱼ obeys this relation
after application of the discrete inverse. Here U acts on the full pivot. -/
def DifferenceRows (α τ : ℝ) (n : ℕ) (U : E →ₗ[ℂ] E) (v : E) (Y : ℕ → E) : Prop :=
  ∀ j ≤ n, Y j + conv (rowCoeff α τ) (fun k => U (Y k)) j = switched j • v

def forcing (v : E) (q : ℂ) := (q/(1-q)) • v

def responseFunction (α τ : ℝ) (U : E →ₗ[ℂ] E) (v : E) (q : ℂ) :=
  resolve U (forcing v q) (l1Symbol α τ q)

theorem forcing_diff (a : Sector τ δ R θ) (v : E) :
    DifferentiableOn ℂ (forcing v) (sheet τ δ R θ) :=
  (differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id)
    (fun _ hz => no_pole a hz)).smul_const v

variable [CompleteSpace E]

theorem response_analytic (A : Narrow K d θ) (a : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) (v : E) :
    DifferentiableOn ℂ (responseFunction α τ U v) (sheet τ δ R θ) := by
  have hK := zero_lt_one.trans_le A.size
  apply ((inverse_analytic A a ha ha' Q hK).clm_apply (forcing_diff a v)).congr
  exact fun _ hq => (inverse_load A a ha ha' Q hK hq _).symm

-- claim: H7-t4-1@1
/-- Only the first n+1 rows are needed to reconstruct the first n+1
coefficients. The analytic remainder is produced explicitly. -/
theorem difference_expansion (A : Narrow K d θ) (a : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K)
    (h : DifferenceRows α τ n U x₀ Y) :
    Expansion n (responseFunction α τ U x₀) Y := by
  have hK := zero_lt_one.trans_le A.size
  have he := Expansion.polynomial Y n
  have hh := (he.add ((symbol_expansion ha ha' a.step n).product
    (he.map (continuousOperator Q hK)))).replace h
  obtain ⟨G,hG,hg⟩ := hh
  obtain ⟨H,hH,hh⟩ := (expansion_switched n).apply_const x₀
  have hd := (inverse_analytic A a ha ha' Q hK).mono (show disc ⊆ sheet τ δ R θ from
    subset_union_left)
  refine ⟨fun q => generatingInverse α τ Q hK q (H q - G q),
    hd.clm_apply (hH.sub hG),fun q hq => ?_⟩
  have hs : q ∈ sheet τ δ R θ := Or.inl hq
  have hf : forcing x₀ q = (prefixSum Y n q + l1Symbol α τ q • U (prefixSum Y n q)) +
      q^(n+1) • (H q - G q) := by
    have hw := hg q hq
    change prefixSum Y n q + l1Symbol α τ q • U (prefixSum Y n q) = _ at hw
    specialize hh q hq
    dsimp only at hh
    rw [forcing,hw,hh,smul_sub]
    abel
  rw [responseFunction,← inverse_load A a ha ha' Q hK hs,hf,map_add,
    inverse_left A a ha ha' Q hK hs,map_smul]

#print axioms difference_expansion

end NonLocalLib.Application.H7.Fifth
