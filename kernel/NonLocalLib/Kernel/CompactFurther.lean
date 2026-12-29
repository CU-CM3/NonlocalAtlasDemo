module
public import NonLocalLib.Kernel.FrameDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sequence compactness criterion for a metric space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Observation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [MetricSpace H] [CompleteSpace H] {v : ℕ → H}

theorem compact_of_further (h : ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (v ∘ φ ∘ ψ)) :
    IsCompact (closure (range v)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  by_contra hcover
  have hf (n : ℕ) : ∃ m, n < m ∧ ∀ k ≤ n, ε ≤ dist (v m) (v k) := by
    by_contra! hm
    apply hcover
    refine ⟨v '' Iic n,(finite_Iic n).image v,?_⟩
    rintro _ ⟨m,rfl⟩
    simp only [mem_iUnion,mem_ball]
    rcases le_or_gt m n with h|h
    · exact ⟨v m,⟨m,h,rfl⟩,by simpa using hε⟩
    obtain ⟨k,hk,hd⟩ := hm m h
    exact ⟨v k,⟨k,hk,rfl⟩,hd⟩
  choose g hg hdist using hf
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ k => g k)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun n => hg (φ n)
  obtain ⟨ψ,hψ,hs⟩ := h φ hφ
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hs ε hε
  have hl := hN (N+1) (by omega) N le_rfl
  rcases Nat.exists_eq_succ_of_ne_zero (show ψ (N+1) ≠ 0 from
    (lt_of_le_of_lt (Nat.zero_le _) (hψ (Nat.lt_succ_self N))).ne') with ⟨p,hp⟩
  have hj : ψ N ≤ p := Nat.lt_succ_iff.mp (hp ▸ hψ (Nat.lt_succ_self N))
  simp only [Function.comp_apply,hp] at hl
  exact hl.not_ge (hdist (φ p) _ (hφ.monotone hj))

#print axioms compact_of_further

end NonLocalLib.Kernel.Observation
