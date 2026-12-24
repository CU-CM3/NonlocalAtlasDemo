module

public import NonLocalLib.Application.P19Averages
public import NonLocalLib.Application.P19Translation
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}
    [IsFiniteMeasure (volume.restrict D)]

/-- The potential with base point in the body as in (1.3). -/
def potential (σ : Measure (Pair d)) (p : Law) (r : ℝ) (u : Field D) :=
  (∫ z, body p r u z ∂σ) / r

/-- The zero index is unused. The theorem only concerns positive k. -/
def reciprocal (k : ℕ) : ℝ := (k : ℝ)⁻¹

-- claim: P19-t6-2@2
/-- Theorem 6.2, pp. 163–166. Prove compactness for the reciprocal
horizons by first passing to factorial indices. Projection and radial
reconstruction avoid any uniform Korn constant. Only compactness of
fixed-scale convolutions is used, independently of the energy bound. -/
theorem spatial (p : Law) (B : Averages D σ) {S : Set (Field D)} (cl : IsClosed S)
    {R C : ℝ} (rp : 0 ≤ R) (u : ℕ → Field D)
    (hu : ∀ k, 0 < k → u k ∈ bounded S R)
    (i : ∀ k, 0 < k → ∀ r : ℝ, 0 < r → Integrable (cost p r (u k)) σ)
    (j : ∀ k, 0 < k → Integrable (body p (reciprocal k) (u k)) σ)
    (h : ∀ k, 0 < k → potential σ p (reciprocal k) (u k) ≤ C) :
    ∃ v ∈ bounded S R, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, 0 < φ n) ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  have ip (n : ℕ) : 0 < index n := Nat.factorial_pos _
  have a : ∀ n, (u ∘ index) n ∈ bounded S R := fun n => hu _ (ip n)
  have comp := B.compactAll p rp a (fun n => i _ (ip n))
    (fun n => j _ (ip n)) (C := C) (fun n => h _ (ip n))
  obtain ⟨v,_,φ,mono,vlim⟩ := comp.tendsto_subseq (x := u ∘ index)
    (fun n => subset_closure (mem_range_self n))
  exact ⟨v,(bounded_closed cl R).mem_of_tendsto vlim
    (Eventually.of_forall fun n => a (φ n)),index ∘ φ,index_mono.comp mono,
    fun n => ip (φ n),vlim⟩

#print axioms spatial

end NonLocalLib.Application.P19.Steps
end
