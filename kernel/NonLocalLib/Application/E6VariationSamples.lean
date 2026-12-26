module

public import NonLocalLib.Application.E6VariationOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Simultaneous approximation on expanding balls

At each scale finitely many balls suffice. Countability permits a single
subsequence on which all the averages converge.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

open TopologicalSpace

omit [Nontrivial E] in
theorem samples (R : ℕ → ℝ) (hr : ∀ k, 0 < R k)
    (hb : ∀ n, ∀ᵐ x, |v n x| ≤ B) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ k : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ l ≥ N,
      ∀ x ∈ closedBall (0:E) k, ∃ z : E, x ∈ ball z (R k) ∧
        dist (avg (v (j i)) z (R k)) (avg (v (j l)) z (R k)) ≤ (1/2:ℝ)^k := by
  let z := denseSeq E
  let F := fun (n : ℕ) (a : ℕ × ℕ) => avg (v n) (z a.1) (R a.2)
  let D := fun _ : ℕ × ℕ => Icc (-B) B
  have hd : IsCompact (univ.pi D) := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hD : ∀ n, F n ∈ univ.pi D := fun n i _ =>
    abs_le.mp (avg_bound (hb n) (z i.1) (hr i.2))
  obtain ⟨G,_,j,hj,hg⟩ := hd.tendsto_subseq hD
  refine ⟨j,hj,fun k => ?_⟩
  have hcover : closedBall (0:E) k ⊆ ⋃ i, ball (z i) (R k) := by
    intro x _
    obtain ⟨i,hi⟩ := (denseRange_denseSeq E).exists_dist_lt x (hr k)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨I,hI⟩ := (isCompact_closedBall (0:E) k).elim_finite_subcover
    (fun i => ball (z i) (R k)) (fun _ => isOpen_ball) hcover
  have h₁ : ∀ᶠ n in atTop, ∀ i ∈ I, dist (F (j n) (i,k)) (G (i,k)) < (1/2:ℝ)^k / 2 := by
    apply (eventually_all_finset I).mpr
    intro i _
    exact Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp hg (i,k)) _ (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h₁
  refine ⟨N,fun i hi l hl x hx => ?_⟩
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hI hx)
  refine ⟨z a,hx,(dist_triangle _ (G (a,k)) _).trans ?_⟩
  rw [dist_comm (G (a,k))]
  exact (add_le_add (hN i hi a ha).le (hN l hl a ha).le).trans_eq (add_halves _)

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
