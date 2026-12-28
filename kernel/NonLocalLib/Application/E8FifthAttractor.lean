module

public import NonLocalLib.Application.E8FifthNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · A single attractor in the dual-potential formulation

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
The hypotheses isolate the operator facts (22)–(31) and the
positive-time strong solution formulation from Section 3.2. The
argument derives scaling monotonicity, the absolute bound, the
stationary profile and uniform absolute convergence. It uses
neither a relative Harnack estimate nor a boundary Hölder estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {d : ℝ} {W V : ℝ → X → ℝ}

variable {E : Energy μ H}

theorem PositiveProfile.active [IsFiniteMeasure μ] (h : PositiveProfile μ G m S)
    (hz : μ ≠ 0) : Active μ (separated m S) := by
  obtain ⟨M,hb⟩ := h.bound
  have hn : (0 : X → ℝ) ≤ S := fun x => (h.pos x).le
  have hh : 0 < ∫ x, S x ∂μ := by
    refine (integral_nonneg hn).lt_of_ne ?_
    intro he
    have h₀ := (integral_eq_zero_iff_of_nonneg hn (hb.integrable μ)).mp he.symm
    let := ae_neBot.mpr hz
    obtain ⟨x,hx⟩ := h₀.exists
    exact (h.pos x).ne' hx
  exact ⟨1,one_pos,by simpa [separated] using hh⟩

-- claim: E8-t2-3@1
/-- Theorem 2.3, (16) and (17), in the strong dual-potential formulation.
Given one nonzero orbit, the same positive profile works for all
nonzero orbits. Separated solutions are unique up to null sets and
the elliptically normalized profile is unique pointwise. The two
errors in (17) converge to zero in the essential supremum norm.
The positive-time strong formulation and the Green/Dirichlet data
must be justified for each concrete operator. -/
theorem theorem23 [IsFiniteMeasure μ] (hm : 1 < m) (hk : Green μ G K)
    (hi : InverseOnBounded E G) (hu : Strong E G m u) (ha : Active μ u) :
    ∃ S, PositiveProfile μ G m S ∧ (∀ T, PositiveProfile μ G m T → T = S) ∧
      Strong E G m (separated m S) ∧ Active μ (separated m S) ∧
      (∀ T, Strong E G m (separated m T) → Active μ (separated m T) → T =ᵐ[μ] S) ∧
      (∀ U, Strong E G m U → Active μ U →
        Tendsto (fun τ => ENNReal.ofReal (τ^(exponent m)) *
          eLpNorm (U τ-separated m S τ) ⊤ μ) atTop (𝓝 0) ∧
        Tendsto (fun t => eLpNorm (v m U (exp t)-S) ⊤ μ) atTop (𝓝 0)) := by
  have hz : μ ≠ 0 := by
    obtain ⟨_,_,h⟩ := ha
    intro he
    rw [he] at h
    simp at h
  obtain ⟨S,hS,_⟩ := hu.construct hm hk ha
  refine ⟨S,hS,fun _ hT => hT.unique hS hm hk,hS.lift hm hk hi,hS.active hz,?_,?_⟩
  · exact fun _ hT hT' => (hT.converges hm hk hT' hS).identifies
  exact fun _ hU hU' => (hU.converges hm hk hU' hS).both

#print axioms theorem23

end NonLocalLib.Application.E8Fifth
