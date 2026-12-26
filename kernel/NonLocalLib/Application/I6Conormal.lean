module

public import NonLocalLib.Application.I6Spectral
public import NonLocalLib.Application.I6Vertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The harmonic lift and the Dirichlet-to-Neumann identity

Section 2.3 resolves the cylinder along the horizontal eigenbasis.
We start from the vertical differential equations (2.12), not a formula
for the flux or the solution. We construct the lift and compute its
energy, trace and weighted normal derivative. Testing at the bottom uses
the whole spectral trace space of (2.3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open Set Filter Topology MeasureTheory NonLocalLib.Kernel.Extension
open NonLocalLib.Application.N19.Spectral
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ℕ ℝ H} {e : ℕ → ℝ} {s : ℝ} {u : H} {U : ℝ → H}

def HarmonicLift (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (u : H) (U : ℝ → H) :=
  ∀ n, Vertical s (e n) (coord b u n) (fun t => ⟪b n, U t⟫)

theorem HarmonicLift.formula (h : HarmonicLift b e s u U)
    (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n) :
    ExtensionOf b e s u U :=
  fun n y hy => (h n).unique (canonical hs (he n) _) (he n) y hy

theorem exists_lift (b : HilbertBasis ℕ ℝ H) (hs : s ∈ Ioo (0 : ℝ) 1)
    (he : ∀ n, 0 < e n) (u : H) :
    ∃ U, HarmonicLift b e s u U ∧ U 0 = u := by
  have ex (t : ℝ) : ∃ w, ∀ n, ⟪b n, w⟫ = coord b u n * mode s (e n) t := by
    apply synth b (fun n => coord b u n * mode s (e n) t)
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      (parseval b u).summable
    rw [mul_pow, coord]
    have range := mode_range hs.1 (he n) t
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith only [range.1, range.2])
  choose U hU using ex
  refine ⟨U, ?_, coeff_ext b fun n => ?_⟩
  · intro n
    rw [show (fun t => ⟪b n, U t⟫) = (fun t => coord b u n * mode s (e n) t) from
      funext fun t => hU t n]
    exact canonical hs (he n) _
  · rw [hU, mode_value hs.1, mul_one, coord]

def spectralPair (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (u v : H) :=
  ∑' n, action s e (coord b u) n * coord b v n

def normal (s : ℝ) (U : ℝ → H) (v : H) (y : ℝ) :=
  -(y ^ (1 - 2*s) * ⟪deriv U y, v⟫)

-- claim: I6-t2-2@1
/-- Theorem 2.2, pp. 4–6. With the orthonormal eigenbasis of (2.1),
construct an extension for every spectral Hˢ trace. For any solution
of the vertical system (2.12) prove the L² trace, strong differentiability
at positive heights and distributional conormal limit. The pairing is
tested against all spectral Hˢ vectors. The sum of mode energies is
exactly d_s times the squared trace norm. This uses the spectral
representation of Section 2.3. -/
theorem normal_identity (hs : s ∈ Ioo (0 : ℝ) 1) (he : ∀ n, 0 < e n)
    (hu : NonLocalLib.Kernel.Extension.Finite s e (coord b u)) :
    (∃ U, HarmonicLift b e s u U ∧ U 0 = u) ∧
    HasSum (fun n => coord b u n ^ 2 * ∫ y in Ioi (0 : ℝ), density s (e n) y)
      (constant s * ∑' n, e n ^ s * coord b u n ^ 2) ∧
    ∀ U, HarmonicLift b e s u U →
      Tendsto U (𝓝[>] 0) (𝓝 u) ∧ (∀ y > 0, DifferentiableAt ℝ U y) ∧
      ∀ v : H, NonLocalLib.Kernel.Extension.Finite s e (coord b v) →
        Summable (fun n => action s e (coord b u) n * coord b v n) ∧
        Tendsto (normal s U v) (𝓝[>] 0) (𝓝 (constant s * spectralPair b e s u v)) := by
  refine ⟨exists_lift b hs he u, ?_, fun U h => distributional hs he hu (h.formula hs he)⟩
  have sum : Summable (fun n => e n ^ s * coord b u n ^ 2) := hu
  convert sum.hasSum.mul_left (constant s) using 1
  funext n
  rw [(energy hs (he n)).2]
  ring

#print axioms normal_identity

end NonLocalLib.Application.I6
