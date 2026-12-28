module

public import NonLocalLib.Application.E7FifthShear41
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Putting time slices into the jump space

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 4–6 and 11–12.
For H = (−Δ)^(−s/2), the squared gradient energy is the integral
of (2π|ξ|)^(2−2s) times the squared unitary Fourier transform.
No jump identity or time-decay estimate is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Dissipation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R ρ H₀ m ℓ θ F : ℝ} {f g W φ : E → ℝ}

open E6Continue.Spectral E6Conservation FourierTransform SchwartzMap
variable {v : Waves E} {σ : ℝ}

def order (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℝ) := (finrank ℝ E:ℝ) - 2*s

def gradient (s : ℝ) (v : Waves E) := ∫ ξ, fractional (2-2*s) v ξ

def Orders (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (s : ℝ) :=
  0 < s ∧ s < 1 ∧ 2*s < finrank ℝ E

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Orders.valid (hs : Orders E s) : order E s ∈ Ioo (0:ℝ) (finrank ℝ E) :=
  ⟨sub_pos.mpr hs.2.2,sub_lt_self _ (by linarith only [hs.1])⟩

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem Orders.power (hs : Orders E s) : 2-2*s ∈ Ioo (0:ℝ) 2 :=
  ⟨by linarith only [hs.2.1],by linarith only [hs.1]⟩

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem exponents : order E s+2 = exponent E (2-2*s) := by unfold order exponent; ring

#print axioms exponents

end Dissipation

end NonLocalLib.Application.E7Fifth
