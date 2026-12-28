module

public import NonLocalLib.Application.H3FifthTimeModulus
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · The inverse time change violates the operator stability modulus law
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open Real
namespace Kinetic
variable {g : ℝ → ℝ} {κ a y : ℝ} {z : ℂ}

open Function
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {k : E →+ ℝ} {μ : Measure E}
    {p : ℝ → E → ℝ}
open NonLocalLib.Kernel.InverseClock NonLocalLib.Kernel.RandomTime Orbit
variable {U : W → ℝ → ℝ}
variable {V : Type*} {χ : V → (E →+ ℝ)} {ψ : V → ℂ}
variable [NormedSpace ℝ E] [LocallyCompactSpace E] [μ.IsAddHaarMeasure] [μ.InnerRegular]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

-- claim: H3-t4-3@1
/-- Journal pp. 633–634. For every positive time, the characteristic
function of A(E(t)) cannot satisfy the operator-stability modulus law.
This includes a spatial operator action with centering, since a shift
has unit characteristic modulus. The proof uses actual path laws, the
operational densities, dual scaling, and a stable Laplace transform;
it neither assumes the growth inequalities nor a stable tail estimate. -/
theorem DualDilation.not_stable [SFinite μ] [ProperSpace V] [Nontrivial V]
    (o : DualDilation P A χ) (h : Increments P A) (d : Densities μ p)
    (hd : Marginals P A μ p) (c : ClockLaw Q U g β) (hg : Stable g β κ) (ht : 0 < t) :
    ¬ ModulusLaw (processFourier P Q A U χ t) := by
  choose ψ hψ using (fun v : V => h.exponential (o.spatial v))
  have hs : Exponents P A χ ψ := hψ
  have hm := h.characteristic c hg ht o.spatial hψ
  have hr := o.real_scales h hd hs
  have hz : processFourier P Q A U χ t 0 = 1 := by
    simp [processFourier,o.zero,wave]
  intro h₁
  exact excludes_operator_form hg ht hm hr (fun _ hu => o.exponents h hs hu)
    (h₁.form (o.continuous_process h c t) hz (o.strict_process h d hd c hg ht))

namespace DualDilation
#print axioms not_stable
end DualDilation

end Kinetic

end NonLocalLib.Application.H3Fifth
