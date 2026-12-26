module

public import NonLocalLib.Kernel.ImplicitFlow
public import NonLocalLib.Kernel.OleinikTrace

/-!
# De Pablo, Quirós, Rodríguez and Vázquez, Theorem 6.1, PDF pp. 16–17

Here H is the scalar L² space on the whole domain and g is the
difference of the fractional gradients. The time measure is volume on [0,T]. The backwards test is an input.
-/

public section

open MeasureTheory Set NonLocalLib.Kernel ImplicitFlow Oleinik

namespace NonLocalLib.Application.E6

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → X → ℝ} {g : ℝ → H} {T m : ℝ}

-- archived version: E6-t6-1@2
/-- Uniqueness from the Oleinik test. Integrate the fractional flux
over the ordered triangle, prove coincidence in space-time and lift it
to each time slice. All positive powers work once the displayed test,
integrability and continuity assumptions hold. No existence or
regularity argument producing those assumptions is included. -/
theorem fractionalUnique (hm : 0 < m) (ht : 0 < T) (c : ContinuousGap μ T u v)
    (s : Test μ T (pressure m) u v g) :
    (∀ t ∈ Icc 0 T, u t =ᵐ[μ] v t) ∧ (∫ t, g t ∂period T) = 0 :=
  s.uniq (pressure_strict hm) ht c

#print axioms fractionalUnique

end NonLocalLib.Application.E6
