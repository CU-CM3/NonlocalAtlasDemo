module

public import NonLocalLib.Kernel.ImplicitFlow
public import NonLocalLib.Kernel.OleinikTrace

/-!
# De Pablo, Quirós, Rodríguez and Vázquez, Lemma 4.1, PDF pp. 14–15

Here H is the vector-valued L² space of gradients on the half-space.
The time measure is volume on [0,T]. The backwards test is an input.
-/

public section

open MeasureTheory Set NonLocalLib.Kernel ImplicitFlow Oleinik

namespace NonLocalLib.Application.E5

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → X → ℝ} {g : ℝ → H} {T m : ℝ}

-- claim: E5-t2-1@1
/-- Uniqueness step in Lemma 4.1. From the tested identity for two
extension solutions and continuous L¹ distance, prove agreement at
all times. To conclude agreement of the extensions we require a
single-valued lift on a.e. classes of the signed boundary pressure.
Harmonic lifting, test admissibility and existence remain inputs. -/
theorem harmonicUnique {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (hm : 0 < m) (ht : 0 < T) (c : ContinuousGap μ T u v)
    (s : Test μ T (pressure m) u v g) (L : (X → ℝ) → Y → ℝ)
    (congr : ∀ {f h}, f =ᵐ[μ] h → L f =ᵐ[ν] L h) :
    ∀ t ∈ Icc 0 T, u t =ᵐ[μ] v t ∧
      L (pressure m ∘ u t) =ᵐ[ν] L (pressure m ∘ v t) := by
  intro t h
  have eq := (s.uniq (pressure_strict hm) ht c).1 t h
  refine ⟨eq,congr ?_⟩
  filter_upwards [eq] with x hx
  exact congrArg (pressure m) hx

#print axioms harmonicUnique

end NonLocalLib.Application.E5
