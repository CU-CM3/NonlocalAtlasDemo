module

public import NonLocalLib.Application.E6FifthEvolution
public import NonLocalLib.Application.E6FifthRepresentatives
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Qualitative properties of the critical and fast flows

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
Theorem 2.4, p. 7. The Hölder constant is uniform on every strip t ≥ a
for arbitrary a > 0. It need not remain bounded as a tends to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E6StepIteration E6StepRows E6SmoothingEuler
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Continue E6Continue.Spectral E6Conservation
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m p c : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)}
    {T : ContractiveExtension.Flow (bounded (volume : Measure E))}
    {s t : ℝ≥0}

/-! ## E6 · A single representative on all time strips -/

section
def Interior (f : State E) (U : ℝ≥0 → State E) (α : ℝ) : Prop :=
  ∃ u : ℝ≥0 → E → ℝ,
    (∀ t > (0:ℝ≥0), u t =ᵐ[volume] U t) ∧
    (∀ a > (0:ℝ≥0), ∃ B ≥ (0:ℝ), ∀ t ≥ a, ∀ x, |u t x| ≤ B) ∧
    (0 ≤ f → OnStrips α u ∧
      ∀ t > (0:ℝ≥0), ∀ x, 0 ≤ u t x ∧ (U t ≠ 0 → 0 < u t x))

theorem positive_strips (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E, InitialData m σ f →
      ∀ U, FourierWeak hσ m f U → Interior f U α := by
  let : FractionalOrder E := ⟨σ,hσ⟩
  have hc := coefficient_pos (E:=E) hσ
  obtain ⟨J,T,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ hc hm
  obtain ⟨Z⟩ := constants (volume : Measure E) hc hm
  have hf : Flow volume (coefficient E σ) m J T.run := of_boundedFlow hm hc hT
  refine ⟨Z.rate,Z.rate_mem,?_⟩
  intro f hdata U hu
  obtain ⟨p,hp,hβ,hi⟩ := choose_p hσ.1 hm (data_admissible hdata)
  have hp' : pStar E m σ < p := by
    have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R:=ℝ) (M:=E))
    unfold decay ratio at hβ
    rw [pStar,div_lt_iff₀ hσ.1]
    field_simp at hβ
    linarith only [hβ]
  obtain ⟨u,hu',hr⟩ := hf.regular Z (hu.identify hm hT)
    (fun t _ => envelope_nonneg hσ hm hp' f t)
    (fun _ ht => formula21 hm hu hp hp' hi ht)
  refine ⟨u,fun t ht => (hu' t ht).1,?_,hr⟩
  intro a ha
  exact ⟨_,envelope_nonneg hσ hm hp' f a,fun t ht x =>
    ((hu' t (ha.trans_le ht)).2 x).trans (envelope_le hσ hm hp' f ha ht)⟩

#print axioms positive_strips

end

/-! ## E6 · Qualitative properties below and at the critical power -/

section
-- claim: E6-t2-4@1
/-- Theorem 2.4 on p. 7, with the positive-time interpretation of the
Hölder estimate and the smoothing exponents of (2.1) on p. 5.
`Interior` provides one pointwise representative and uniform bounds
on every strip, including strict positivity before extinction.
`rateC` is explicit and independent of the datum and the solution.
At p = ∞ the separate contraction bound applies. -/
theorem theorem24 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hm' : m ≤ mStar E σ) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E,
      (∃ p : ℝ≥0∞, ENNReal.ofReal (pStar E m σ) < p ∧ MemLp (⇑f) p volume) →
      ∀ U, FourierStrong hσ m f U →
      (m = mStar E σ → ∀ t, (∫ x, U t x) = ∫ x, f x) ∧
      (m < mStar E σ → ∃ τ > (0:ℝ≥0), ∀ t ≥ τ, U t = 0) ∧
      (∀ (g : State E) V, FourierStrong hσ m g V → ∀ s t, s ≤ t →
        ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (U s - V s)‖) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → ∀ s t, s ≤ t →
        eLpNorm (⇑(U t)) q volume ≤ eLpNorm (⇑(U s)) q volume) ∧
      (∀ p : ℝ, pStar E m σ < p → 0 < rateC E m σ p ∧
        (Integrable (fun x => |f x|^p) → ∀ t > (0:ℝ≥0),
          eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal
            (rateC E m σ p * (t:ℝ)^(-gammaP E m σ p) *
              normP volume p f ^ (deltaP E m σ p)))) ∧
      (∀ s t, s ≤ t → U s = 0 → U t = 0) ∧
      Interior f U α := by
  obtain ⟨α,hα,hr⟩ := positive_strips E hσ hm
  refine ⟨α,hα,?_⟩
  intro f hf U hu
  have hdata : InitialData m σ f := fun _ => hf
  have hw := hu.toFourierWeak
  refine ⟨fun he => mass_all hm he.ge hw,fun h => subcritical hm h hdata hw,?_,
    fun q hq _ _ hst => nonincreasing hm hw q hq hst,?_,
    fun _ _ hst => no_restart hm hw hst,hr f hdata U hw⟩
  · intro g V hv s t hst
    rcases hst.eq_or_lt with rfl|h
    · exact le_rfl
    exact positive_part hσ hm hu hv h
  intro p hp
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R:=ℝ) (M:=E))
  have h : m * (finrank ℝ E:ℝ) ≤ (finrank ℝ E:ℝ)-σ :=
    (le_max_iff.mp ((le_div_iff₀ hd).mp hm')).resolve_right (mul_pos hm hd).not_ge
  have hq : 1 ≤ pStar E m σ := (le_div_iff₀ hσ.1).mpr (by linarith only [h])
  exact ⟨rateC_pos E hσ hm hp,fun hi _ ht => formula21 hm hw (hq.trans hp.le) hp hi ht⟩

#print axioms theorem24

end

end NonLocalLib.Application.E6Fifth
