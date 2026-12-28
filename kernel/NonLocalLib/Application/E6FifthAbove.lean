module

public import NonLocalLib.Application.E6FifthQualitative
public import NonLocalLib.Application.E6VariationResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The supercritical range and the initial-time qualification

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
PDF pp. 5–7, Theorems 2.2 and 2.4.

The continuity topology is uniform convergence in L¹ on compact time
intervals. For nonnegative data the positivity clause excludes the zero
state. The argument here does not give the separate signed-data Hölder
assertion when m ≥ 1.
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

abbrev supercritical (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {z : ℝ × ℝ // z.2 ∈ Ioo (0:ℝ) 2 ∧ mStar E z.2 < z.1}

def parameter (z : supercritical E) : Variation.domain E :=
  ⟨z.val,lt_of_le_of_lt (div_nonneg (le_max_right _ _) (by positivity)) z.property.2,
    z.property.1,by
      split
      · exact (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          z.property.2.le
      exact z.property.2⟩

def path (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : supercritical E × State E) : C(ℝ≥0,State E) :=
  Variation.solution E (parameter v.1,v.2)

theorem continuous_path (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    Continuous (path E) := by
  have h : Continuous (parameter (E:=E)) := continuous_subtypeVal.subtype_mk _
  exact (Variation.paths E).comp ((h.comp continuous_fst).prodMk continuous_snd)

-- claim: E6-t2-2@1
/-- Theorem 2.2, pp. 5–6. The theorem covers the order, mass, all extended
norms, smoothing, strong derivative, compact-time continuity and the
nonnegative regularity branch. Zero data remain zero. It does not
assert the missing signed-data regularity or the false zero-data
strict positivity. -/
theorem theorem22_parts (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : mStar E σ < m) :
    Continuous (path E) ∧
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ f : State E, ∀ U, FourierWeak hσ m f U →
      U = ⇑(path E (⟨(m,σ),hσ,hm⟩,f)) ∧ FourierStrong hσ m f U ∧
      (∀ t, (∫ x, U t x) = ∫ x, f x) ∧
      (∀ (g : State E) V, FourierWeak hσ m g V → ∀ s t, s ≤ t →
        ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (U s - V s)‖) ∧
      (∀ q : ℝ≥0∞, 1 ≤ q → ∀ s t, s ≤ t →
        eLpNorm (⇑(U t)) q volume ≤ eLpNorm (⇑(U s)) q volume) ∧
      (∀ p : ℝ, 1 ≤ p → 0 < rateC E m σ p ∧
        (Integrable (fun x => |f x|^p) → ∀ t > (0:ℝ≥0),
          eLpNorm (⇑(U t)) ⊤ volume ≤ ENNReal.ofReal (envelope m σ p f t))) ∧
      (∀ t, 0 ≤ f → (U t = 0 ↔ f = 0)) ∧ Interior f U α := by
  have hm₀ := lt_of_le_of_lt (div_nonneg (le_max_right _ _) (by positivity)) hm
  obtain ⟨α,hα,hr⟩ := positive_strips E hσ hm₀
  refine ⟨continuous_path E,α,hα,?_⟩
  intro f U h
  let z : supercritical E := ⟨(m,σ),hσ,hm⟩
  have hu := strong_of_weak hσ hm₀ h
  refine ⟨(Variation.canonical (parameter z) f).2.1 _ h,hu,mass_all hm₀ hm.le h,?_,
    fun q hq _ _ hst => nonincreasing hm₀ h q hq hst,?_,?_,
    hr _ (fun hh => (not_le.mpr hm hh).elim) _ h⟩
  · intro g V hv s t hst
    rcases hst.eq_or_lt with rfl|hst
    · exact le_rfl
    exact positive_part hσ hm₀ hu (strong_of_weak hσ hm₀ hv) hst
  · intro p hp
    have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R:=ℝ) (M:=E))
    have h₀ := (le_max_left _ _).trans_lt ((div_lt_iff₀ hd).mp hm)
    have hq : pStar E m σ < 1 := (div_lt_iff₀ hσ.1).mpr (by linarith only [h₀])
    exact ⟨rateC_pos E hσ hm₀ (hq.trans_le hp),fun hi _ ht =>
      formula21 hm₀ h hp (hq.trans_le hp) hi ht⟩
  intro t hf
  refine ⟨?_,fun hz => no_restart hm₀ h (show (0:ℝ≥0) ≤ t from bot_le)
    (h.initial.trans hz)⟩
  intro hz
  by_contra hn
  have he := mass_all hm₀ hm.le h t
  rw [hz,integral_congr_ae (Lp.coeFn_zero _ _ _)] at he
  simp only [Pi.zero_apply,integral_zero] at he
  exact (mass_pos hf hn).ne he

-- claim: E6-t9-2@1
/-- Section 9 uses the data of Theorem 8.3 throughout (p. 28).
Theorem 9.2 on p. 30 is proved here on every interior time strip,
with one spatially global representative and nonvanishing before T. -/
theorem alive_strips (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hf : InitialData m σ f) (hu : FourierStrong hσ m f U)
    (hn : ∀ t, 0 ≤ U t) (hT : U t ≠ 0) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ u : ℝ≥0 → E → ℝ,
      OnStrips α u ∧ (∀ s > (0:ℝ≥0), u s =ᵐ[volume] U s) ∧
      ∀ s > (0:ℝ≥0), s ≤ t → ∀ x, 0 < u s x := by
  obtain ⟨α,hα,hr⟩ := positive_strips E hσ hm
  obtain ⟨u,hv,_,hg⟩ := hr _ hf _ hu.toFourierWeak
  obtain ⟨hs,hp⟩ := hg (by rw [← hu.initial]; exact hn 0)
  exact ⟨α,hα,u,hs,hv,fun r h₀ hr x =>
    (hp r h₀ x).2 (fun hz => hT (no_restart hm hu.toFourierWeak hr hz))⟩

#print axioms theorem22_parts
#print axioms alive_strips

end NonLocalLib.Application.E6Fifth
