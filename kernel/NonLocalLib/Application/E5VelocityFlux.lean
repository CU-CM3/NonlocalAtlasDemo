module

public import NonLocalLib.Application.E5PhysicalWeak
public import NonLocalLib.Application.E5VelocityDerivative
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The physical boundary flux

The same full-measure set of times works for every compact tensor.
The proof differentiates the integrated equation, pairing the
Bochner primitives only after establishing their differentiability.
In particular an exceptional set is not chosen separately for every
spatial test.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Velocity
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


open E5Physical E6Continue.Distribution
variable {W : ℝ → Dir E} {Q : ℝ → State E}

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem test_bounded (u : tests E) :
    ∃ K, E6TimePairing.Bounded u.val K := by
  obtain ⟨K,hK⟩ := u.property.2.exists_bound_of_continuous u.property.1.continuous
  exact ⟨K,u.property.1.continuous.measurable,fun x => by
    rw [← Real.norm_eq_abs]
    exact hK x⟩

def testing (u : tests E) : State E →L[ℝ] ℝ where
  toFun := lin volume u.val
  map_add' f g := by
    obtain ⟨_,h⟩ := test_bounded u
    rw [lin,lin,lin,← integral_add (h.finite f) (h.finite g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx,Pi.add_apply,add_mul]
  map_smul' r f := by
    rw [RingHom.id_apply,lin,lin,← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r f] with x hx
    rw [hx,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]
  cont := lin_cts (show Test (bond E 1) u.val (inverse E oneOrder (face u)) from
    ⟨face_lift u,u.property.2.exists_bound_of_continuous u.property.1.continuous⟩)

theorem primitive (hU : Continuous U) (hW : Equations m U W) (ha : 0 < a)
    (hb : a ≤ b) (p : Height) (u : tests E) :
    p.val 0 * testing u (U a.toNNReal) - p.val 0 * testing u (U b.toNNReal) =
      ⟪E5Physical.field p u,∫ t in a..b, W t⟫ := by
  obtain ⟨hg,he⟩ := hW.2 a b ha hb
  have hi := hg.integrable (by norm_num)
  have hc : Continuous (fun t : ℝ => p.val 0 * testing u (U t.toNNReal)) :=
    continuous_const.mul ((testing u).continuous.comp (hU.comp continuous_real_toNNReal))
  rw [intervalIntegral.integral_of_le hb,← integral_inner hi]
  apply integrate hc hb (Integrable.const_inner (𝕜 := ℝ) _ hi)
  intro η hη
  rw [← he η hη p u,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_assoc _ _ _)

def Flux (U : ℝ≥0 → State E) (m : ℝ) (Q : ℝ → State E) :=
  ∀ W, Equations m U W → ∀ a b : ℝ, 0 < a → a < b →
    ∀ᵐ t ∂volume.restrict (Ioc a b), ∀ p : Height, ∀ u : tests E,
      ⟪E5Physical.field p u,W t⟫ + p.val 0 * (∫ x, Q t x * u.val x) = 0

theorem flux (hU : Continuous U) (hQ : Derivative U Q) (m : ℝ) : Flux U m Q := by
  intro W hW a b ha hb
  have hi := (hW.2 a b ha hb.le).1.integrable (by norm_num)
  have hw := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hi
  have hu := (hQ a ha).2.2.filter_mono (ae_mono (Measure.restrict_mono
    (show Ioc a b ⊆ Ioi a from Ioc_subset_Ioi_self) le_rfl))
  rw [ae_restrict_iff' measurableSet_Ioc] at hu ⊢
  filter_upwards [hw.ae_hasDerivAt_integral,hu] with t ht hu ht' p u
  have ht'' : t ∈ uIcc a b := by rw [uIcc_of_le hb.le]; exact Ioc_subset_Icc_self ht'
  have hprim := ht ht'' a left_mem_uIcc
  let A := fun s : ℝ => p.val 0 * testing u (U s.toNNReal)
  let B := fun s : ℝ => ⟪E5Physical.field p u,∫ t in a..s, W t⟫
  have ha' : HasDerivAt A (p.val 0 * testing u (Q t)) t :=
    ((testing u).hasFDerivAt.comp_hasDerivAt t (hu ht')).const_mul _
  have hb' : HasDerivAt B ⟪E5Physical.field p u,W t⟫ t := by
    simpa only [inner_zero_left,add_zero] using
      (hasDerivAt_const t (E5Physical.field p u)).inner ℝ hprim
  have he : B =ᶠ[𝓝 t] fun s => A a - A s := by
    filter_upwards [Ioi_mem_nhds ht'.1] with s hs
    exact (primitive hU hW ha (le_of_lt hs) p u).symm
  have h := hb'.unique ((ha'.const_sub (A a)).congr_of_eventuallyEq he)
  exact eq_neg_iff_add_eq_zero.mp h

#print axioms flux

end NonLocalLib.Application.E5Velocity
