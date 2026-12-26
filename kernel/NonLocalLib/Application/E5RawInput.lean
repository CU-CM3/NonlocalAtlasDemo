module

public import NonLocalLib.Application.E5RawRecover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The zero-to-time identity for an arbitrary energy trace

Definition 2.2 of E5 gives an energy bound from zero and the
initial L¹ limit. We require neither continuity nor boundedness at
positive times. The proof chooses differentiability times of the
Bochner primitive once for all spatial tests.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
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


open E5Physical E5Velocity E6Continue.Distribution E6Continue.Density
variable {P Q : ℝ → Energy (bond E 1)} {W : ℝ → Dir E} {t : ℝ}

def RawEquations (m : ℝ) (U : ℝ≥0 → State E) (W : ℝ → Dir E) :=
    (∀ᵐ t : ℝ, 0 < t → HasTrace (W t) (pressure m ∘ ⇑(U t.toNNReal))) ∧
    ∀ b > (0:ℝ), MemLp W 2 (volume.restrict (Ioc 0 b)) ∧
      ∀ η, TimeTest 0 b η → ∀ p : Height, ∀ u : tests E,
        p.val 0 * (∫ t in Ioc 0 b, lin volume u.val (U t.toNNReal) * deriv η t) =
          ∫ t in Ioc 0 b, ⟪E5Physical.field p u,W t⟫ * η t

/-- A raw boundary trace, with positive-time continuity omitted.
Only the gradient part of the H¹ norm and separated tests are used. -/
structure EnergyTrace (m : ℝ) (f : State E) (U : ℝ≥0 → State E) : Prop where
  initial : U 0 = f
  start : ContinuousAt (fun t : ℝ => U t.toNNReal) 0
  data : ∀ b > (0:ℝ), IntegrableOn (fun t : ℝ => U t.toNNReal) (Ioc 0 b)
  extension : ∃ W : ℝ → Dir E, RawEquations m U W

/-- An integrated spatial identity on the original L¹ trace. -/
def Balance (f : State E) (U : ℝ≥0 → State E) (P : ℝ → Energy (bond E 1)) (t : ℝ) :=
  ∀ u : tests E, testing u f - testing u (U t.toNNReal) =
    ⟪∫ r in (0:ℝ)..t, P r,inverse E oneOrder (face u)⟫

structure Integrated (m : ℝ) (f : State E) (U : ℝ≥0 → State E)
    (P : ℝ → Energy (bond E 1)) : Prop where
  integrable : ∀ b > (0:ℝ), IntegrableOn P (Ioc 0 b)
  trace : ∀ᵐ t : ℝ, 0 < t → Power (bond E 1) m (U t.toNNReal) (P t)
  balance : ∀ b > (0:ℝ), ∀ᵐ t : ℝ, t ∈ Ioo 0 b → Balance f U P t

theorem differentiate_pairing (hi : IntegrableOn (fun r : ℝ => U r.toNNReal) (Ioc 0 b))
    (ht : t ∈ Ioo 0 b) (hd : HasDerivAt
      (fun r => ∫ s in (0:ℝ)..r, U s.toNNReal) (U t.toNNReal) t)
    (u : tests E) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..r, testing u (U s.toNNReal))
      (testing u (U t.toNNReal)) t := by
  apply ((testing u).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  have h : IntegrableOn (fun s : ℝ => U s.toNNReal) (Ioc 0 r) :=
    hi.mono_set (Ioc_subset_Ioc_right hr.2.le)
  rw [intervalIntegral.integral_of_le hr.1.le,Function.comp_apply,
    intervalIntegral.integral_of_le hr.1.le,(testing u).integral_comp_comm h]

theorem integrated_ae (h : EnergyTrace m f U) (hb : 0 < b)
    (hi : IntegrableOn P (Ioc 0 b))
    (htest : ∀ η, TimeTest 0 b η → ∀ u : tests E,
      (∫ t in Ioc 0 b, testing u (U t.toNNReal) * deriv η t) =
        ∫ t in Ioc 0 b, ⟪inverse E oneOrder (face u),P t⟫ * η t) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 b → Balance f U P t := by
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr (h.data _ hb)
  filter_upwards [hi'.ae_hasDerivAt_integral] with t ht ht' u
  have ht'' : t ∈ uIcc (0:ℝ) b := by
    rw [uIcc_of_le hb.le]
    exact Ioo_subset_Icc_self ht'
  have hd := differentiate_pairing (h.data _ hb) ht' (ht ht'' 0 left_mem_uIcc) u
  have hf := (testing u).continuous.continuousAt.comp h.start
  have hl : IntervalIntegrable (fun s : ℝ => testing u (U s.toNNReal)) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      ((testing u).integrable_comp (h.data _ hb))
  have hg : IntervalIntegrable (fun s => ⟪inverse E oneOrder (face u),P s⟫) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
      (Integrable.const_inner (𝕜 := ℝ) _ hi)
  have he := recover hb hf hl hg (fun η hη => by
    rw [intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_of_le hb.le]
    exact htest η hη u) ht' hd
  have hs := hi.mono_set (Ioc_subset_Ioc_right ht'.2.le)
  rw [intervalIntegral.integral_of_le ht'.1.le,integral_inner hs,real_inner_comm] at he
  rw [intervalIntegral.integral_of_le ht'.1.le]
  simpa only [Function.comp_apply,Real.toNNReal_zero,h.initial] using he

#print axioms integrated_ae

end NonLocalLib.Application.E5Raw
