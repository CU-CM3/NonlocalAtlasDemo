module

public import NonLocalLib.Application.E5RawMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The integrated identity for the reference flow

First/last time pairings for positive slabs converge to the
initial pairing as the lower time tends to zero.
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

theorem reference_eq (hu : Boundary m f U)
    (hP : Entropy.Input volume (bond E 1) m (fun t => U t.toNNReal) P)
    (hi : IntegrableOn P (Ioc 0 t)) (ht : 0 < t) :
    Balance f U P t := by
  intro u
  let Z := (Ioc 0 t).indicator P
  let Y := fun s => ∫ r in (0:ℝ)..s, Z r
  let q := inverse E oneOrder (face u)
  have hz : Integrable Z := hi.integrable_indicator measurableSet_Ioc
  have hy : Continuous Y := intervalIntegral.continuous_primitive
    (fun _ _ => hz.intervalIntegrable) 0
  have ht' (s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : Y t - Y s = ∫ r in Ioc s t, P r := by
    have h : (∫ r in s..t, Z r) = ∫ r in Ioc s t, P r := by
      rw [intervalIntegral.integral_of_le hst]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact indicator_of_mem (show r ∈ Ioc 0 t from ⟨hs.trans_lt hr.1,hr.2⟩) P
    rw [← h,sub_eq_iff_eq_add']
    exact (intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := s) (c := t)
      hz.intervalIntegrable hz.intervalIntegrable).symm
  have hc : Continuous (fun s : ℝ => testing u (U s.toNNReal) - testing u (U t.toNNReal)) :=
    ((testing u).continuous.comp hP.time).sub continuous_const
  have hq : Continuous (fun s => ⟪Y t - Y s,q⟫) :=
    (continuous_const.sub hy).inner continuous_const
  have he : ∀ᶠ s in 𝓝[>] (0:ℝ), testing u (U s.toNNReal) - testing u (U t.toNNReal) =
      ⟪Y t - Y s,q⟫ := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds ht).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))] with s hs hs'
    have hs' : s < t := hs'
    have hp : Test (bond E 1) u.val q :=
      ⟨face_lift u,u.property.2.exists_bound_of_continuous u.property.1.continuous⟩
    rw [ht' s (le_of_lt hs) hs'.le]
    exact (hp.subtract (L1.integrable_coeFn _) (L1.integrable_coeFn _)).trans
      (hP.fixed s t hs hs'.le u.val u.property.1 u.property.2 q hp.toLift)
  have h := tendsto_nhds_unique (((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' he)
    ((hq.tendsto 0).mono_left nhdsWithin_le_nhds)
  rw [Real.toNNReal_zero,hu.initial,ht' 0 le_rfl ht.le] at h
  rw [intervalIntegral.integral_of_le ht.le]
  exact h

theorem reference (hm : 0 < m) (hf : MemLp (⇑f) ⊤ volume)
    (hu : Boundary m f U) :
    ∃ P, Integrated m f U P := by
  obtain ⟨P,hP⟩ := hu.input
  have hi (b : ℝ) (hb : 0 < b) := reference_int hm hf hu hP hb
  exact ⟨P,hi,hP.power,fun _ _ =>
    Eventually.of_forall fun t ht => reference_eq hu hP (hi t ht.1) ht.1⟩

#print axioms reference

end NonLocalLib.Application.E5Raw
