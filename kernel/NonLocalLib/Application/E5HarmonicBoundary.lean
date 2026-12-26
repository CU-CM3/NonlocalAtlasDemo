module

public import NonLocalLib.Application.E5HarmonicTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Identification of the boundary evolution

Every continuous L¹ trace satisfying the compact separated tests is
the contraction trajectory. Conversely, the zero-residual harmonic lift
of a Fourier weak trajectory supplies precisely these tests.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

open E6Continue.Distribution

variable {G : ℝ → Sobolev E oneOrder} {H : ℝ → Modes E} {η : ℝ → ℝ}

theorem Boundary.input (h : Boundary m f U) :
    ∃ P : ℝ → Energy (bond E 1), Entropy.Input volume (bond E 1) m
      (fun t => U t.toNNReal) P := by
  obtain ⟨G,H,ht,hi⟩ := h.energy
  have hc : Continuous (fun t : ℝ => U t.toNNReal) := h.time.comp continuous_real_toNNReal
  let P := fun t => inverse E oneOrder (G t)
  have hP (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) : MemLp P 2 (volume.restrict (Ioc a b)) :=
    (hi a b ha hb).1.continuousLinearMap_comp _
  refine ⟨P,hc,ht.mono (fun _ h h₀ => (h h₀).2.lift),hP,?_⟩
  intro a b ha hb ψ hd hk Q hQ
  obtain ⟨hg,hh,he⟩ := hi a b ha hb
  let u : tests E := ⟨ψ,hd,hk⟩
  have hq : Q = inverse E oneOrder (face u) := by
    apply Lp.ext
    exact hQ.rep.trans (face_lift u).rep.symm
  have hψ : Test (bond E 1) ψ Q := ⟨hQ,hk.exists_bound_of_continuous hd.continuous⟩
  have hl : Continuous (fun t : ℝ => lin volume ψ (U t.toNNReal)) := (lin_cts hψ).comp hc
  have hpi := (hP a b ha hb).integrable (by norm_num)
  have ht' := integrate hl hb (Integrable.const_inner (𝕜 := ℝ) Q hpi)
    (fun η hη => by
      simp only [hq,P,inner_inverse]
      exact he.boundary hg hh hη u)
  rw [integral_inner hpi,real_inner_comm] at ht'
  rw [← hψ.subtract (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  exact ht'

theorem Boundary.identify (h : Boundary m f U) (hm : 0 < m)
    (hT : BoundedFlow (bond E 1) m J T) (t : ℝ≥0) : U t = T.evolve t f := by
  rcases t.coe_nonneg.eq_or_lt with he|ht
  · have h₀ := NNReal.coe_eq_zero.mp he.symm
    rw [h₀,T.zero,h.initial]
  obtain ⟨P,hP⟩ := h.input
  have h₁ := hP.identify oneOrder (coefficient_pos oneOrder) hm hT ht
  simpa only [Real.toNNReal_coe,Real.toNNReal_zero,h.initial] using h₁

theorem from_fourier (h : FourierWeak oneOrder m f U) : Boundary m f U := by
  obtain ⟨G,hG,hi⟩ := h.energy
  refine ⟨h.initial,h.time,G,fun _ => 0,?_,?_⟩
  · exact hG.mono fun t ht ht' => ⟨lift_mem (G t),ht ht'⟩
  intro a b ha hb
  obtain ⟨hg,he⟩ := hi a b ha hb
  have ht : CompactIdentity volume (bond E 1) a b U (fun t => inverse E oneOrder (G t)) := by
    intro φ hd hk hz
    obtain ⟨W,hW,_,_,h⟩ := he φ hd hk hz
    refine ⟨fun t => inverse E oneOrder (W t),fun t => (hW t).lift,?_⟩
    simpa only [inner_inverse] using h
  refine ⟨hg,MemLp.zero,?_⟩
  intro η hη p u
  have h₁ := separated ht u.property.1 u.property.2 (face_lift u) hη
  rw [h₁,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only [inner_inverse,inner_zero_right,add_zero]
  rw [show ⟪p.val 0 • face u,G t⟫ = p.val 0 * ⟪face u,G t⟫ from
    real_inner_smul_left (face u) (G t) (p.val 0),mul_assoc]

#print axioms Boundary.identify
#print axioms from_fourier

end NonLocalLib.Application.E5Harmonic
