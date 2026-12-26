module

public import NonLocalLib.Application.E5RawSpatial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Uniqueness of integrated traces

The ordered-pair integral of a Hilbert-valued L¹ density is half
the squared norm of its primitive. This lets us use the near-zero
integrability of the reference gradient without presupposing an
L² estimate up to zero.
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

theorem Balance.subtract (hu : Balance f U P t) (hv : Balance f V Q t) :
    SmoothIdentity volume (bond E 1) (⇑(V t.toNNReal)-⇑(U t.toNNReal))
      ((∫ r in (0:ℝ)..t, P r) - ∫ r in (0:ℝ)..t, Q r) := by
  intro ψ hd hk A hA
  let u : tests E := ⟨ψ,hd,hk⟩
  have he : A = inverse E oneOrder (face u) :=
    Lp.ext (hA.rep.trans (face_lift u).rep.symm)
  have hw : Test (bond E 1) ψ A :=
    ⟨hA,hk.exists_bound_of_continuous hd.continuous⟩
  rw [← hw.subtract (L1.integrable_coeFn _) (L1.integrable_coeFn _),
    inner_sub_left,he,← hu u,← hv u]
  change testing u (V t.toNNReal) - testing u (U t.toNNReal) = _
  ring

theorem primitive_zero {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {D : ℝ → Y}
    (hd : IntegrableOn D (Ioc 0 b))
    (hl : ∀ᵐ r ∂volume.restrict (Ioc 0 b), ⟪∫ s in Ioc 0 r, D s,D r⟫ ≤ 0) :
    (∫ r in Ioc 0 b, D r) = 0 := by
  let τ := volume.restrict (Ioc 0 b)
  let Z := ∫ r, D r ∂τ
  have hz (r : ℝ) (hr : r ∈ Ioc 0 b) :
      Z = (∫ s in Ioc 0 r, D s) + ∫ s in Ioi r, D s ∂τ := by
    have h₁ := hd.mono_set (Ioc_subset_Ioc_right hr.2)
    have h₂ := hd.mono_set (Ioc_subset_Ioc_left hr.1.le)
    unfold Z τ
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_comm,Ioc_inter_Ioi,
      sup_eq_right.mpr hr.1.le]
    exact (E5Intervals.split hr.1.le hr.2 h₁ h₂).symm
  have hm : (fun r => ⟪Z,D r⟫) ≤ᵐ[τ]
      fun r => ⟪D r,∫ s in Ioi r, D s ∂τ⟫ := by
    filter_upwards [hl,ae_restrict_mem measurableSet_Ioc] with r h hr
    rw [hz r hr,inner_add_left,real_inner_comm (D r) (∫ s in Ioi r, D s ∂τ)]
    exact add_le_of_nonpos_left h
  have h := integral_mono_ae (Integrable.const_inner (𝕜 := ℝ) Z hd)
    (E5Intervals.future hd) hm
  rw [integral_inner hd,Oleinik.backward hd] at h
  change ⟪Z,Z⟫ ≤ ‖Z‖^2 / 2 at h
  rw [real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (show ‖Z‖ = 0 by nlinarith only [h,sq_nonneg ‖Z‖])

theorem Integrated.zero (hu : Integrated m f U P) (hv : Integrated m f V Q) (hm : 0 < m)
    (ht : 0 < t) :
    ((∫ r in (0:ℝ)..t, P r) - ∫ r in (0:ℝ)..t, Q r) = 0 := by
  have hp := hu.integrable t ht
  have hq := hv.integrable t ht
  have h₀ : 0 < t+1 := by positivity
  rw [intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_of_le ht.le,
    ← integral_sub hp hq]
  apply primitive_zero (hp.sub hq)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hu.balance _ h₀,hv.balance _ h₀,hu.trace,hv.trace] with r hu' hv' hP hQ hr
  have hr' : r ∈ Ioo (0:ℝ) (t+1) := ⟨hr.1,hr.2.trans_lt (lt_add_one _)⟩
  have he := monotone hm (hQ hr.1) (hP hr.1) ((hu' hr').subtract (hv' hr'))
  rw [intervalIntegral.integral_of_le hr.1.le,intervalIntegral.integral_of_le hr.1.le,
    ← neg_sub (P r) (Q r),inner_neg_right,neg_nonneg] at he
  simp only [Pi.sub_apply]
  rw [integral_sub (hp.mono_set (Ioc_subset_Ioc_right hr.2))
    (hq.mono_set (Ioc_subset_Ioc_right hr.2))]
  exact he

theorem Integrated.unique (hu : Integrated m f U P) (hv : Integrated m f V Q)
    (hm : 0 < m) : ∀ᵐ t : ℝ, 0 < t → U t.toNNReal = V t.toNNReal := by
  change ∀ᵐ t : ℝ, t ∈ Ioi (0:ℝ) → U t.toNNReal = V t.toNNReal
  rw [← ae_restrict_iff' measurableSet_Ioi]
  apply ae_ray
  intro b hb
  have h₀ : 0 < b+1 := by positivity
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hu.balance _ h₀,hv.balance _ h₀,hu.trace,hv.trace] with r hu' hv' hP hQ hr
  have hr' : r ∈ Ioo (0:ℝ) (b+1) := ⟨hr.1,hr.2.trans_lt (lt_add_one _)⟩
  have he := (hu' hr').subtract (hv' hr')
  rw [hu.zero hv hm hr.1] at he
  exact (strict hm (hQ hr.1) (hP hr.1) he).symm

#print axioms Integrated.unique

end NonLocalLib.Application.E5Raw
