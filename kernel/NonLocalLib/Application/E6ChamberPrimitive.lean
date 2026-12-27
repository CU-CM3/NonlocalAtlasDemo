module

public import NonLocalLib.Application.E6ChamberTrajectory
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering the instantaneous equation simultaneously for every cylinder test
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U Q : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

omit [Nontrivial E] in
theorem StrongPath.integral (hu : StrongPath hb m U V) (ha : 0 < a) (hat : a ≤ t)
    (φ : tests Ω) : lin ν₀ (foot φ.val) (U a) - lin ν₀ (foot φ.val) (U t) =
      mu σ * ⟪∫ s in a..t, V s,embed volume Ω hσ φ⟫ := by
  obtain ⟨L,hL⟩ := linear_test φ
  have hc : Continuous (fun s => lin ν₀ (foot φ.val) (U s)) := by
    simp_rw [← hL]
    exact L.continuous.comp hu.time
  have hi : Integrable V (volume.restrict (Ioc a t)) :=
    (hu.local_energy a t ha hat).integrable (by norm_num)
  have h := Distribution.integrate hc hat
    ((hi.inner_const (𝕜 := ℝ) (embed volume Ω hσ φ)).const_mul (mu σ))
    (hu.weak a t ha hat φ)
  rw [h,integral_const_mul,intervalIntegral.integral_of_le hat,real_inner_comm (embed volume Ω hσ φ) (∫ s in Ioc a t, V s),
    ← integral_inner hi]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun s => real_inner_comm _ _)

omit [Nontrivial E] in
theorem StrongPath.at_time (hu : StrongPath hb m U V) (ha : 0 < a) (hat : a < t)
    (hd : HasDerivAt U (Q t) t)
    (hv : HasDerivAt (fun y => ∫ s in a..y, V s) (V t) t) :
    Balance (mu σ) (V t) (Q t) := by
  refine ⟨L1.integrable_coeFn _,fun φ => ?_⟩
  obtain ⟨L,hL⟩ := linear_test φ
  have h₁ := (L.hasFDerivAt.comp_hasDerivAt t hd).const_sub (L (U a))
  have h₂ := (hv.inner ℝ (hasDerivAt_const t (embed volume Ω hσ φ))).const_mul (mu σ)
  rw [inner_zero_right,zero_add] at h₂
  have he : -L (Q t) = mu σ * ⟪V t,embed volume Ω hσ φ⟫ := by
    refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hat] with s hs
    simp only [Function.comp_apply,hL]
    exact hu.integral ha (le_of_lt hs) φ
  have hh : -⟪mu σ • V t,embed volume Ω hσ φ⟫ = -(mu σ * ⟪V t,embed volume Ω hσ φ⟫) :=
    congrArg Neg.neg (real_inner_smul_left (V t) (embed volume Ω hσ φ) (mu σ))
  rw [← he,neg_neg,hL] at hh
  exact hh.symm

omit [Nontrivial E] in
theorem StrongPath.slices (hu : StrongPath hb m U V) (ha : 0 < a) (hab : a ≤ b)
    (hd : ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt U (Q t) t) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), Balance (mu σ) (V t) (Q t) ∧
      ∀ᵐ x ∂ν₀, tr volume hb hσ (V t) x = pressure m (U t x) := by
  have hv' : Integrable V (volume.restrict (Ioc a b)) :=
    (hu.local_energy a b ha hab).integrable (by norm_num)
  have hi : IntervalIntegrable V volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hv'
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hd,
      ae_restrict_mem measurableSet_Ioc,
      hi.ae_hasDerivAt_integral.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)) hu.trace] with t ht hs hv hx
  have h : t ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hs
  exact ⟨hu.at_time ha hs.1 ht (hv h a left_mem_uIcc),hx⟩

end NonLocalLib.Application.E6Cylinder.Trajectories
