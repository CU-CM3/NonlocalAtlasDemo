module

public import NonLocalLib.Application.E6BayCompanion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated cylinder equations and the integrated weak formulation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral Module E6Continue.Entropy
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
open E6Mild (Resolver width)
open E6EulerGrid E6EulerContinuity
open E6Continue.Clock (mu mu_pos)
open E6TimePairing (lin)
local notation "State₀" => Lp ℝ 1 (volume.restrict Ω)
variable {R : Flow (bounded (volume.restrict Ω))}
    {U : ℝ → Lp ℝ 1 (volume.restrict Ω)}
    {J : Resolver (volume.restrict Ω)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
    {V : ℝ → chamber volume Ω hσ} {a b t ε : ℝ}

variable {P F G W : chamber volume Ω hσ} {u v y g f : Lp ℝ 1 (volume.restrict Ω)}
local notation "H₀" => chamber volume Ω hσ

variable {x : Lp ℝ 1 (volume.restrict Ω)}

variable {W₀ : Curve (chamber volume Ω hσ)} {hm : 0 < m}
  {q : ℝ≥0 → bounded (volume.restrict Ω)}

/-- Definition 4.2 restricted to separated tests. There is no time
differentiability hypothesis or bound on the state. -/
structure WeakPath (hb : Bornology.IsBounded Ω) (m : ℝ)
    (U : ℝ → Lp ℝ 1 (volume.restrict Ω)) (V : ℝ → chamber volume Ω hσ) : Prop where
  time : Continuous U
  local_energy : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp V 2 (volume.restrict (Ioc a b))
  trace : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂volume.restrict Ω,
    tr volume hb hσ (V t) x = pressure m (U t x)
  weak : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ φ : tests Ω, ∀ η,
    Distribution.TimeTest a b η →
    (∫ t in Ioc a b, lin (volume.restrict Ω) (foot φ.val) (U t) * deriv η t) =
      ∫ t in Ioc a b, (mu σ * ⟪V t,embed volume Ω hσ φ⟫) * η t

omit [Nontrivial E] in
theorem WeakPath.integral (hu : WeakPath hb m U V) (ha : 0 < a) (hat : a ≤ t)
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
theorem WeakPath.strips (hu : WeakPath hb m U V) : OnStrips hb hσ m U := by
  refine ⟨hu.time,?_⟩
  intro a b ha hab
  have hv : MemLp ((Ioc a b).indicator V) 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
      (hu.local_energy a b ha hab)
  let L := hv.toLp _
  have he : ∀ᵐ t ∂volume.restrict (Ioc a b), L t = V t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hv.coeFn_toLp]
      with t ht hx
    exact hx.trans (indicator_of_mem ht _)
  refine ⟨L,?_,?_⟩
  · filter_upwards [he,ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)) hu.trace] with t ht ht'
    rwa [ht]
  intro s t hs hst ht φ
  have h₁ := hu.integral (ha.trans_le hs) hst φ
  have hi : (∫ y in Ioc s t, L y) = ∫ y in s..t, V y := by
    rw [intervalIntegral.integral_of_le hst]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc hs ht) he)
  rw [hi,← h₁,neg_sub]

omit [Nontrivial E] in
theorem WeakPath.strong (hu : WeakPath hb m U V)
    (hv : ∀ a > 0, HasVelocity ν₀ a U) : StrongPath hb m U V :=
  ⟨hu.time,hv,hu.local_energy,hu.trace,hu.weak⟩

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
