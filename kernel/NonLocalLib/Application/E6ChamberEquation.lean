module

public import NonLocalLib.Application.E6ChamberGlobal
public import NonLocalLib.Application.E6ChamberFlux
public import NonLocalLib.Application.E6ContinueTestSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A full-space resolvent tested on a cylinder with zero side data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω} {p : tests (univ : Set E)}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem supported (hb : Bornology.IsBounded Ω) (a : tests Ω) :
    ContDiff ℝ ∞ (foot a.val) ∧ HasCompactSupport (foot a.val) ∧
    ∀ x ∉ Ω, foot a.val x = 0 := by
  have ha : Core Ω a.val := a.property
  have hs : Function.support (foot a.val) ⊆ Ω :=
    fun x hx => ha.lateral (base x) (subset_tsupport a.val hx)
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm
  exact ⟨ha.smooth.comp (e.contDiff.comp (contDiff_id.prodMk contDiff_const)),
    HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
      (hs.trans subset_closure),fun x h => Classical.byContradiction fun h' => h (hs h')⟩

theorem whole_flux (hb : Bornology.IsBounded Ω) (hm : 0 < m)
    (hs : E6Jump.Step volume (bond E σ) m (h * Clock.scale hσ) X Y G)
    (hQ : Paired Q (direct E hσ G)) :
    Flux Ω hσ (h * mu σ) Q ((X : E → ℝ) - (Y : E → ℝ)) := by
  refine ⟨(hs.finite.sub (L1.integrable_coeFn _)).restrict,fun a => ?_⟩
  obtain ⟨hd,hk,hz⟩ := supported hb a
  obtain ⟨V,hv,he⟩ := hQ.energy a
  have hf := Entropy.stationary (σ := σ) (c := coefficient E σ) hm hs
    (foot a.val) hd hk _ hv.lift
  have hp := pressure_mem hσ hm hs.power
  rw [E5Tests.dual,real_inner_smul_left,
    ← inverse_direct hσ hp,inner_inverse] at hf
  rw [real_inner_smul_left,he,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hz x hx,mul_zero])]
  rw [show (X : E → ℝ) - (Y : E → ℝ) = -((Y : E → ℝ) - (X : E → ℝ)) from (neg_sub _ _).symm]
  simp only [Pi.neg_apply,neg_mul,integral_neg]
  rw [hf,Clock.scale]
  ring

omit [Nontrivial E] in
theorem diff_flux (hu : Balance h U f) (hv : Flux Ω hσ h Q g) :
    Flux Ω hσ h (U.val-Q) (f-g) := by
  refine ⟨hu.finite.sub hv.finite,fun a => ?_⟩
  simp only [Pi.sub_apply,sub_mul,integral_sub (against hu.finite a) (against hv.finite a),
    hu.eqn a,hv.eqn a,smul_sub,inner_sub_left,neg_sub_neg,neg_sub]
  rfl

end NonLocalLib.Application.E6Cylinder.Trajectories
