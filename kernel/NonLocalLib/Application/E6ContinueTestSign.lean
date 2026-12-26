module

public import NonLocalLib.Application.E6ContinueIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Testing the stationary and time-integrated equations

The pressure sign approximation is obtained by composing the
difference of two finite-energy traces with a Lipschitz map.
Its jump norm is paid for by the monotonicity pairing.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Entropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m δ r : ℝ}

variable {u v : Lp ℝ 1 μ} {P V : Energy κ}

theorem test_energy (hδ : 0 < δ) (hu : Power κ m u P) (hv : Power κ m v V) :
    ∃ Q, Test κ (test m δ v u) Q ∧ δ*‖Q‖^2 ≤ ⟪P-V,Q⟫ := by
  obtain ⟨Q,hQ⟩ := (hu.sub hv).compose (sign δ) (sign_cts δ) δ⁻¹ (inv_nonneg.mpr hδ.le)
    (sign_lip hδ) ⟨1,fun _ => (Real.norm_eq_abs _).trans_le (sign_bound _ _)⟩
  refine ⟨Q,hQ,?_⟩
  rw [← l2_sq,L2.inner_def,← integral_const_mul]
  have hi := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable Q)).mp (Lp.memLp Q)
  apply integral_mono_ae (hi.const_mul δ) (L2.integrable_inner _ _)
  filter_upwards [hQ.rep,(hu.sub hv).rep] with z hz hz'
  rw [hz,hz',Real.inner_apply]
  exact sign_sq hδ _ _

end Entropy

namespace Entropy

open E6TimePairing Density Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {σ c m r δ a b : ℝ}
    {u v y g f : Lp ℝ 1 μ} {P V Q H : Energy (jumps μ σ c)}

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem stationary (hm : 0 < m) (hs : E6Jump.Step μ (jumps μ σ c) m r v g V) :
    SmoothIdentity μ (jumps μ σ c) ((g : E → ℝ)-(v : E → ℝ)) (r • V) := by
  intro w hd hk W hw
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hd.continuous
  have ht : Test _ _ _ := ⟨hw,M,hM⟩
  have hi : E6Jump.Trace μ m w := by
    apply finite_power (le_add_of_nonneg_right (inv_nonneg.mpr hm.le))
      (hd.continuous.integrable_of_hasCompactSupport hk) (B := M)
    exact Eventually.of_forall fun x => by rw [← Real.norm_eq_abs]; exact hM x
  rw [← ht.subtract (L1.integrable_coeFn g) (L1.integrable_coeFn v)]
  linarith only [hs.equation w W ht hi]

theorem use_test (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    {j k : Lp ℝ 1 μ}
    (h : SmoothIdentity μ (jumps μ σ c) ((j : E → ℝ)-(k : E → ℝ)) H)
    (hQ : Test (jumps μ σ c) (test m δ v u) Q) :
    E5Tests.dual μ j (test m δ v u) - E5Tests.dual μ k (test m δ v u) = ⟪H,Q⟫ := by
  let F := fun z : ℝ × ℝ => slope m δ z.1 z.2
  have hF : Continuous F := (sign_cts δ).comp
    (((pcontinuous hm).comp continuous_snd).sub ((pcontinuous hm).comp continuous_fst))
  have hz : F (0,0) = 0 := by simp only [F,slope,sub_self,sign_zero]
  rw [hQ.subtract (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  exact extended hσ hc h ((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)) hQ.toLift
    (bound hm _ _ _).bound hF.continuousAt hz (L1.integrable_coeFn v)
    (L1.integrable_coeFn u) (Eventually.of_forall fun _ => rfl)

theorem source (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (hδ : 0 < δ) (hr : 0 < r) (hs : E6Jump.Step μ (jumps μ σ c) m r v g V)
    (hQ : Test (jumps μ σ c) (test m δ v u) Q) :
    -⟪V,Q⟫ ≤ (dist u g - phi m δ v u)/r := by
  have he := use_test hσ hc hm (stationary hm hs) hQ
  rw [real_inner_smul_left] at he
  have h₁ := support_integral hm hδ v u v
  have hz : phi m δ v v = 0 := by simp only [phi,value_zero,integral_zero]
  have h₂ := (le_abs_self _).trans ((bound hm δ v u).estimate u g)
  rw [mul_one] at h₂
  change E5Tests.dual μ u (test m δ v u) - E5Tests.dual μ g (test m δ v u) ≤ dist u g at h₂
  rw [le_div_iff₀ hr]
  linarith only [he,h₁,hz,h₂]

#print axioms test_energy
#print axioms source

end Entropy

end NonLocalLib.Application.E6Continue
