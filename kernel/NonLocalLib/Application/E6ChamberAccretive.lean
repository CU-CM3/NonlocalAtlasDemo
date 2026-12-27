module

public import NonLocalLib.Application.E6ChamberPrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison between a differentiated strong solution and an implicit step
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

variable {Z₀ : chamber volume Ω hσ} {x d : Lp ℝ 1 (volume.restrict Ω)}

omit [Nontrivial E] in
theorem instantaneous (hm : 0 < m)
    (hc : Balance (mu σ) Z₀ d)
    (ht : ∀ᵐ y ∂ν₀, tr volume hb hσ Z₀ y = pressure m (x y)) (ε : ℝ) :
    Weak hb m (ε * mu σ) ⇑(x - ε • d) Z₀ ∧
      ⇑x =ᵐ[ν₀] response (tr volume hb hσ) m Z₀ := by
  have he : ⇑x =ᵐ[ν₀] response (tr volume hb hσ) m Z₀ := by
    filter_upwards [ht] with y hy
    rw [response,hy]
    simpa only [inv_inv] using (invert (inv_pos.mpr hm) (x y)).symm
  have hf := L1.integrable_coeFn (x - ε • d)
  have hi := (L1.integrable_coeFn x).congr he
  refine ⟨⟨hf,hi,hi.sub hf,fun φ => ?_⟩,he⟩
  rw [mul_smul,inner_smul_left_eq_smul,smul_eq_mul,← mul_neg,← hc.eqn φ,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he,Lp.coeFn_sub x (ε • d),Lp.coeFn_smul ε d] with y hy hs ht
  simp only [Pi.sub_apply,hs,ht,Pi.smul_apply,smul_eq_mul,← hy]
  ring

theorem backward_step (ho : IsOpen Ω) (hm : 0 < m)
    (hc : Balance (mu σ) Z₀ d) (ht : ∀ᵐ y ∂ν₀, tr volume hb hσ Z₀ y = pressure m (x y))
    (hJ : Resolves volume hb hσ m J Z) (hr : 0 < r)
    (f : bounded (volume.restrict Ω)) (hε : 0 < ε) :
    dist x (J r f).val ≤ dist (x - ε • d) (mixed (ε/r) (J r f).val f.val) := by
  obtain ⟨hu,hu'⟩ := instantaneous hm hc ht ε
  obtain ⟨hv,hv'⟩ := hJ r hr f
  have h₂ := hv.mix (ε/r) (J r f).val f.val hv' EventuallyEq.rfl
  rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'] at h₂
  have hp := mul_pos hε (mu_pos hσ)
  rw [ContractiveExtension.split,ContractiveExtension.split]
  simp only [ContractiveExtension.integral,gap_congr hu' hv',gap_congr hv' hu']
  exact add_le_add (hu.contract h₂ ho hm hp) (h₂.contract hu ho hm hp)

end NonLocalLib.Application.E6Cylinder.Trajectories
