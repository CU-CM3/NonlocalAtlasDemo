module

public import NonLocalLib.Application.E7FifthFrontProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Passing the compact profile through weak convergence

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
On each bounded spacetime rectangle the approximation error is
uniform and vanishes with the perturbation parameter. No pointwise
convergence of the regularized flow is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

variable {v g p q h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

def boxLoss (L ρ R B K : ℝ) := L*ρ^2*(2*|B|+1)+(1+(ρ*R)^2)*exp K

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cap_error (hL : 0 < L) (hρ : 0 < ρ) (hη : 0 < η) (hη' : η ≤ 1)
    (hB : b ≤ B) (x : E) :
    cap L ρ (b+η) x ≤ cap L ρ B x + η*(L*ρ^2*(2*|B|+1)) := by
  let z := max (ρ*(B-‖x‖)) 0
  have hz : 0 ≤ z := le_max_right _ _
  have hz' : z ≤ ρ*|B| := max_le (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (norm_nonneg _)).trans (le_abs_self _)) hρ.le) (by positivity)
  have ha : max (ρ*(b+η-‖x‖)) 0 ≤ z+ρ*η := by
    apply max_le _ (by positivity)
    have h : ρ*(B-‖x‖) ≤ z := le_max_left _ _
    linarith only [h,mul_le_mul_of_nonneg_left hB hρ.le]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) ha 2) hL.le).trans
  change L*(z+ρ*η)^2 ≤ L*z^2 + _
  linarith only [mul_le_mul_of_nonneg_right hz' (by positivity : 0 ≤ L*ρ*η),
    mul_le_mul_of_nonneg_right hη' (by positivity : 0 ≤ L*ρ^2*η)]

theorem box_loss {f : E → ℝ} (hf : Integrable f) (hl : 0 < l) (ht : l < t)
    (hm : MeasurableSet S) (hS : S ⊆ closedBall (0:E) R)
    (hw : Smooth s c k δ μ L W)
    (hb : ∀ τ ∈ Icc l t, ∀ x ∈ S, W τ x ≤ f x+B) :
    box W l t S ≤ (t-l)*((∫ x in S, f x)+volume.real S*B) := by
  let := FiniteDimensional.proper ℝ E
  have hvol : volume S < ⊤ := (measure_mono hS).trans_lt measure_closedBall_lt_top
  have h₂ : IntegrableOn (fun _ : E => B) S := integrableOn_const hvol.ne
  have h₃ : IntegrableOn (fun x => f x+B) S := hf.integrableOn.add h₂
  have h (τ : ℝ) (hτ : τ ∈ Icc l t) :
      (∫ x in S, W τ x) ≤ ∫ x in S, f x+B :=
    setIntegral_mono_on (hw.space τ (hl.le.trans hτ.1)).integrableOn h₃ hm (hb τ hτ)
  have he := setIntegral_mono_on (box_integrable hw hl.le hS t)
    (integrableOn_const (measure_Icc_lt_top (μ:=volume)).ne) measurableSet_Icc h
  unfold box
  apply he.trans_eq
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr ht.le),smul_eq_mul,
    integral_add hf.integrableOn h₂,setIntegral_const,smul_eq_mul]

theorem front_box (hL : 0 < L) (hρ : 0 < ρ)
    (hC : Advances E s c k L ρ (initialMass E L b) C)
    (hU : FromRegularized s c k L U) (h₀ : ∀ z, U 0 z ≤ cap L ρ b z)
    (hm : MeasurableSet S) (hS : S ⊆ closedBall (0:E) R)
    (hl : 0 < l) (ht : l < t) :
    box U l t S ≤ (t-l)*(∫ x in S, cap L ρ (b+C*t) x) := by
  let B := b+C*t
  let D := damper E L ρ C
  let K := boxLoss L ρ R B (D*t)
  let F := fun η : ℝ => (t-l)*((∫ x in S, cap L ρ B x)+volume.real S*(η*K))+η
  have hF : Continuous F := by unfold F; fun_prop
  suffices h : box U l t S ≤ F 0 by simpa [F,B] using h
  refine ge_of_tendsto (hF.continuousAt.continuousWithinAt (s:=Ioi 0)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with η hη hη'
  have hp : 0 < η := hη
  have hp' : η ≤ 1 := (show η < 1 from hη').le
  obtain ⟨δ,μ,W,hd,hμ,hW,hi,hb⟩ := hU.weak _ _ hl ht _ hm _ hS η hp
  apply le_trans (b:=box W l t S + η)
  · linarith only [(le_abs_self _).trans hb]
  refine add_le_add_left (box_loss (cap_integrable hρ L B) hl ht hm hS hW ?_) _
  intro τ hτ x hx
  apply (cap_comparison hL hρ hp hp' hC hW hd hμ h₀ hi (hl.le.trans hτ.1) x).trans
  have hB : b+C*τ ≤ B := add_le_add_right (mul_le_mul_of_nonneg_left hτ.2 hC.pos.le) _
  have ha := cap_error hL hρ hp hp' hB x
  rw [add_right_comm b η]
  have hr : ‖x‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hS hx
  have hk : 0 ≤ D := by
    have hc := hC.pos
    unfold D damper diffusionCost
    positivity
  have hpad : pad ρ η x * exp (D*τ) ≤ η*(1+(ρ*R)^2)*exp (D*t) := by
    refine mul_le_mul ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hk))
      (exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hr hρ.le) 2) 1) hp.le
  change _ + pad ρ η x * exp (D*τ) ≤ cap L ρ B x + η*K
  unfold K boxLoss
  linarith only [ha,hpad]

theorem front_slice (hL : 0 < L) (hρ : 0 < ρ)
    (hC : Advances E s c k L ρ (initialMass E L b) C)
    (hU : FromRegularized s c k L U) (h₀ : ∀ z, U 0 z ≤ cap L ρ b z) (ht : 0 < t)
    (x : E) : precise (U t) x ≤ cap L ρ (b+C*t) x := by
  have hb : U t ≤ᵐ[volume] cap L ρ (b+C*t) := by
    apply slice ht (cap_integrable hρ _ _) hU
    exact fun _ hm _ hS _ hl ht => front_box hL hρ hC hU h₀ hm hS hl ht
  exact precise_le hb (cap_continuous _ _ _) (cap_nonneg hL _ _) x

#print axioms front_slice

end NonLocalLib.Application.E7Fifth
