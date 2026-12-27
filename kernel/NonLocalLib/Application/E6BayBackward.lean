module

public import NonLocalLib.Application.E6BayCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy inequality against a bounded elliptic state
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

variable {L : Lp (chamber volume Ω hσ) 2 (volume : Measure ℝ)}

theorem entropy_step (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hm : 0 < m) (hh : 0 < h) (hr : 0 < r) (hδ : 0 < δ)
    (hu : ∀ᵐ x ∂ν₀, tr volume hb hσ (L t) x = pressure m (u x))
    (hv : ∀ᵐ x ∂ν₀, tr volume hb hσ W x = pressure m (v x))
    (hs : Pair (r * mu σ) W v g)
    (he : Pair (mu σ) (∫ s in Ioc (t-h) t, L s) u y) :
    phi m δ v u - phi m δ v y ≤
      (dist u g - phi m δ v u)/r*h + (δ / mu σ)⁻¹*error L h t := by
  let z := fun x => Entropy.sign δ (tr volume hb hσ (L t - W) x)
  have hx (b : State₀) : lin ν₀ z b = E5Tests.dual ν₀ b (Entropy.test m δ v u) := by
    apply integral_congr_ae
    filter_upwards [hu,hv,Lp.coeFn_sub (tr volume hb hσ (L t)) (tr volume hb hσ W)]
      with x hx hy ht
    simp only [z,map_sub,ht,Pi.sub_apply,hx,hy,Entropy.test,Entropy.slope]
  have ht := coupled_limit ho hb hh hr hδ hs he
  change lin ν₀ z u - lin ν₀ z y ≤ ((lin ν₀ z v - lin ν₀ z g)/r)*h + _ at ht
  rw [hx,hx,hx,hx] at ht
  refine (support_integral hm hδ v u y).trans (ht.trans
    (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hr.le) hh.le) le_rfl))
  have h₁ := support_integral hm hδ v u v
  have hz : phi m δ v v = 0 := by simp only [phi,value_zero,integral_zero]
  have h₂ := (le_abs_self _).trans ((Entropy.bound hm δ v u).estimate u g)
  rw [mul_one] at h₂
  change E5Tests.dual ν₀ u (Entropy.test m δ v u) -
    E5Tests.dual ν₀ g (Entropy.test m δ v u) ≤ dist u g at h₂
  linarith only [h₁,hz,h₂]

theorem backward (ho : IsOpen Ω) (hm : 0 < m) (hJ : Resolves volume hb hσ m J Z)
    (hh : 0 < h) (hr : 0 < r) (hδ : 0 < δ)
    (hu : ∀ᵐ x ∂ν₀, tr volume hb hσ (L t) x = pressure m (u x))
    (he : Pair (mu σ) (∫ s in Ioc (t-h) t, L s) u y)
    (w : bounded (volume.restrict Ω)) :
    phi m δ (J r w).val u - phi m δ (J r w).val y ≤
      (dist u w.val - phi m δ (J r w).val u)/r*h + (δ / mu σ)⁻¹*error L h t := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  apply entropy_step ho hb hm hh hr hδ hu _ (pair_implicit hJ hr w) he
  rw [(hJ.scheme ho hm).trace r hr w]
  exact state_ae hm _

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
