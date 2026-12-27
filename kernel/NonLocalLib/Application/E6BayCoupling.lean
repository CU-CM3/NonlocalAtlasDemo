module

public import NonLocalLib.Application.E6BayLag
public import NonLocalLib.Application.E6BayTestLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A time-averaged test against an implicit solution on the same cylinder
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

omit [Nontrivial E] in
theorem coupled (hh : 0 < h) (hr : 0 < r) (hδ : 0 < δ)
    (hs : Pair (r * mu σ) W v g)
    (he : Pair (mu σ) (∫ s in Ioc (t-h) t, L s) u y)
    (ψ : tests Ω) (n : ℕ) :
    let A := embed volume Ω hσ ψ
    let z := foot (useRamp ψ n δ).val
    lin ν₀ z u - lin ν₀ z y ≤
      (((lin ν₀ z v - lin ν₀ z g)/r) + mu σ * (‖L t - W - A‖ * (‖A‖/δ)))*h +
        (δ / mu σ)⁻¹*error L h t := by
  intro A z
  let Q₀ := embed volume Ω hσ (useRamp ψ n δ)
  have hx := lag (t := t) L W A Q₀ hh hδ (useRamp_energy ψ n hδ hσ)
  have h₁ : (lin ν₀ z v - lin ν₀ z g)/r = mu σ * (-⟪W,Q₀⟫) := by
    rw [hs (useRamp ψ n δ),div_eq_iff hr.ne']
    unfold Q₀
    ring
  rw [h₁,he (useRamp ψ n δ),inv_div,div_eq_mul_inv (mu σ) δ]
  change -(mu σ * ⟪∫ s in Ioc (t-h) t, L s,Q₀⟫) ≤ _
  linarith only [mul_le_mul_of_nonneg_left hx (mu_pos hσ).le]

theorem coupled_limit (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hh : 0 < h) (hr : 0 < r) (hδ : 0 < δ)
    (hs : Pair (r * mu σ) W v g)
    (he : Pair (mu σ) (∫ s in Ioc (t-h) t, L s) u y) :
    let z := fun x => Entropy.sign δ (tr volume hb hσ (L t - W) x)
    lin ν₀ z u - lin ν₀ z y ≤
      ((lin ν₀ z v - lin ν₀ z g)/r)*h + (δ / mu σ)⁻¹*error L h t := by
  intro z
  obtain ⟨ψ,hψ,hz⟩ := sign_tests ho hb (L t - W) δ
  have ha := ((((tendsto_const_nhds (x := L t - W)).sub hψ).norm.mul
    (hψ.norm.div_const δ)).const_mul (mu σ))
  have hl := (((((hz v).sub (hz g)).div_const r).add ha).mul_const h).add_const
    ((δ / mu σ)⁻¹*error L h t)
  rw [sub_self,norm_zero,zero_mul,mul_zero,add_zero] at hl
  exact le_of_tendsto_of_tendsto ((hz u).sub (hz y)) hl
    (Eventually.of_forall fun n => coupled hh hr hδ hs he (ψ n) n)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
