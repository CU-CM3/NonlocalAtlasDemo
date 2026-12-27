module

public import NonLocalLib.Application.E6ChamberOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Domination of both signs of the elliptic solution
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

theorem signed_step (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h)
    (hu : Weak hb m (h * mu σ) g U)
    (hs : E6Jump.Step volume (bond E σ) m (h * Clock.scale hσ) X Y G)
    (hp : ∀ᵐ x, 0 ≤ Y x) (hy : ∀ᵐ x ∂ν₀, |g x| ≤ Y x) :
    ∀ᵐ x ∂ν₀, |response (tr volume hb hσ) m U x| ≤ X x := by
  have hx := nonneg_step hm (mul_pos hh (Clock.scale_pos hσ)) hp hs
  have h₁ := half_order ho hb hm hh hu.balance hu.finite hu.data
    (Eventually.of_forall fun _ => (invert hm _).symm) hs hx
    (hy.mono fun _ h => (le_abs_self _).trans h)
  have h₂ : -response (tr volume hb hσ) m U ≤ᵐ[ν₀] ⇑X := by
    have h' := hu.balance.neg
    rw [neg_sub,← neg_sub_neg] at h'
    refine half_order ho hb hm hh h' hu.finite.neg hu.data.neg ?_ hs hx
      (hy.mono fun _ h => (neg_le_abs _).trans h)
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (tr volume hb hσ U)] with x h
    rw [h,Pi.neg_apply,Pi.neg_apply,show ∀ x, pressure m (-x) = -pressure m x by
      intro y; simp only [pressure,neg_neg,neg_sub],response,invert hm]
  filter_upwards [h₁,h₂] with x hx hy
  exact abs_le.mpr ⟨neg_le.mp hy,hx⟩

variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
    {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}

theorem signed_grid (ho : IsOpen Ω) (hm : 0 < m) (hh : 0 < h)
    (hJ : Resolves volume hb hσ m J Z) (hK : Stationary volume (bond E σ) m K)
    (a : bounded (volume.restrict Ω)) (b : bounded (volume : Measure E))
    (hp : ∀ᵐ x, 0 ≤ b.val x) (hy : ∀ᵐ x ∂ν₀, |a.val x| ≤ b.val x) (n : ℕ) :
    let y := (K (h * Clock.scale hσ))^[n] b
    (∀ᵐ x, 0 ≤ y.val x) ∧ ∀ᵐ x ∂ν₀, |((J h)^[n] a).val x| ≤ y.val x := by
  induction n with
  | zero => exact ⟨hp,hy⟩
  | succ n ih =>
    dsimp only
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨hu,he⟩ := hJ h hh ((J h)^[n] a)
    have h' := mul_pos hh (Clock.scale_pos hσ)
    obtain ⟨G,hs⟩ := hK _ h' ((K (h * Clock.scale hσ))^[n] b)
    refine ⟨nonneg_step hm h' ih.1 hs,?_⟩
    filter_upwards [he,signed_step ho hm hh hu hs ih.1 ih.2] with x hx hz
    rwa [hx]

end NonLocalLib.Application.E6Cylinder.Trajectories
