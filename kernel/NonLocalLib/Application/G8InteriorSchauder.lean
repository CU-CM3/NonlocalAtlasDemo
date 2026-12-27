module

public import NonLocalLib.Application.G8InteriorDrift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior Schauder regularity with a Hölder continuous drift
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Interior
open MeasureTheory Filter Topology Set Metric
open Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {P : E → Y}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable [Nontrivial E]

omit [Nontrivial E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] [BorelSpace E]
  [MeasurableSpace E] [NormedSpace ℝ Y] [InnerProductSpace ℝ E] in
theorem Regular.bound (h : Regular g (ball z R) σ) (hr : 0 < R) (hs : 0 < σ) :
    ∃ B > (0:ℝ), ∀ x ∈ ball z R, ‖g x‖ ≤ B := by
  obtain ⟨M,hM,hm⟩ := h
  refine ⟨M*R^σ + ‖g z‖,by positivity,fun x hx => ?_⟩
  have ht := hm z (mem_ball_self hr) x hx
  have hl := mem_ball.mp hx
  rw [dist_eq_norm] at hl
  have hh := ht.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hl.le hs.le) hM.le)
  linarith [norm_sub_norm_le (g x) (g z)]

/-- The field is the a.e. weak gradient, identified with its continuous
representative. No differentiability of the solution is assumed. -/
theorem schauder {b : E → E}
    (h : Weak μ Ω u G F) (ho : IsOpen Ω) (hz : z ∈ Ω)
    (ha : 0 < σ) (ha' : σ < 1)
    (hb : Regular b Ω σ) (hk : 0 < K) (hk' : ∀ y ∈ Ω, ‖b y‖ ≤ K)
    (he : ∀ᵐ y ∂μ.restrict Ω, F y = G y (b y)) :
    ∃ r > (0:ℝ), ball z r ⊆ Ω ∧
      Regular (fderiv ℝ (precise μ G)) (ball z r) σ ∧
      ∀ x ∈ ball z r, HasFDerivAt (precise μ u) (precise μ G x) x ∧
        DifferentiableAt ℝ (precise μ G) x ∧
        ∀ B : OrthonormalBasis (Fin dim) ℝ E,
          ∑ i, fderiv ℝ (precise μ G) x (B i) (B i) = precise μ G x (b x) := by
  have hs : ∀ᵐ y ∂μ.restrict Ω, ‖F y‖ ≤ K * ‖G y‖ := by
    filter_upwards [he,ae_restrict_mem ho.measurableSet] with y hy hy'
    rw [hy,mul_comm]
    exact ((G y).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk' _ hy') (norm_nonneg _))
  obtain ⟨R,hr,hr',hi,M,hM,hm⟩ := local_bounded h ho hz hk hs
  obtain ⟨hG,hU⟩ := gradient_continuous h hr hr' hi ha ha' hM hm
  obtain ⟨L,hL,hv⟩ := hG.bound (half_pos hr) ha
  have hi' := (ball_subset_ball (x:=z) (show R/2 ≤ 3*R by linarith)).trans hi
  let ψ := fun y => precise μ G y (b y)
  have hψ : Regular ψ (ball z (R/2)) σ :=
    source_regular (hb.mono hi') hG hk hL (fun y hy => hk' y (hi' hy)) hv
  let r := R/8
  have ht : 0 < r := by unfold r; positivity
  have hi₀ := ball_subset_ball (x:=z) (show 3*r ≤ R/2 by unfold r; linarith)
  have hi₁ := hi₀.trans hi'
  have hs' : F =ᵐ[μ.restrict (ball z (3*r))] ψ := by
    filter_upwards [restrict_ae he hi₁,ae_restrict_of_ae (precise_ae h.grad)] with y hy hy'
    rw [hy,hy']
  obtain ⟨hh,hd⟩ := poisson_regular h ht hi₁ ha ha' (hψ.mono hi₀) hs'
    ((hG.continuous ha).mono hi₀)
  have hi₂ := (ball_subset_ball (x:=z) (show r/2 ≤ 3*r by linarith)).trans hi₀
  exact ⟨r/2,half_pos ht,hi₂.trans hi',hh,fun x hx => ⟨hU x (hi₂ hx),hd x hx⟩⟩

#print axioms schauder

end NonLocalLib.Application.G8.Interior
