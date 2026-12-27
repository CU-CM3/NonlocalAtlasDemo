module

public import NonLocalLib.Application.G8InteriorStrong
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From an equation with drift to bounds on the source and the gradient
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

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E]
  [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] in
theorem restrict_ae {p : E → Prop} (hh : ∀ᵐ x ∂μ.restrict Ω, p x) (hi : U ⊆ Ω) :
    ∀ᵐ x ∂μ.restrict U, p x := hh.filter_mono (ae_mono (Measure.restrict_mono hi le_rfl))

theorem local_bounded (h : Weak μ Ω u G F) (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hk : 0 < K) (hs : ∀ᵐ y ∂μ.restrict Ω, ‖F y‖ ≤ K * ‖G y‖) :
    ∃ R > (0:ℝ), R ≤ 1 ∧ ball z (3*R) ⊆ Ω ∧
      ∃ B > (0:ℝ), ∀ᵐ y ∂μ.restrict (ball z (3*R)), ‖F y‖ ≤ B := by
  obtain ⟨L,hl,δ,hδ,hb⟩ := gradient_bound μ
  obtain ⟨s,hs',ht⟩ := Metric.isOpen_iff.mp ho _ hz
  let R := min 1 (min (s/6) (δ/K))
  have hr : 0 < R := by unfold R; positivity
  have hr' : R ≤ s/6 := (min_le_right _ _).trans (min_le_left _ _)
  have he : R*K ≤ δ := (le_div_iff₀ hk).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hi := (ball_subset_ball (x:=z) (show 3*R ≤ s by linarith)).trans ht
  let B := L * ((∫ y, ‖G y‖ ∂μ) / R^dim)
  refine ⟨R,hr,min_le_left _ _,hi,max 1 (K*B),one_pos.trans_le (le_max_left _ _),?_⟩
  filter_upwards [restrict_ae hs hi,ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (average_points h.grad)] with y hy hy' hg
  have h₀ : closedBall y (2*R) ⊆ Ω := by
    intro w hw
    apply ht
    rw [mem_closedBall] at hw
    rw [mem_ball] at hy' ⊢
    linarith [dist_triangle w y z]
  have h₁ := hb h hk.le hs hg hr he h₀
  refine (hy.trans (mul_le_mul_of_nonneg_left (h₁.trans ?_) hk.le)).trans (le_max_right 1 (K*B))
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (setIntegral_le_integral h.grad.norm (Eventually.of_forall fun _ => norm_nonneg _))
    (by positivity)) hl.le

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem source_regular {b : E → E} {V : E → E →L[ℝ] ℝ}
    (hb : Regular b Ω σ) (hv : Regular V Ω σ)
    (h₁ : 0 < K) (h₂ : 0 < B)
    (hk : ∀ x ∈ Ω, ‖b x‖ ≤ K) (hm : ∀ x ∈ Ω, ‖V x‖ ≤ B) :
    Regular (fun x => V x (b x)) Ω σ := by
  obtain ⟨L,hL,hb'⟩ := hb
  obtain ⟨M,hM,hv'⟩ := hv
  refine ⟨B*L+M*K,by positivity,fun x hx y hy => ?_⟩
  have he : V y (b y) - V x (b x) = V y (b y - b x) + (V y - V x) (b x) := by
    change _ = V y (b y - b x) + (V y (b x)-V x (b x))
    rw [map_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((V y).le_opNorm _) ((V y-V x).le_opNorm _)).trans ?_)
  refine (add_le_add (mul_le_mul (hm _ hy) (hb' _ hx _ hy) (norm_nonneg _) h₂.le)
    (mul_le_mul (hv' _ hx _ hy) (hk _ hx) (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

end NonLocalLib.Application.G8.Interior
