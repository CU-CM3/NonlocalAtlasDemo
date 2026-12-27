module

public import NonLocalLib.Application.G8EquationRescale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of the oscillation on a ball next to a label
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

variable [Nontrivial E]
variable {D : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E]
    [Nontrivial E] in
theorem distances (hr : 0 < r) (hd : dist q z = r/2) (hx : x ∈ ball q (r/4)) :
    r/4 < dist x z ∧ dist x z < r := by
  constructor <;> linarith [mem_ball.mp hx,dist_triangle_left q z x,
    dist_triangle x q z,dist_comm x q,dist_comm z x,dist_triangle q x z]

theorem oscillation_near (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : ∀ i, p₀ i ∈ Ω) (hf : admissible μ Ω γ f) (hv : Stationary μ Ω γ ρ p₀ f)
    (h : SmoothData Ω γ ρ p₀ σ)
    (hu : ClassicalOn O (weight γ ρ) u (precise μ (grad μ Ω f)) σ)
    (hD : 0 < D) (hh : ∀ y, 0 < dist y z → dist y z < R →
      y ∈ O ∧ ‖drift (weight γ ρ) y‖ ≤ D / dist y z) :
    ∃ M > (0:ℝ), ∀ {q : E} {r : ℝ}, 0 < r → r ≤ R → dist q z = r/2 →
      ∀ y ∈ ball q (r/8), |u y - u q| ≤ M * amount μ (grad μ Ω f) r z / r^dim * r := by
  obtain ⟨M,hM,hm⟩ := rescale μ hD
  refine ⟨M,hM,?_⟩
  intro q r hr hR hd
  have he (x) (hx : x ∈ ball q (r/4)) :
      x ∈ O ∧ ‖drift (weight γ ρ) x‖ ≤ 4*D/r := by
    obtain ⟨h₁,h₂⟩ := distances hr hd hx
    have h₃ : 0 < r/4 := by positivity
    obtain ⟨hi,hk⟩ := hh x (h₃.trans h₁) (h₂.trans_le hR)
    refine ⟨hi,hk.trans ((div_le_div_of_nonneg_left hD.le h₃ h₁.le).trans_eq ?_)⟩
    ring
  have hw := local_balance ho hb hp hf hv h isOpen_ball (fun x hx => (he x hx).1)
    (fun x hx => (he x hx).2)
  have hi : ball q (r/8) ⊆ O := fun x hx =>
    (he x (ball_subset_ball (by linarith : r/8 ≤ r/4) hx)).1
  have hg := hm hr hd hw (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [forcing,indicator_of_mem hx,mul_comm]
    exact ((grad μ Ω f x).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (he _ hx).2 (norm_nonneg _))) (fun x hx =>
        (hu x (hi hx)).2.1.continuousAt.continuousWithinAt)
  intro y hy
  rw [← Real.norm_eq_abs]
  apply (Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hu x (hi hx)).1.differentiableAt)
    (fun x hx => by rw [(hu x (hi hx)).1.fderiv]; exact hg x hx)
    (convex_ball q (r/8)) (mem_ball_self (by positivity)) hy).trans
  apply mul_le_mul_of_nonneg_left
  · rw [← dist_eq_norm]
    linarith [mem_ball.mp hy]
  have h₀ := amount_nonneg μ (grad μ Ω f) r z
  positivity

end NonLocalLib.Application.G8.WeightedEq
