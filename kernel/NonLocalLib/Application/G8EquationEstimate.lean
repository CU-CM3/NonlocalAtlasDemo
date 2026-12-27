module

public import NonLocalLib.Application.G8EquationBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The full label estimate via a zero inner radius in the comparison lemma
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

variable {β : ℝ}

theorem estimate_one (ho : IsOpen Ω) (Z : LabelData μ Ω γ p₀ a b s)
    (h : SmoothData Ω γ ρ p₀ σ)
    (hu : ClassicalOn O (weight γ ρ) u G σ) (hc : ContinuousOn u Ω)
    (hM : 0 < M) (hm : ∀ x ∈ Ω, |u x| ≤ M)
    (hβ : 0 < β) (hlt : β < a+2-dim) (i : ι) :
    ∃ C > (0:ℝ), ∀ x ∈ Ω, |u x - u (p₀ i)| ≤ C * ‖x - p₀ i‖ ^ β := by
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho _ (Z.interior i)
  obtain ⟨c,hc₀,hc₁,hb⟩ := Barrier.positive_radius Z.length Z.exponent hβ hlt
    (h.density _ (Z.interior i)) (h.density_pos _ (Z.interior i))
    (lt_min (show (0:ℝ) < r/2 by positivity) Z.radius)
  obtain ⟨hr',hs⟩ := le_min_iff.mp hc₁
  let C := (M+M) / c^β
  have hC : 0 < C := by unfold C; positivity
  have hi' : Barrier.annulus (p₀ i) 0 c ⊆ Ω := by
    intro x hx
    apply hi
    rw [mem_ball,dist_eq_norm]
    linarith [hx.2]
  have hout (x) (hx : x ∈ Ω) (he : c ≤ ‖x-p₀ i‖) :
      |u x - u (p₀ i)| ≤ C * ‖x - p₀ i‖ ^ β := by
    apply (abs_sub _ _).trans
    apply (add_le_add (hm x hx) (hm _ (Z.interior i))).trans
    refine le_trans (b:=C * c^β) (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc₀.le he hβ.le) hC.le)
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc₀ β).ne').symm
  refine ⟨C,hC,fun x hx => ?_⟩
  rcases le_total c ‖x-p₀ i‖ with hx'|hx'
  · exact hout x hx hx'
  refine Barrier.comparison (W:=weight γ ρ) (F:=Barrier.current (weight γ ρ) u)
    (V:=Barrier.flux ρ (p₀ i) b a β) (w:=fun y => ‖y - p₀ i‖ ^ β)
    (hc.mono hi') ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ => Or.inr hβ.le)).continuousOn hC ?_ ?_ ?_ ⟨norm_nonneg _,hx'⟩
  · intro y hy
    obtain rfl := sub_eq_zero.mp (norm_eq_zero.mp hy)
    rw [sub_self,abs_zero]
    positivity
  · intro y hy
    exact hout y (hi' ⟨norm_nonneg _,hy.le⟩) hy.ge
  intro y hy hy'
  have h₁ : 0 < dist y (p₀ i) := by rw [dist_eq_norm]; exact hy
  have h₂ : dist y (p₀ i) < s := by rw [dist_eq_norm]; exact hy'.trans_le hs
  have hy₀ := isolated Z i (hi' ⟨hy.le,hy'.le⟩) h₁ h₂
  have hw := h.regularity hy₀
  obtain ⟨hF,hF'⟩ := hu.current (region ho _) hy₀ (hw.1.differentiableAt (by simp)) hw.2
  obtain ⟨hw',hn⟩ := hb y hy hy'.le
  refine ⟨Barrier.represents_current hw.2 (hu _ hy₀).1.differentiableAt,hF,hF',?_,hn⟩
  have he := (local_weight (radial_formula ho Z h i hy₀ h₂) Z.length ρ).self_of_nhds
  unfold Barrier.Represents
  rw [he]
  exact Barrier.represents_current hw' (Barrier.power_diff β (dist_pos.mp h₁)).differentiableAt

theorem estimate (ho : IsOpen Ω) (Z : LabelData μ Ω γ p₀ a b s)
    (h : SmoothData Ω γ ρ p₀ σ)
    (hu : ClassicalOn O (weight γ ρ) u G σ) (hc : ContinuousOn u Ω)
    (hM : 0 < M) (hm : ∀ x ∈ Ω, |u x| ≤ M)
    (hβ : 0 < β) (hlt : β < a+2-dim) :
    ∃ C > (0:ℝ), ∀ i, ∀ x ∈ Ω, |u x - u (p₀ i)| ≤ C * ‖x - p₀ i‖ ^ β := by
  choose C hC H using estimate_one ho Z h hu hc hM hm hβ hlt
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨1 + ∑ i, C i,by positivity,fun i x hx => ?_⟩
  have hi : C i ≤ ∑ j, C j := Finset.single_le_sum
    (f:=C) (fun j _ => (hC j).le) (Finset.mem_univ i)
  exact (H i x hx).trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.rpow_nonneg (norm_nonneg _) _))

end NonLocalLib.Application.G8.WeightedEq
