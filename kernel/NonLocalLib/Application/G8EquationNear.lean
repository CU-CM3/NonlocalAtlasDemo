module

public import NonLocalLib.Application.G8EquationRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise radial formula and uniform coefficient bounds near a label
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

omit [FiniteDimensional ℝ E] [Fintype ι] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem isolated (Z : LabelData μ Ω γ p₀ a b s) (i : ι)
    (hy : y ∈ Ω) (hd : 0 < dist y (p₀ i)) (hs : dist y (p₀ i) < s) :
    y ∈ O := by
  refine ⟨hy,?_⟩
  rintro ⟨j,rfl⟩
  by_cases he : i = j
  · rw [he,dist_self] at hd
    exact (lt_irrefl _ hd)
  exact (Z.separate i j he).not_ge hs.le

omit [FiniteDimensional ℝ E] in
theorem radial_formula (ho : IsOpen Ω) (Z : LabelData μ Ω γ p₀ a b s)
    (h : SmoothData Ω γ ρ p₀ σ) (i : ι) (hy : y ∈ O) (hs : dist y (p₀ i) < s) :
    γ =ᶠ[𝓝 y] model (p₀ i) a b := by
  have hi : (O ∩ ball (p₀ i) s) ⊆ Ω := fun _ e => e.1.1
  have hu := (region ho p₀).inter (isOpen_ball (x:=p₀ i) (ε:=s))
  have he : γ =ᵐ[μ.restrict (O ∩ ball (p₀ i) s)] model (p₀ i) a b := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hi Z.formula,
      ae_restrict_mem hu.measurableSet] with x hx hx'
    exact (hx i (mem_ball.mp hx'.2).le).trans (model_eq Z.length a x (p₀ i)).symm
  have hc : ContinuousOn γ (O ∩ ball (p₀ i) s) := fun _ hx =>
    (h.weight_smooth _ hx.1).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (model (p₀ i) a b) (O ∩ ball (p₀ i) s) := fun _ hx =>
    (derivative a b (fun e => hx.1.2 ⟨i,e.symm⟩)).continuousAt.continuousWithinAt
  exact (hu.eventually_mem (show y ∈ O ∩ ball (p₀ i) s from ⟨hy,hs⟩)).mono
    (fun _ hx => Measure.eqOn_open_of_ae_eq he hu hc hc' hx)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] [InnerProductSpace ℝ E] in
theorem local_weight (he : γ =ᶠ[𝓝 x] model z a b) (hb : 0 < b) (ρ : E → ℝ) :
    weight γ ρ =ᶠ[𝓝 x] Barrier.weight ρ z b a := by
  filter_upwards [he] with y hy
  rw [weight,Barrier.weight,hy,model_eq hb,dist_eq_norm,mul_comm]

theorem near_label (ho : IsOpen Ω) (Z : LabelData μ Ω γ p₀ a b s)
    (h : SmoothData Ω γ ρ p₀ σ) (i : ι) :
    ∃ R > (0:ℝ), ∃ D > (0:ℝ), ∀ y, 0 < dist y (p₀ i) → dist y (p₀ i) < R →
      y ∈ O ∧ ‖drift (weight γ ρ) y‖ ≤ D / dist y (p₀ i) := by
  obtain ⟨r,hr,hi⟩ := Metric.isOpen_iff.mp ho _ (Z.interior i)
  obtain ⟨t,ht,hd⟩ := h.density_drift (Z.interior i)
  obtain ⟨M,hM,hm⟩ := hd.bound ht h.exponent
  have hs := Z.radius
  have ha := Z.exponent
  refine ⟨min (min r s) (min t 1),by positivity,a+2*M,by positivity,?_⟩
  intro y hy hy'
  obtain ⟨⟨hr',hs'⟩,ht',h1⟩ := (show
    (dist y (p₀ i) < r ∧ dist y (p₀ i) < s) ∧ dist y (p₀ i) < t ∧ dist y (p₀ i) < 1
      by simpa only [lt_min_iff] using hy')
  have hy₀ := isolated Z i (hi hr') hy hs'
  have he := radial_formula ho Z h i hy₀ hs'
  have he' : drift γ y = drift (model (p₀ i) a b) y := by
    rw [drift,drift,he.self_of_nhds,he.fderiv_eq]
  refine ⟨hy₀,?_⟩
  rw [h.formula hy₀,he',add_div]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  refine add_le_add (by rw [dist_eq_norm]; exact model_bound ha Z.length (dist_pos.mp hy)) ?_
  exact (mul_le_mul_of_nonneg_left (hm y ht') (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_div_self (by positivity) hy h1.le)

end NonLocalLib.Application.G8.WeightedEq
