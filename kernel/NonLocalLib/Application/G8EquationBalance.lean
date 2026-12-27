module

public import NonLocalLib.Application.G8EquationSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From stationarity to a weak Laplace equation with drift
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

local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

def Stationary (μ : Measure E) (Ω : Set E) (γ ρ : E → ℝ) (p₀ : ι → E)
    (f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)) : Prop :=
  ∀ y : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω),
    admissible μ Ω γ y → (∀ i, Balls.trace μ y.1 (p₀ i) = 0) → variation μ Ω γ ρ f y = 0

omit [Fintype ι] in
theorem balance (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hp : ∀ i, p₀ i ∈ Ω) (hf : admissible μ Ω γ f) (hv : Stationary μ Ω γ ρ p₀ f)
    (hU : IsOpen U) (hi : U ⊆ Ω) (hn : ∀ i, p₀ i ∉ U)
    (hc : ContinuousOn γ U)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 1 (weight γ ρ) x ∧ 0 < weight γ ρ x)
    (hd : ContinuousOn (drift (weight γ ρ)) U)
    (hK : ∀ y ∈ U, ‖drift (weight γ ρ) y‖ ≤ K) :
    Weak μ U (value μ Ω f) (grad μ Ω f) (forcing U (grad μ Ω f) (weight γ ρ)) := by
  obtain ⟨hiu,hig⟩ := extended ho hb f
  have hiF := forcing_integrable hU hig hd hK
  refine ⟨hiu,hig,hiF,fun _ h v => extended_parts ho hb h hi v hf.1,?_⟩
  intro ψ h B
  obtain ⟨ht,hs⟩ := divide_test h hw
  obtain ⟨y,hy,hy₀,hy'⟩ := test_pair (μ:=μ) ho hb hU hc hp hn ht hs
  have eq := hv y hy hy₀
  let W := weight γ ρ
  have hz : (∫ x in Ω, W x * f.2 x (J (fderiv ℝ (ψ / W) x)) ∂μ) = 0 := by
    refine Eq.trans ?_ eq
    apply integral_congr_ae
    filter_upwards [hy'] with x hx
    rw [hx]
    rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [vanishing (mt (@hi x) hx) h hw,map_zero,map_zero,mul_zero])] at hz
  have he : EqOn (grad μ Ω f) ⇑f.2 Ω := fun x hx => indicator_of_mem hx _
  have hI (i) (_ : i ∈ Finset.univ) :=
    (h.diff (B i)).times (eval_int hig (B i))
  simp_rw [mul_comm (forcing U _ _ _)]
  rw [← integral_finsetSum _ hI,← add_eq_zero_iff_eq_neg,
    ← integral_add (integrable_finsetSum _ hI) (h.times hiF)]
  simp_rw [pointwise hi hU h hw B _ he]
  exact hz

end NonLocalLib.Application.G8.WeightedEq
