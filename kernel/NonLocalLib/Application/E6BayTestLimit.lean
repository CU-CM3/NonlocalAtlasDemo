module

public import NonLocalLib.Application.E6BayGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery of all bounded sign pairings from smooth cylinder tests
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

theorem sign_tests (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (P : H₀) (δ : ℝ) :
    ∃ ψ : ℕ → tests Ω, Tendsto (fun n => embed volume Ω hσ (ψ n)) atTop (𝓝 P) ∧
      ∀ y : State₀, Tendsto (fun n => lin ν₀ (foot (useRamp (ψ n) n δ).val) y)
        atTop (𝓝 (lin ν₀ (fun x => Entropy.sign δ (tr volume hb hσ P x)) y)) := by
  obtain ⟨ψ,hψ,hf⟩ := recovery (μ := volume) ho hb P
  refine ⟨ψ,hψ,fun y => ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun x => |y x| * 4)
  · intro n
    exact (against (L1.integrable_coeFn y) (useRamp (ψ n) n δ)).aestronglyMeasurable
  · exact (L1.integrable_coeFn y).abs.mul_const 4
  · intro n
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (ramp_bound n δ (foot (ψ n).val x)) (abs_nonneg _)
  filter_upwards [hf] with x hx
  exact (ramp_limit hx δ).const_mul _

/-- Fixed-profile identity with the actual L¹ data. -/
def Pair (c : ℝ) (P : chamber volume Ω hσ) (u y : State₀) : Prop :=
  ∀ φ : tests Ω, lin ν₀ (foot φ.val) u - lin ν₀ (foot φ.val) y =
    -(c * ⟪P,embed volume Ω hσ φ⟫)

omit [Nontrivial E] in
theorem pair_implicit (hJ : Resolves volume hb hσ m J Z) (hr : 0 < r)
    (f : bounded (volume.restrict Ω)) :
    Pair (r * mu σ) (Z r f) (J r f).val f.val := by
  obtain ⟨hs,he⟩ := hJ r hr f
  intro φ
  have ht := (hs.balance.eqn φ).trans
    (congrArg Neg.neg (real_inner_smul_left (Z r f) (embed volume Ω hσ φ) (r*mu σ)))
  rw [← ht,lin,lin,← integral_sub (against (L1.integrable_coeFn _) φ)
    (against (L1.integrable_coeFn _) φ)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,Pi.sub_apply,sub_mul]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
