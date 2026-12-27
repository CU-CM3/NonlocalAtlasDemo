module

public import NonLocalLib.Application.E6BayTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparison applies to every solution of the physical cylinder equation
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

variable {x : Lp ℝ 1 (volume.restrict Ω)}

variable {W₀ : Curve (chamber volume Ω hσ)} {hm : 0 < m}
  {q : ℝ≥0 → bounded (volume.restrict Ω)}

open E5Harmonic
variable {Φ : ℝ × Space E → ℝ}

variable {η : ℝ → ℝ}

theorem positive_restrict {F : ℝ → ℝ} (ha : 0 < a) (hz : ∀ t ∉ Icc a b, F t = 0) :
    (∫ t in Ioi (0:ℝ), F t) = ∫ t in Ioc a b, F t := by
  rw [← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0:ℝ))
      (fun t ht => hz t fun h => ht (ha.trans_le h.1))]

omit [Nontrivial E] in
theorem PhysicalEquation.separate (h : PhysicalEquation U V) (ha : 0 < a)
    (φ : tests Ω) (hη : Distribution.TimeTest a b η) :
    (∫ t in Ioc a b, lin ν₀ (foot φ.val) (U t) * deriv η t) =
      ∫ t in Ioc a b, (mu σ * ⟪V t,embed volume Ω hσ φ⟫) * η t := by
  have he := (h _ (product_test φ ha hη)).2.2
  simp only [product_base φ hη,product_cylinder φ ha hη] at he
  have hz (t : ℝ) (hx : t ∉ Icc a b) : deriv η t = 0 := by
    have hv : η =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
      exact hη.2 _ (fun h => hy (Ioo_subset_Icc_self h))
    rw [hv.deriv_eq,deriv_const']
  rw [positive_restrict (b := b) ha (fun t ht => mul_eq_zero_of_right _ (hz t ht)),
    positive_restrict (b := b) ha
      (fun t ht => mul_eq_zero_of_right _ (hη.2 _ fun hx => ht (Ioo_subset_Icc_self hx))),
    ← integral_const_mul] at he
  exact he.trans (integral_congr_ae (Eventually.of_forall fun _ => (mul_assoc _ _ _).symm))

/-- The initial value, continuous L¹ state, pressure trace, local energy
and full spacetime identity of Definition 4.2. -/
structure SolutionPath (hb : Bornology.IsBounded Ω) (m : ℝ)
    (f : State₀) (u : ℝ≥0 → State₀) (V : ℝ → H₀) : Prop where
  start : u 0 = f
  time : Continuous u
  square : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp V 2 (volume.restrict (Ioc a b))
  trace : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ᵐ x ∂ν₀,
    tr volume hb hσ (V t) x = pressure m (u t.toNNReal x)
  identity : PhysicalEquation (fun t => u t.toNNReal) V

omit [Nontrivial E] in
theorem SolutionPath.restrict {u : ℝ≥0 → State₀} (h : SolutionPath hb m f u V) :
    WeakPath hb m (fun t => u t.toNNReal) V :=
  ⟨h.time.comp continuous_real_toNNReal,h.square,h.trace,
    fun _ _ ha _ φ _ hη => h.identity.separate ha φ hη⟩

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
