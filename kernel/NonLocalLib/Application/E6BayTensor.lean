module

public import NonLocalLib.Application.E6BayPhysical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separated tests inside the physical cylinder formulation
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

def product (φ : tests Ω) (η : ℝ → ℝ) (z : ℝ × Space E) := η z.1 * φ.val z.2

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem product_test (φ : tests Ω) (ha : 0 < a) (hη : Distribution.TimeTest a b η) :
    Test Ω (product φ η) := by
  have hc : Core Ω φ.val := φ.property
  have hk := (isCompact_Icc (a := a) (b := b)).prod hc.compact.isCompact
  have hs : tsupport (product φ η) ⊆ (Icc a b) ×ˢ tsupport φ.val := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    refine ⟨Ioo_subset_Icc_self (Classical.byContradiction ?_),subset_tsupport φ.val ?_⟩
    · intro h
      exact hz (by rw [product,hη.2 _ h,zero_mul])
    intro h
    exact hz (by rw [product,h,mul_zero])
  exact ⟨(hη.1.comp contDiff_fst).mul ((hc.smooth.of_le (by simp)).comp contDiff_snd),
    hk.of_isClosed_subset (isClosed_tsupport _) hs,fun _ hz => hc.lateral _ (hs hz).2,
    fun _ hz => ha.trans_le (hs hz).1.1⟩

omit [Nontrivial E] in
theorem product_base (φ : tests Ω) (hη : Distribution.TimeTest a b η) (t : ℝ) :
    at_base U (product φ η) t = lin ν₀ (foot φ.val) (U t) * deriv η t := by
  rw [at_base,lin,← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  have hd := ((hη.1.differentiable one_ne_zero) t).hasDerivAt.mul_const (φ.val (base y))
  change U t y * deriv (fun r => η r * φ.val (base y)) t = U t y * φ.val (base y) * deriv η t
  rw [hd.deriv]
  ring

omit [Nontrivial E] in
theorem product_cylinder (φ : tests Ω) (ha : 0 < a)
    (hη : Distribution.TimeTest a b η) (t : ℝ) :
    in_cylinder V (product φ η) t = ⟪V t,embed volume Ω hσ φ⟫ * η t := by
  let W := fun s => embed volume Ω hσ (η s • φ)
  have he (s : ℝ) : ⇑(W s).val =ᵐ[(volume : Measure E).prod vertical]
      field σ (slice (product φ η) s) :=
    lift_ae (μ := volume) hσ (show Core Ω (η s • φ).val from (η s • φ).property)
  rw [in_cylinder_eq (product_test φ ha hη) he]
  unfold W
  rw [map_smul]
  exact (real_inner_smul_right (V t) (embed volume Ω hσ φ) (η t)).trans (mul_comm _ _)

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
