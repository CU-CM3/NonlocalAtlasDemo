module

public import NonLocalLib.Application.E6BayWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time translations of separated test functions and their integrals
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

variable {d : ℝ} {η : ℝ → ℝ}

def delayed (d : ℝ) (η : ℝ → ℝ) (s : ℝ) := η (s+d)

theorem delayed_test (hη : Distribution.TimeTest a b η) (d : ℝ) :
    Distribution.TimeTest (a-d) (b-d) (delayed d η) := by
  refine ⟨hη.1.comp (contDiff_id.add contDiff_const),fun t ht => hη.2 (t+d) ?_⟩
  exact fun h => ht ⟨sub_lt_iff_lt_add.mpr h.1,lt_sub_iff_add_lt.mpr h.2⟩

theorem delayed_deriv (hη : Distribution.TimeTest a b η) (t d : ℝ) :
    deriv (delayed d η) (t-d) = deriv η t := by
  have h := (((hη.1.differentiable one_ne_zero) ((t-d)+d)).hasDerivAt.comp (t-d)
    ((hasDerivAt_id' _).add_const d))
  change HasDerivAt (delayed d η) (_ * 1) _ at h
  rw [h.deriv,mul_one,sub_add_cancel]

theorem shift_interval (hab : a ≤ b) (d : ℝ) (F : ℝ → ℝ) :
    (∫ t in Ioc (a-d) (b-d), F t) = ∫ t in Ioc a b, F (t-d) := by
  rw [← intervalIntegral.integral_of_le (sub_le_sub_right hab d),
    ← intervalIntegral.integral_of_le hab,intervalIntegral.integral_comp_sub_right]

theorem translated (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [IsFiniteMeasure (volume.restrict Ω)]
    (he : Equation (tr volume hb hσ) (mu σ) q W₀)
    (ht : ∀ t > d, (q (t-d).toNNReal).val = U t)
    (hv : ∀ᵐ t ∂volume.restrict (Ioi d), V t = W₀ (t-d))
    (had : d ≤ a) (hab : a ≤ b) (φ : tests Ω) (hη : Distribution.TimeTest a b η) :
    (∫ t in Ioc a b, lin ν₀ (foot φ.val) (U t) * deriv η t) =
      ∫ t in Ioc a b, (mu σ * ⟪V t,embed volume Ω hσ φ⟫) * η t := by
  have hx := separated he (embed volume Ω hσ φ) _ (delayed_test hη d)
  rw [shift_interval hab,shift_interval hab] at hx
  refine Eq.trans ?_ (hx.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
    rw [base_action ho hb hσ,ht t (had.trans_lt ht'.1),delayed_deriv hη]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi had)) hv] with t h
  rw [h,delayed,sub_add_cancel]

end NonLocalLib.Application.E6Cylinder.Trajectories.Dirichlet
