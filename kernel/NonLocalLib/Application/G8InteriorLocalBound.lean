module

public import NonLocalLib.Application.G8InteriorAbsorb
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale invariant interior bound for the gradient with bounded drift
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

theorem choose_constants (hM : 0 < M) (hV : 0 < a) (hm : 0 < b) :
    ∃ D ≥ (1:ℝ), ∃ δ > (0:ℝ), ∀ R K B : ℝ, R*K ≤ δ → 0 ≤ B →
      a * (A*B + 2*R*(M*(K*(D*B)))) ≤ b*(D*B) := by
  let D := max 1 (2*a*A/b)
  have hd : 1 ≤ D := le_max_left _ _
  have hd' : 2*a*A ≤ D*b := (div_le_iff₀ hm).mp (le_max_right _ _)
  refine ⟨D,hd,b/(4*a*M),by positivity,fun R K B hR hB => ?_⟩
  have hh := (le_div_iff₀ (by positivity : 0 < 4*a*M)).mp hR
  have hn : 0 ≤ D := zero_le_one.trans hd
  linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hn hB),
    mul_le_mul_of_nonneg_right hd' hB]

def Recovers (μ : Measure E) (g : E → Y) (x : E) :=
  Tendsto (fun r => avg μ g r x) (𝓝[>] 0) (𝓝 (mass μ • g x))

/-- The constants depend only on the dimension and the Haar normalization.
The estimate applies on any interior ball after rescaling the drift. -/
theorem gradient_bound (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ L > (0:ℝ), ∃ δ > (0:ℝ), ∀ {Ω : Set E} {u F : E → ℝ} {G : E → E →L[ℝ] ℝ}
      {x : E} {R K : ℝ}, Weak μ Ω u G F → 0 ≤ K →
      (∀ᵐ y ∂μ.restrict Ω, ‖F y‖ ≤ K * ‖G y‖) →
      Recovers μ G x → 0 < R → R*K ≤ δ → closedBall x (2*R) ⊆ Ω →
      ‖G x‖ ≤ L * (amount μ G (2*R) x / R^dim) := by
  obtain ⟨A,ha,hw⟩ := (weight_kernel (E:=E)).bound
  obtain ⟨M,hm,hp⟩ := (field_kernel (E:=E)).bound
  have hb := mass_pos μ
  have hv := volume_pos μ
  obtain ⟨D,hd,δ,hδ,he⟩ := choose_constants (A:=A) hm
    (show 0 < 2^dim * μ.real (ball (0:E) 1) by positivity) hb
  have hd' := one_pos.trans_le hd
  refine ⟨A*D/mass μ,by positivity,δ,hδ,?_⟩
  intro Ω u F G x R K h hk hs ht hr hδ' hi
  let B := amount μ G (2*R) x / R^dim
  have hB : 0 ≤ B := div_nonneg (amount_nonneg _ _ _ _) (by positivity)
  have hx : amount μ G (2*R) x ≤ R^dim*B := by unfold B; rw [mul_div_cancel₀ _ (by positivity)]
  have h₁ (i : ℕ) := iterate h hr hi ha.le hw hm.le hp hx hk hs
    (show 0 ≤ D*B by positivity) (le_mul_of_one_le_left hB hd) (he R K B hδ' hB) i
  have h₂ : ‖mass μ • G x‖ ≤ A*(D*B) := by
    apply le_of_tendsto ((show Tendsto _ _ _ from ht).comp (rad_lim_pos hr)).norm
    filter_upwards with i
    have h₀ := rad_pos hr i
    refine (val_bound h.grad h₀ x hw).trans ?_
    rw [inv_mul_le_iff₀ (by positivity),mul_left_comm (rad R i ^ dim)]
    refine mul_le_mul_of_nonneg_left ((amount_mono h.grad ?_).trans (h₁ i)) ha.le
    exact ball_subset_ball (by linarith)
  rw [norm_smul,Real.norm_of_nonneg hb.le] at h₂
  change ‖G x‖ ≤ A*D / mass μ * B
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  linarith only [h₂]

#print axioms gradient_bound

end NonLocalLib.Application.G8.Interior
