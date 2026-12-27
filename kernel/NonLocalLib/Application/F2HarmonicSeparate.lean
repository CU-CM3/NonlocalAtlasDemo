module

public import NonLocalLib.Application.F2HarmonicAcross
public import NonLocalLib.Application.F2HarmonicLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F2 · Integrability in the three exterior regions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F2.Harmonic
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {p s σ a b β γ δ ε l k t r R H V K M F A C D Y d m Z N q : ℝ}
variable {i j : ℕ}

open NonLocalLib.Kernel E12Energy E1InteriorSupport E6Coercivity
open Caccioppoli PowerTest E1InteriorCutoff

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {S T B Ω Ω' : Set E} {u w f v φ η : E → ℝ} {o x y : E}


variable {g L : ℝ} {J : E → ℝ}

open TestSplit

variable {ρ τ : ℝ}

open E4.Bound
variable {c δ₀ lam U T₀ W P X Y₀ G h z : ℝ}
variable {K₀ : E → E → ℝ}

variable [Nontrivial E]

variable {θ α : ℝ}

open E1.Osc E3.Excess
variable {I J₀ t₀ d₀ h₀ b₀ : ℝ}

open E2.Harnack E3Transfer
open scoped ContDiff Convolution Pointwise
variable {ψ κ : E → ℝ} {z₀ ξ : E}

omit [Nontrivial E]
theorem across_int (ha : 0 ≤ dim E+σ) (hR : 0 < R)
    (hu : Continuous u) (hf : Remote μ 2 (dim E+σ) u)
    (hg : Integrable (gain 2 (dim E+σ)) μ) (hη : Space μ 2 (dim E+σ) η)
    (ht : tsupport η ⊆ ball (0:E) R) :
    let B := ball (0:E) (2*R)
    Integrable (action 2 (dim E+σ) u η) ((μ.restrict B).prod (μ.restrict Bᶜ)) := by
  let B := ball (0:E) (2*R)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) (2*R)).exists_bound_of_continuousOn hu.continuousOn
  have hm (z) (hz : z ∈ B) : |u z| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM z (ball_subset_closedBall hz)
  have h₀ : 0 < 2*R := by positivity
  let _ := finite_ball μ (0:E) (2*R)
  have hi := (space_integrable (localize hη B) (by norm_num)).abs
  have hj := ((shell_estimate h₀ hg 0).1.const_mul M).add (hf 0 _ h₀)
  refine ((hi.mul_prod hj).const_mul ((2:ℝ)^(dim E+σ))).mono'
    (action_meas hu.measurable hη.measurable _).aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball.compl)] with z hz
  exact crossing_le ha hR ht hm hz.1 hz.2

omit [BorelSpace E] in
theorem glue (hB : MeasurableSet B) (hs : tsupport η ⊆ B)
    (hi : Integrable (action 2 a u η) ((μ.restrict B).prod (μ.restrict B)))
    (hc : Integrable (action 2 a u η) ((μ.restrict B).prod (μ.restrict Bᶜ))) :
    Integrable (action 2 a u η) (μ.prod μ) := by
  have hc' : Integrable (action 2 a u η) ((μ.restrict Bᶜ).prod (μ.restrict B)) :=
    hc.swap.congr (Eventually.of_forall fun z => action_comm a u η z.1 z.2)
  have hz (x : E) (hx : x ∈ Bᶜ) : η x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have ho : IntegrableOn (action 2 a u η) (Bᶜ ×ˢ Bᶜ) (μ.prod μ) := by
    refine (integrable_zero _ _ _).congr ?_
    filter_upwards [ae_restrict_mem (hB.compl.prod hB.compl)] with z h
    change 0 = action 2 a u η (z.1,z.2)
    rw [action_eq,hz _ h.1,hz _ h.2,sub_zero,mul_zero]
  rw [Measure.prod_restrict] at hi hc hc'
  have hj := ((IntegrableOn.union hi hc).union hc').union ho
  apply integrableOn_univ.mp (hj.mono_set ?_)
  rintro ⟨x,y⟩ _
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx,hy]

theorem action_int (ha : 0 ≤ dim E+σ) (hu : ContDiff ℝ ∞ u)
    (hf : Remote μ 2 (dim E+σ) u)
    (hg : Integrable (gain 2 (dim E+σ)) μ) (hη : Space μ 2 (dim E+σ) η)
    (ht : HasCompactSupport η) :
    Integrable (action 2 (dim E+σ) u η) (μ.prod μ) := by
  obtain ⟨r,hr⟩ := ht.isBounded.subset_ball (0:E)
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hi : tsupport η ⊆ ball (0:E) R := hr.trans (ball_subset_ball (le_max_right _ _))
  let B := ball (0:E) (2*R)
  refine glue measurableSet_ball (hi.trans (ball_subset_ball (by linarith : R ≤ 2*R)))
    ?_ (across_int ha hR hu.continuous hf hg hη hi)
  have hk : Upper (μ.restrict B) (dim E+σ) 1 (kernel (dim E+σ)) := by
    refine ⟨zero_le_one,?_,fun _ _ => rad_nn _ _,Eventually.of_forall (fun _ => by simp [kernel])⟩
    unfold kernel radial
    fun_prop
  exact test_int (by norm_num) (smooth_energy hu 0 (2*R) hg) (localize hη B) hk
    hu.continuous.measurable (fun _ _ => rfl)

#print axioms action_int

end NonLocalLib.Application.F2.Harmonic
