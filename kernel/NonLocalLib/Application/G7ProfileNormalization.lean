module

public import NonLocalLib.Application.G7
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# G7 · Normalization of the game operator

Calder, arXiv:1711.10144v4 (2018), equations (11)–(17), pp. 6–7.
https://arxiv.org/pdf/1711.10144v4

Only the continuity, nonnegativity and lower bounds of the profile
and maximality of its scaled value are needed here. The radial
normalization is computed on the Euclidean ball in positive dimension.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7.Calder
open Set Filter Topology MeasureTheory Metric
open NonLocalLib.Kernel.GraphGame

variable {Φ : ℝ → ℝ} {s h p : ℝ}

structure Profile (Φ : ℝ → ℝ) (s : ℝ) : Prop where
  continuous : ContinuousOn Φ (Ici 0)
  nonnegative : ∀ r, 0 ≤ r → 0 ≤ Φ r
  near : ∀ r ∈ Ioo (0:ℝ) 1, 1 ≤ Φ r
  location : s ∈ Ioo (0:ℝ) 2
  peak : ∀ r ∈ Icc (0:ℝ) 2, r * Φ r ≤ s * Φ s

lemma Profile.zero (H : Profile Φ s) : 1 ≤ Φ 0 := by
  have hc : Continuous (fun t : ℝ => Φ |t|) :=
    H.continuous.comp_continuous continuous_abs (fun t => abs_nonneg _)
  have sub : Ioo (0:ℝ) 1 ⊆ {t | 1 ≤ Φ |t|} := by
    intro r hr
    simp only [mem_ofPred_eq, abs_of_pos hr.1]
    exact H.near r hr
  have h := (isClosed_le continuous_const hc).closure_subset (closure_mono sub
    (show (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩))
  simpa using h

lemma Profile.peak_pos (H : Profile Φ s) : 0 < Φ s := by
  have hh := (mul_pos (by norm_num : 0 < (1/2:ℝ))
    (zero_lt_one.trans_le (H.near (1/2) (by constructor <;> norm_num)))).trans_le
      (H.peak (1/2) (by constructor <;> norm_num))
  exact pos_of_mul_pos_right hh H.location.1.le

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def moment₁ (d : ℕ) (Φ : ℝ → ℝ) :=
  ∫ z in ball (0 : Space d) 2, Φ ‖z‖

def moment₂ (d : ℕ) (Φ : ℝ → ℝ) :=
  (1/2:ℝ) * ∫ z in ball (0 : Space d) 2, Φ ‖z‖ * (z 0)^2

def normalization (d : ℕ) (Φ : ℝ → ℝ) (s : ℝ) :=
  moment₂ d Φ / (s^2 * Φ s * moment₁ d Φ)

lemma positive_ball {d : ℕ} {f : Space d → ℝ} (hc : Continuous f)
    (hn : ∀ z, 0 ≤ f z) {z : Space d} (hz : ‖z‖ < 2) (hf : 0 < f z) :
    0 < ∫ y in ball (0 : Space d) 2, f y := by
  have hi : IntegrableOn f (ball 0 2) volume :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space d) 2)).mono_set
      ball_subset_closedBall
  rw [integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hn) hi,
    Measure.restrict_apply' measurableSet_ball]
  let U := {x | 0 < f x} ∩ ball (0:Space d) 2
  have ho : IsOpen U := (isOpen_lt continuous_const hc).inter isOpen_ball
  have hu : z ∈ U := ⟨hf,by simpa using hz⟩
  exact (ho.measure_pos volume ⟨z,hu⟩).trans_le
    (measure_mono fun x hx => ⟨hx.1.ne',hx.2⟩)

lemma Profile.moment₁_pos (H : Profile Φ s) (d : ℕ) : 0 < moment₁ d Φ := by
  apply positive_ball (H.continuous.comp_continuous continuous_norm (fun _ => norm_nonneg _))
    (fun _ => H.nonnegative _ (norm_nonneg _)) (z := 0)
  · simp
  · simpa using zero_lt_one.trans_le H.zero

lemma Profile.moment₂_pos (H : Profile Φ s) (d : ℕ) : 0 < moment₂ d Φ := by
  let e : Space d := EuclideanSpace.single 0 (1/2)
  have he : ‖e‖ = (1/2:ℝ) := by norm_num [e,EuclideanSpace.single]
  have he' : e 0 = (1/2:ℝ) := by simp [e,EuclideanSpace.single]
  have hc : Continuous (fun z : Space d => Φ ‖z‖ * (z 0)^2) :=
    (H.continuous.comp_continuous continuous_norm (fun _ => norm_nonneg _)).mul (by fun_prop)
  refine mul_pos (by norm_num : 0 < (1/2:ℝ)) (positive_ball hc
    (fun z => mul_nonneg (H.nonnegative _ (norm_nonneg _)) (sq_nonneg _))
    (z := e) (by rw [he]; norm_num) ?_)
  rw [he,he']
  exact mul_pos (zero_lt_one.trans_le (H.near _ (by constructor <;> norm_num))) (by positivity)

/-- Equation (17) has a positive denominator and positive numerator. -/
theorem normalization_pos (H : Profile Φ s) (d : ℕ) : 0 < normalization d Φ s :=
  div_pos (H.moment₂_pos d) (mul_pos (mul_pos (sq_pos_of_pos H.location.1)
    H.peak_pos) (H.moment₁_pos d))

#print axioms normalization_pos

end NonLocalLib.Application.G7.Calder
