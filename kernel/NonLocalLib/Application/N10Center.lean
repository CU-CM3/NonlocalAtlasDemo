module

public import NonLocalLib.Application.N10Angular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# N10 · The continuous centered quotient

The angular average is a genuine integral over directions. At the
center the apparent singularity is removed by the quadrature law
for quadratic forms and the directional remainder estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10.Power
open MeasureTheory Set Filter Topology

variable {n : ℕ}

structure Test (σ : Measure (Point n)) (u : Point n → ℝ) (x : Point n)
    (H : Matrix n) (B L : ℝ) : Prop where
  angular : Law σ
  cont : Continuous u
  bounded : ∀ z, |u z| ≤ B
  positive : 0 ≤ L
  paths : ∀ᵐ z ∂σ, ∃ g q : ℝ → ℝ, Along (fun t => diff u x t z) g q (quad H z) L

def mean (σ : Measure (Point n)) (u : Point n → ℝ) (x : Point n) (t : ℝ) :=
  ∫ z, diff u x t z ∂σ

def center (σ : Measure (Point n)) (u : Point n → ℝ) (x : Point n) (H : Matrix n)
    (t : ℝ) := if t = 0 then -(trace H / (n:ℝ)) else mean σ u x t / t^2

namespace Test
variable {σ : Measure (Point n)} [IsProbabilityMeasure σ]
    {u : Point n → ℝ} {x : Point n} {H : Matrix n} {B L : ℝ}

omit [IsProbabilityMeasure σ] in
lemma cap (a : Test σ u x H B L) (t : ℝ) (z : Point n) :
    ‖diff u x t z‖ ≤ 4 * B := by
  obtain ⟨m,n⟩ := abs_le.mp (a.bounded x)
  obtain ⟨j,k⟩ := abs_le.mp (a.bounded (x+t • z))
  obtain ⟨p,q⟩ := abs_le.mp (a.bounded (x-t • z))
  rw [Real.norm_eq_abs,diff]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

omit [IsProbabilityMeasure σ] in
lemma measurable (a : Test σ u x H B L) (t : ℝ) :
    AEStronglyMeasurable (diff u x t) σ := by
  have c : Continuous (diff u x t) := by
    have hu := a.cont
    unfold diff
    fun_prop
  exact c.aestronglyMeasurable

lemma integrable (a : Test σ u x H B L) (t : ℝ) : Integrable (diff u x t) σ :=
  (integrable_const (4*B)).mono' (a.measurable t) (Eventually.of_forall (a.cap t))

theorem mean_cap (a : Test σ u x H B L) (t : ℝ) : |mean σ u x t| ≤ 4*B := by
  rw [← Real.norm_eq_abs,mean]
  refine (norm_integral_le_of_norm_le (integrable_const _)
    (Eventually.of_forall (a.cap t))).trans_eq ?_
  simp

theorem mean_cont (a : Test σ u x H B L) : Continuous (mean σ u x) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  refine tendsto_integral_filter_of_norm_le_const (F := diff u x)
    (Eventually.of_forall a.measurable)
    ⟨_,Eventually.of_forall fun t => Eventually.of_forall (a.cap t)⟩ ?_
  filter_upwards with z
  have c : Continuous (fun t => diff u x t z) := by
    have hu := a.cont
    unfold diff
    fun_prop
  exact c.continuousAt

lemma central_bound (a : Test σ u x H B L) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    |mean σ u x t + t^2*(trace H/(n:ℝ))| ≤ L*t^3 := by
  obtain ⟨Q,e⟩ := a.angular.quadratic H
  rw [mean,← e,← integral_const_mul,← integral_add (a.integrable t) (Q.const_mul _),
    ← Real.norm_eq_abs]
  have bound : ∀ᵐ z ∂σ, ‖diff u x t z + t^2 * quad H z‖ ≤ L*t^3 := by
    filter_upwards [a.paths] with z hz
    obtain ⟨g,q,p⟩ := hz
    rw [Real.norm_eq_abs]
    exact remainder p a.positive ht
  exact (norm_integral_le_of_norm_le (integrable_const _) bound).trans_eq (by simp)

lemma centered (a : Test σ u x H B L) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |center σ u x H t - center σ u x H 0| ≤ L*t := by
  rcases ht.1.eq_or_lt with z|p
  · simp [← z]
  rw [center,center,ite_eq_right p.ne',ite_eq_left rfl,sub_neg_eq_add]
  have e : mean σ u x t/t^2 + trace H/(n:ℝ) =
      (mean σ u x t + t^2*(trace H/(n:ℝ)))/t^2 := by
    rw [add_div,mul_div_cancel_left₀ _ (pow_pos p 2).ne']
  rw [e,abs_div,abs_of_pos (pow_pos p 2)]
  exact (div_le_iff₀ (pow_pos p 2)).mpr
    ((a.central_bound ⟨p,ht.2⟩).trans_eq (by ring))

theorem center_cont (a : Test σ u x H B L) :
    ContinuousOn (center σ u x H) (Icc (0:ℝ) 1) := by
  intro r hr
  by_cases h : r = 0
  · subst r
    apply Metric.continuousWithinAt_iff.mpr
    intro ε he
    have p : 0 < L+1 := by linarith [a.positive]
    refine ⟨ε/(L+1),div_pos he p,?_⟩
    intro t ht near
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at near
    rw [Real.dist_eq]
    exact (a.centered ht).trans_lt (by linarith only [(lt_div_iff₀ p).mp near,ht.1])
  have c : ContinuousAt (fun t : ℝ => mean σ u x t/t^2) r :=
    a.mean_cont.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero 2 h)
  apply ContinuousAt.continuousWithinAt
  apply c.congr
  filter_upwards [isOpen_ne.mem_nhds h] with t ht
  exact (ite_eq_right (show t ≠ 0 from ht)).symm

end Test
end NonLocalLib.Application.N10.Power
