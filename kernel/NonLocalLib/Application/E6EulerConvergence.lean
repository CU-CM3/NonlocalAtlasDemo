module

public import NonLocalLib.Application.E6EulerDense
public import NonLocalLib.Application.E6StepIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Convergence for all bounded integrable data

Step contractions and approximation by the range of a single step
transfer the rectangular estimate to arbitrary initial data. The
endpoint is independent of the choice of matching meshes.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerConvergence
open MeasureTheory Real Filter Topology E6Mild E6MildTests E6StepMoment
open E6EulerGrid NonLocalLib.Kernel ContractiveExtension
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h r : ℝ} {J : Resolver μ} {t : ℝ≥0}

def Approx (J : Resolver μ) : Prop :=
  ∀ f : bounded μ, ∀ δ > (0:ℝ), ∃ r > (0:ℝ), dist (J r f).val f.val < δ

theorem positive (hm : 0 < m) (hJ : Stationary μ κ m J) (hh : 0 < h)
    (f g : bounded μ) (i : ℕ) :
    directed ((J h)^[i] f).val ((J h)^[i] g).val ≤ directed f.val g.val := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply le_trans _ ih
    rw [ContractiveExtension.integral,ContractiveExtension.integral]
    exact E5TraceResolvent.pair hm hh hJ _ _

theorem close (hm : 0 < m) (hJ : Stationary μ κ m J) (hh : 0 < h)
    (f g : bounded μ) (i : ℕ) :
    dist ((J h)^[i] f).val ((J h)^[i] g).val ≤ dist f.val g.val := by
  rw [ContractiveExtension.split,ContractiveExtension.split]
  exact add_le_add (positive hm hJ hh f g i) (positive hm hJ hh g f i)

theorem cap (hm : 0 < m) (hJ : Stationary μ κ m J) (hh : 0 < h)
    (f : bounded μ) {B : ℝ} (hB : 0 ≤ B) (hb : Cap μ f.val B) (i : ℕ) :
    Cap μ ((J h)^[i] f).val B := by
  induction i with
  | zero => exact hb
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact E5TraceResolvent.cap hm hh hJ _ hB ih

theorem compare (hm : 0 < m) (hJ : Stationary μ κ m J) (hh : 0 < h)
    {k : ℝ} (hk : 0 < k) (f g : bounded μ) (i j : ℕ) :
    dist ((J h)^[i] f).val ((J k)^[j] f).val ≤
      dist g.val f.val + dist ((J h)^[i] g).val ((J k)^[j] g).val + dist g.val f.val := by
  apply (dist_triangle _ ((J k)^[j] g).val _).trans
  apply add_le_add _ (close hm hJ hk g f j)
  apply (dist_triangle _ ((J h)^[i] g).val _).trans
  exact add_le_add ((close hm hJ hh f g i).trans_eq (dist_comm _ _)) le_rfl

theorem endpoint (hm : 0 < m) (hJ : Stationary μ κ m J) (hd : Approx J)
    (ht : 0 < t) (f : bounded μ) :
    ∃ u : bounded μ, Tendsto (fun n => run J t n f) atTop (𝓝 u.val) := by
  have ha : CauchySeq (fun n => run J t n f) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have h₁ : 0 < ε/3 := by positivity
    obtain ⟨r,hr,hf⟩ := hd f _ h₁
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (cauchy hm hJ ht hr f) _ h₁
    refine ⟨N,?_⟩
    intro i hi j hj
    apply (compare hm hJ (width_pos ht i) (width_pos ht j) f (J r f) (i+1) (j+1)).trans_lt
    have hh := hN i hi j hj
    unfold run at hh
    linarith only [hf,hh]
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete ha
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound f
  have hb' : Cap μ u B := E6StepIteration.closed hu
    (Eventually.of_forall fun n => cap hm hJ (width_pos ht n) f hB.le hb (n+1))
  refine ⟨⟨u,?_⟩,hu⟩
  apply memLp_top_of_bound (Lp.stronglyMeasurable u).aestronglyMeasurable B
  simpa only [Real.norm_eq_abs] using (show ∀ᵐ x ∂μ, |u x| ≤ B from hb')

structure Mesh (t : ℝ≥0) (h : ℕ → ℝ) (i : ℕ → ℕ) : Prop where
  pos : ∀ n, 0 < h n
  small : Tendsto h atTop (𝓝 0)
  endpt : Tendsto (fun n => (i n:ℝ)*h n) atTop (𝓝 (t:ℝ))

theorem equal_grid (ht : 0 < t) : Mesh t (width t) (fun n => n+1) :=
  ⟨width_pos ht,width_zero t,by simp only [exact_time]; exact tendsto_const_nhds⟩

theorem same (hm : 0 < m) (hJ : Stationary μ κ m J) (hd : Approx J)
    (f : bounded μ) {a b : ℕ → ℝ} {i j : ℕ → ℕ} (ha : Mesh t a i) (hb : Mesh t b j) :
    Tendsto (fun n => dist ((J (a n))^[i n] f).val ((J (b n))^[j n] f).val) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h₁ : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hf⟩ := hd f _ h₁
  let D := dist (J r f).val f.val / r
  have hl : Tendsto (fun n => variance (a n) (b n) (i n*a n) (j n*b n)*D^2)
      atTop (𝓝 0) := by
    simpa only [variance,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,zero_mul]
      using (((((ha.endpt.sub hb.endpt).pow 2).add
        (ha.endpt.mul ha.small)).add (hb.endpt.mul hb.small)).mul_const (D^2))
  filter_upwards [hl.eventually (gt_mem_nhds (pow_pos h₁ 2))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  apply (compare hm hJ (ha.pos n) (hb.pos n) f (J r f) (i n) (j n)).trans_lt
  have he := (square hm hJ (ha.pos n) (hb.pos n) hr f (i n) (j n)).trans_lt hn
  have h₂ : dist ((J (a n))^[i n] (J r f)).val ((J (b n))^[j n] (J r f)).val < ε/3 :=
    lt_of_not_ge (fun h => he.not_ge (pow_le_pow_left₀ h₁.le h 2))
  linarith only [hf,h₂]

#print axioms endpoint
#print axioms same

end NonLocalLib.Application.E6EulerConvergence
