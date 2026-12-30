module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import NonLocalLib.Kernel.MatchLabels
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration on all cells and scales
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E} {w : E → ℝ}
    {a b r : ℝ} {n : ℕ}

structure Part (w : E → ℝ) : Prop where
  measurable : Measurable w
  lower : ∀ x, 0 ≤ w x
  upper : ∀ x, w x ≤ 1

structure Draws (P : Measure X) (μ : Measure E) (Z : ℕ → X → E) : Prop where
  law : ∀ i, MeasurePreserving (Z i) P μ
  joint : iIndepFun Z P

def sampleMean {ι : Type*} [Fintype ι] (z : ι → E) (w : E → ℝ) :=
  (∑ i, w (z i)) / (Fintype.card ι : ℝ)

theorem bounded_exp (ha : |a| ≤ 1) (hb : b ∈ Icc (0:ℝ) 1) :
    exp (a*b) ≤ 1 + (a + a^2)*b := by
  have h : |a*b| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg hb.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb.2).trans ha
  have hl := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le h)
  nlinarith [mul_nonneg (sq_nonneg a) (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]

theorem Part.integrable [IsFiniteMeasure μ] (h : Part w) : Integrable w μ := by
  apply (integrable_const (μ:=μ) (1:ℝ)).mono' h.measurable.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.lower x)]
    exact h.upper x

theorem Part.exp_integrable [IsFiniteMeasure μ] (h : Part w) (a : ℝ) :
    Integrable (fun x => exp (a*w x)) μ := by
  have hm : Measurable (fun x => exp (a*w x)) := (measurable_const.mul h.measurable).exp
  apply (integrable_const (μ:=μ) (exp |a|)).mono' hm.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (h.lower _)).trans
    (mul_le_of_le_one_right (abs_nonneg _) (h.upper _))

theorem Part.exp_integral [IsProbabilityMeasure μ] (h : Part w) (ha : |a| ≤ 1) :
    (∫ x, exp (a*w x) ∂μ) ≤ exp ((a+a^2) * ∫ x, w x ∂μ) := by
  have hh : Integrable (fun x => (1:ℝ) + (a+a^2)*w x) μ :=
    (integrable_const _).add (h.integrable.const_mul _)
  apply (integral_mono (h.exp_integrable _) hh
    (fun x => bounded_exp ha ⟨h.lower x,h.upper x⟩)).trans
  rw [integral_add (integrable_const _) (h.integrable.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,add_comm]
  exact add_one_le_exp _

#print axioms bounded_exp
#print axioms Part.integrable
#print axioms Part.exp_integrable
#print axioms Part.exp_integral

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E} {w : E → ℝ}
    {a b r : ℝ} {n : ℕ}

def reading (w : E → ℝ) (Z : ℕ → X → E) (n : ℕ) (ω : X) :=
  sampleMean (fun i : Fin n => Z i.val ω) w

omit [MeasurableSpace E] [MeasurableSpace X] in
theorem mean_sum (w : E → ℝ) (Z : ℕ → X → E) (n : ℕ) (ω : X) :
    reading w Z n ω = (∑ i : Fin n, w (Z i.val ω)) / n := by
  simp [reading,sampleMean]

theorem Draws.reading_part (hd : Draws P μ Z) (hw : Part w) (n : ℕ) :
    Part (reading w Z n) := by
  constructor
  · simp_rw [funext (mean_sum w Z n)]
    exact (Finset.measurable_fun_sum _ (fun i _ =>
      hw.measurable.comp (hd.law i.val).measurable)).div_const _
  · intro ω
    rw [mean_sum]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => hw.lower _) (by positivity)
  intro ω
  rw [mean_sum]
  by_cases hn : n = 0
  · simp [hn]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := Finset.sum_le_sum fun _ _ => hw.upper _
    _ = 1*n := by simp

theorem Draws.exponential [IsProbabilityMeasure P] (hd : Draws P μ Z)
    (hw : Part w) (a : ℝ) (hn : 0 < n) :
    (∫ ω, exp (a*n*reading w Z n ω) ∂P) = (∫ x, exp (a*w x) ∂μ)^n := by
  let G : E → ℝ := fun x => exp (a*w x)
  have hm : Measurable G := (measurable_const.mul hw.measurable).exp
  have eq (ω : X) : exp (a*n*reading w Z n ω) = ∏ i : Fin n, G (Z i.val ω) := by
    rw [mean_sum,mul_assoc, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      Finset.mul_sum,exp_sum]
  have h := hd.joint.precomp (show Function.Injective (@Fin.val n) from Fin.val_injective)
  have hp := h.integral_fun_prod_comp (f:=fun _ => G)
    (fun i => (hd.law _).measurable.aemeasurable)
    (fun _ => hm.aestronglyMeasurable)
  simp_rw [eq]
  apply hp.trans
  have he (i : Fin n) : (∫ ω, G (Z i.val ω) ∂P) = ∫ x, G x ∂μ := by
    rw [← integral_map (hd.law _).measurable.aemeasurable hm.aestronglyMeasurable,(hd.law _).map_eq]
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

#print axioms mean_sum
#print axioms Draws.reading_part
#print axioms Draws.exponential

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E} {w : E → ℝ}
    {a b r : ℝ} {n : ℕ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem Draws.pressure (hd : Draws P μ Z) (hw : Part w) (ha : |a| ≤ 1)
    (hn : 0 < n) :
    (∫ ω, exp (a*n*reading w Z n ω) ∂P) ≤
      exp (n * ((a+a^2) * ∫ x, w x ∂μ)) := by
  rw [hd.exponential hw a hn,exp_natCast_mul]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le)) (hw.exp_integral ha) _

theorem Draws.tail (hd : Draws P μ Z) (hw : Part w) (ha : |a| ≤ 1)
    (hn : 0 < n) {S : Set X}
    (hs : ∀ ω ∈ S, (a+2*a^2) * (∫ x, w x ∂μ) ≤ a * reading w Z n ω) :
    P.real S ≤ exp (-(n:ℝ) * a^2 * (∫ x, w x ∂μ)) := by
  let m := ∫ x, w x ∂μ
  let b := (n:ℝ)*((a+2*a^2)*m)
  let F := fun ω => exp (a*n*reading w Z n ω)
  have hi : Integrable F P := (hd.reading_part hw n).exp_integrable _
  have hp : 0 ≤ᵐ[P] F := Eventually.of_forall fun _ => (exp_pos _).le
  have he := mul_meas_ge_le_integral_of_nonneg hp hi (exp b)
  have hh : P.real S ≤ P.real {ω | exp b ≤ F ω} := by
    refine measureReal_mono ?_
    intro ω hω
    rw [mem_ofPred_eq]
    apply exp_le_exp.mpr
    dsimp [b,m]
    rw [mul_comm a (n:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs ω hω) (by positivity)
  apply le_of_mul_le_mul_left _ (exp_pos b)
  refine (mul_le_mul_of_nonneg_left hh (exp_pos b).le).trans
    (he.trans ((hd.pressure hw ha hn).trans ?_))
  rw [← exp_add]
  apply le_of_eq
  congr 1
  dsimp [b,m]
  ring

#print axioms Draws.pressure
#print axioms Draws.tail

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E} {w : E → ℝ}
    {a b r : ℝ} {n : ℕ}

def accurate (m y r : ℝ) : Prop := (1-r)*m ≤ y ∧ y ≤ (1+r)*m

theorem Draws.concentration [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hd : Draws P μ Z) (hw : Part w) (hn : 0 < n) (hr : r ∈ Icc (0:ℝ) 1) :
    P.real {ω | ¬accurate (∫ x, w x ∂μ) (reading w Z n ω) r} ≤
      2 * exp (-(n:ℝ) * (r/2)^2 * (∫ x, w x ∂μ)) := by
  let m := ∫ x, w x ∂μ
  let L := {ω | reading w Z n ω < (1-r)*m}
  let U := {ω | (1+r)*m < reading w Z n ω}
  have he : {ω | ¬accurate m (reading w Z n ω) r} = L ∪ U := by
    ext ω
    simp only [Set.mem_ofPred_eq,accurate,mem_union,L,U,not_and_or,not_le]
  have ha : |r/2| ≤ 1 := by
    rw [abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2]
  rw [he,two_mul]
  apply (measureReal_union_le L U).trans
  apply add_le_add
  · rw [← neg_sq (r/2)]
    apply hd.tail hw (a:=-(r/2)) (by rw [abs_neg];exact ha) hn
    intro ω hω
    change reading w Z n ω < (1-r)*m at hω
    change _ * m ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hω.le hr.1]
  apply hd.tail hw ha hn
  intro ω hω
  change (1+r)*m < reading w Z n ω at hω
  change _ * m ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hω.le hr.1]

#print axioms Draws.concentration

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E} {w : E → ℝ}
    {a b r : ℝ} {n : ℕ}

theorem exp_pressure {m : ℝ} (hn : 0 < n)
    (hl : 4 * log n ≤ (n:ℝ) * (r/2)^2 * m) :
    exp (-(n:ℝ) * (r/2)^2 * m) ≤ 1 / (n:ℝ)^4 := by
  calc
    _ ≤ exp (-(4 * log n)) := exp_le_exp.mpr (by linarith)
    _ = _ := by
      rw [exp_neg,one_div]
      congr 1
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,exp_natCast_mul,exp_log (by positivity)]

theorem Draws.fourth [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hd : Draws P μ Z) (hw : Part w) (hn : 0 < n) (hr : r ∈ Icc (0:ℝ) 1)
    (hl : 4 * log n ≤ (n:ℝ) * (r/2)^2 * ∫ x, w x ∂μ) :
    P.real {ω | ¬accurate (∫ x, w x ∂μ) (reading w Z n ω) r} ≤ 2 * (1 / (n:ℝ)^4) :=
  (hd.concentration hw hn hr).trans (mul_le_mul_of_nonneg_left (exp_pressure hn hl) (by norm_num))

theorem almost_every_tail [IsProbabilityMeasure P] {S : ℕ → Set X}
    (h : ∀ᶠ n : ℕ in atTop, P.real (S n) ≤ 2 * (1 / (n:ℝ)^2)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ S n := by
  have hs : Summable fun n => P.real (S n) := by
    apply Summable.of_norm_bounded_eventually
      ((Real.summable_one_div_nat_pow (p:=2) |>.mpr (by decide)).mul_left 2)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact hn
  refine ae_eventually_notMem ?_
  have he := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hs
  simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  rw [← he]
  exact ENNReal.ofReal_ne_top

#print axioms exp_pressure
#print axioms Draws.fourth
#print axioms almost_every_tail

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    {r : ℕ → ℝ} {L n : ℕ}

def estimates (μ : Measure E) (u : ∀ k, B k → E → ℝ) {ι : Type*} [Fintype ι]
    (z : ι → E) (r : ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ k ≤ L, ∀ i : B k, accurate (∫ x, u k i x ∂μ) (sampleMean z (u k i)) (r k)

theorem Draws.simultaneous [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hd : Draws P μ Z) (hw : ∀ k, ∀ i : B k, Part (u k i))
    (hn : 0 < n) (hl : L < n)
    (hs : ∀ k ≤ L, Fintype.card (B k) ≤ n)
    (hr : ∀ k ≤ L, r k ∈ Icc (0:ℝ) 1)
    (ht : ∀ k ≤ L, ∀ i : B k, 4 * log n ≤ (n:ℝ) * (r k/2)^2 * ∫ x, u k i x ∂μ) :
    P.real {ω | ¬ estimates μ u (fun i : Fin n => Z i.val ω) r L} ≤
      2 * (1 / (n:ℝ)^2) := by
  let bad := fun (k : ℕ) (i : B k) => {ω |
    ¬ accurate (∫ x, u k i x ∂μ) (reading (u k i) Z n ω) (r k)}
  let row := fun k => ⋃ i ∈ (Finset.univ : Finset (B k)), bad k i
  have eq : {ω | ¬ estimates μ u (fun i : Fin n => Z i.val ω) r L} =
      ⋃ k ∈ Finset.range (L+1), row k := by
    ext ω
    simp [row,bad,estimates,reading]
  let D := 2 * (1 / (n:ℝ)^4)
  have hd' : 0 ≤ D := by unfold D; positivity
  have hr' : ∀ k ∈ Finset.range (L+1), P.real (row k) ≤ n * D := by
    intro k hk
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    apply (measureReal_biUnion_finset_le _ (bad k)).trans
    calc
      _ ≤ ∑ _ : B k, D := Finset.sum_le_sum fun i _ =>
        hd.fourth (hw k i) hn (hr k h) (ht k h i)
      _ = (Fintype.card (B k):ℝ) * D := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hs k h) hd'
  rw [eq]
  apply (measureReal_biUnion_finset_le _ row).trans
  apply (Finset.sum_le_sum hr').trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hl : ((L+1:ℕ):ℝ) ≤ n)
    (by positivity : 0 ≤ (n:ℝ) * D)).trans
  dsimp [D]
  apply le_of_eq
  field_simp

theorem Draws.eventual_estimates [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hd : Draws P μ Z) (hw : ∀ k, ∀ i : B k, Part (u k i))
    {depth : ℕ → ℕ} {tol : ℕ → ℕ → ℝ}
    (hg : ∀ᶠ n in atTop, depth n < n ∧ (∀ k ≤ depth n, Fintype.card (B k) ≤ n) ∧
      (∀ k ≤ depth n, tol n k ∈ Icc (0:ℝ) 1) ∧
      (∀ k ≤ depth n, ∀ i : B k, 4 * log n ≤
        (n:ℝ) * (tol n k/2)^2 * ∫ x, u k i x ∂μ)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      estimates μ u (fun i : Fin n => Z i.val ω) (tol n) (depth n) := by
  let S := fun n => {ω | ¬ estimates μ u (fun i : Fin n => Z i.val ω) (tol n) (depth n)}
  have h : ∀ᶠ n in atTop, P.real (S n) ≤ 2 * (1 / (n:ℝ)^2) := by
    filter_upwards [hg] with n hn
    obtain ⟨hl,hs,hr,ht⟩ := hn
    exact hd.simultaneous hw (Nat.zero_le _ |>.trans_lt hl) hl hs hr ht
  simpa [S] using almost_every_tail h

#print axioms Draws.simultaneous
#print axioms Draws.eventual_estimates

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {n k L d : ℕ} {p A β : ℝ}

def mesh (k : ℕ) := (1/2:ℝ)^k

def window (d : ℕ) (A : ℝ) (n L : ℕ) : Prop :=
  mesh (L+1)^d < A * (log n / n) ∧ A * (log n / n) ≤ mesh L ^ d

def slack (β : ℝ) (L k : ℕ) := β ^ (L-k) / 4

theorem mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity

theorem mesh_succ (k : ℕ) : mesh (k+1) = mesh k / 2 := by
  rw [mesh,mesh,pow_succ]; ring

theorem mesh_volume (k d : ℕ) : mesh k ^ d = ((1/2:ℝ)^d)^k := by
  unfold mesh
  rw [← pow_mul,← pow_mul,mul_comm]

theorem slack_bounds (hb : β ∈ Icc (0:ℝ) 1) (L k : ℕ) :
    slack β L k ∈ Icc (0:ℝ) (1/4) :=
  ⟨div_nonneg (pow_nonneg hb.1 _) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_one₀ hb.1 hb.2) (by norm_num)⟩

theorem depth_exists (hd : 0 < d) (ha : 0 < A) :
    ∃ depth : ℕ → ℕ, ∀ᶠ n in atTop, window d A n (depth n) := by
  have hl : Tendsto (fun n : ℕ => A * (log n / n)) atTop (𝓝 0) := by
    have hu := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Function.comp_def] using hu.const_mul A
  have hh : ∀ᶠ n in atTop, ∃ L, window d A n L := by
    filter_upwards [eventually_gt_atTop (1:ℕ),hl.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
    have hp : 0 < A * (log n / n) :=
      mul_pos ha (div_pos (log_pos (Nat.one_lt_cast.mpr hn)) (by positivity))
    obtain ⟨k,h1,h2⟩ := exists_nat_pow_near_of_lt_one hp hn'.le
      (show 0 < (1/2:ℝ)^d by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) hd.ne')
    exact ⟨k,by rw [window,mesh_volume,mesh_volume]; exact ⟨h1,h2⟩⟩
  let F := fun n => if h : ∃ L, window d A n L then h.choose else 0
  refine ⟨F,?_⟩
  filter_upwards [hh] with n hn
  simpa [F,hn] using hn.choose_spec

theorem window.power_bound (h : window d A n L) (hd : 0 < d)
    (hn : 0 < n) (ha : 1 ≤ A) (hl : 1 ≤ log n) : (2:ℝ)^L ≤ (n:ℝ) := by
  have hl' : 1/(n:ℝ) ≤ mesh L := by
    apply le_trans _ (pow_le_of_le_one (mesh_pos L).le
      (pow_le_one₀ (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)) hd.ne')
    apply le_trans _ h.2
    exact (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ (n:ℝ))).trans
      (le_mul_of_one_le_left (div_nonneg (zero_le_one.trans hl) (by positivity)) ha)
  rw [mesh,one_div,one_div,inv_pow] at hl'
  have hh : (2:ℝ)^L ≤ (n:ℝ) := (inv_le_inv₀ (by positivity) (by positivity)).mp hl'
  exact hh

theorem window.short (h : window d A n L) (hd : 0 < d)
    (hn : 0 < n) (ha : 1 ≤ A) (hl : 1 ≤ log n) : L < n := by
  have hh := h.power_bound hd hn ha hl
  exact (Nat.lt_two_pow_self (n:=L)).trans_le (by exact_mod_cast hh)

#print axioms mesh_pos
#print axioms mesh_succ
#print axioms mesh_volume
#print axioms slack_bounds
#print axioms depth_exists
#print axioms window.power_bound
#print axioms window.short

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {n k L d : ℕ} {p A β : ℝ}

theorem mesh_to_slack (hβ : (1/2:ℝ)^d ≤ β^2) (hk : k ≤ L) :
    mesh L ^ d ≤ (β^(L-k))^2 * mesh k ^ d := by
  rw [mesh_volume,mesh_volume,pow_right_comm β (L-k) 2]
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hβ (L-k))
    (show 0 ≤ ((1/2:ℝ)^d)^k by positivity)
  rwa [← pow_add,Nat.sub_add_cancel hk] at h

theorem window.scale (h : window d A n L) (hn : 0 < n)
    (hβ : (1/2:ℝ)^d ≤ β^2) (hk : k ≤ L) (hp : 0 < p)
    (ha : 256 ≤ A*p) (hl : 1 ≤ log n) {m : ℝ} (hm : p * mesh k ^ d ≤ m) :
    4 * log n ≤ (n:ℝ) * (slack β L k/2)^2 * m := by
  have hx : (0:ℝ) < n := by positivity
  have hw := h.2.trans (mesh_to_slack hβ hk)
  rw [← mul_div_assoc,(div_le_iff₀ hx)] at hw
  have hw' := mul_le_mul_of_nonneg_right hw hp.le
  have ht := mul_le_mul_of_nonneg_right ha (show 0 ≤ log n from zero_le_one.trans hl)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (n:ℝ) * (slack β L k/2)^2 by positivity))
  unfold slack
  linarith only [hw',ht]

theorem size_from_precision {ι : Type*} [Fintype ι] {m : ι → ℝ} {r : ℝ}
    (ht : ∀ i, 4 * log n ≤ (n:ℝ) * (r/2)^2 * m i)
    (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = 1) (hr : r ∈ Icc (0:ℝ) 1)
    (hl : 1 ≤ log n) : Fintype.card ι ≤ n := by
  have hx : (r/2)^2 ≤ 1 := pow_le_one₀ (by linarith [hr.1]) (by linarith [hr.2])
  have h (i : ι) : (1:ℝ) ≤ n * m i := by
    have h' := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) hx) (hm i)
    exact le_trans (by linarith : 1 ≤ 4 * log n) ((ht i).trans h')
  have h' := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum,hs,mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h'
  exact_mod_cast h'

#print axioms mesh_to_slack
#print axioms window.scale
#print axioms size_from_precision

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {n k L d : ℕ} {p A β : ℝ}

/-- Sum the distances paid when redistributing mass from level to level. -/
def travel (β : ℝ) (L : ℕ) :=
  ∑ k ∈ Finset.range L, mesh k * slack β L (k+1)

theorem travel_succ (β : ℝ) (L : ℕ) :
    travel β (L+1) = β * travel β L + mesh L / 4 := by
  rw [travel,travel,Finset.sum_range_succ,Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [slack,slack,show L + 1 - (i + 1) = (L - (i+1)) + 1 by omega,pow_succ]
    ring
  rw [slack,Nat.sub_self,pow_zero]
  ring

theorem travel_contracts (L : ℕ) : travel (2/5) L ≤ 5/2 * mesh L := by
  induction L with
  | zero => norm_num [travel,mesh]
  | succ k ih =>
    rw [travel_succ,mesh_succ]
    linarith

theorem travel_equal (L : ℕ) : travel (1/2) L = L * mesh L / 2 := by
  induction L with
  | zero => simp [travel]
  | succ k ih =>
    rw [travel_succ,mesh_succ,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem window.upper (h : window d A n L) (hd : 0 < d) (ha : 0 < A)
    (hn : 1 < n) :
    mesh L ≤ (2*A^(d:ℝ)⁻¹) * (log n / n)^(d:ℝ)⁻¹ := by
  have hp : 0 < log n / n := div_pos (log_pos (Nat.one_lt_cast.mpr hn)) (by positivity)
  have h' : mesh (L+1) ≤ (A * (log n / n))^(d:ℝ)⁻¹ := by
    rw [← pow_le_pow_iff_left₀ (mesh_pos _).le (by positivity) hd.ne',
      rpow_inv_natCast_pow (by positivity) hd.ne']
    exact h.1.le
  rw [mesh_succ,mul_rpow ha.le hp.le] at h'
  linarith

theorem window.log_count (h : window d A n L) (hd : 0 < d) (ha : 1 ≤ A)
    (hn : 0 < n) (hl : 1 ≤ log n) :
    (L:ℝ) ≤ log n / log 2 := by
  have hh := h.power_bound hd hn ha hl
  have he := Real.log_le_log (by positivity : (0:ℝ)<2^L) hh
  rw [log_pow] at he
  exact (le_div_iff₀ (log_pos (by norm_num))).mpr he

#print axioms travel_succ
#print axioms travel_contracts
#print axioms travel_equal
#print axioms window.upper
#print axioms window.log_count

end NonLocalLib.Kernel.MassAssignment

namespace NonLocalLib.Kernel.MassAssignment
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real ProbabilityTheory
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} {P : Measure X} {Z : ℕ → X → E}
    {B : ℕ → Type*} [∀ k, Fintype (B k)] {u : ∀ k, B k → E → ℝ}
    {r : ℕ → ℝ} {L n : ℕ}

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

/-- The same event controls the whole hierarchy. No independence between
cells or levels is assumed, and overlapping weights are allowed. -/
theorem Draws.all_scales (h : Draws P μ Z) (hw : ∀ k, ∀ i : B k, Part (u k i))
    (hs : ∀ k, (∑ i, ∫ x, u k i x ∂μ) = 1)
    {d : ℕ} {p A β : ℝ} {depth : ℕ → ℕ}
    (hd : 0 < d) (hp : 0 < p) (ha : 1 ≤ A) (hap : 256 ≤ A * p)
    (hb : β ∈ Icc (0:ℝ) 1) (hβ : (1/2:ℝ)^d ≤ β^2)
    (hm : ∀ k, ∀ i : B k, p * mesh k ^ d ≤ ∫ x, u k i x ∂μ)
    (ht : ∀ᶠ n in atTop, window d A n (depth n)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      estimates μ u (fun i : Fin n => Z i.val ω) (slack β (depth n)) (depth n) := by
  refine h.eventual_estimates hw ?_
  have hl : ∀ᶠ n : ℕ in atTop, 1 ≤ log n :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [ht,hl,eventually_gt_atTop (0:ℕ)] with n hv hn hn'
  have hs' (k : ℕ) : slack β (depth n) k ∈ Icc (0:ℝ) 1 :=
    ⟨(slack_bounds hb _ _).1,(slack_bounds hb _ _).2.trans (by norm_num)⟩
  have he := fun k (hk : k ≤ depth n) (i : B k) =>
    hv.scale hn' hβ hk hp hap hn (hm k i)
  exact ⟨hv.short hd hn' ha hn,fun k hk =>
    size_from_precision (he k hk) (fun i => integral_nonneg (hw k i).lower) (hs k) (hs' k) hn,
    fun k _ => hs' k,he⟩

#print axioms Draws.all_scales

end NonLocalLib.Kernel.MassAssignment
