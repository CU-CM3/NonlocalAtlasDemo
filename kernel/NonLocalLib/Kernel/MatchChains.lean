module

public import NonLocalLib.Kernel.MatchEncoding
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform deviations over closed planar walks
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real
variable {ξ : ℝ} {δ : Vertex → ℝ} {q : ℕ}

def score (m : ℕ) (δ f : Vertex → ℝ) := ∑ z ∈ board m, f z * δ z

def toll (r : ℝ) (w : Code (2*n)) (v : Code n) :=
  price w + price v + 20 * r^2

def link (m n : ℕ) (p r ξ : ℝ) (δ : Vertex → ℝ) :=
  ∀ w ∈ book m (2*n), ∀ v ∈ book m n,
    let f := test p r w
    let g := test (2*p) r v
    |score m δ f - score m δ g| ≤
      (ξ/300) * (changeCost m f g/(p*r) + (p/r^2)*toll r w v)

def links (m : ℕ) (r ξ : ℝ) (δ : Vertex → ℝ) :=
  ∀ n ∈ Finset.range (8*m^2+1), ∀ j ∈ Finset.range (8*m^2+1),
    1 ≤ j → link m n j r ξ δ

def stepCharge (n : ℕ) (p r : ℝ) (u : ℕ → Vertex) :=
  p + n + n*p/r^2 + (rough u (2*n) + rough (evenPath u) n)/p

theorem toll_bound (u : ℕ → Vertex) (n : ℕ) (hp : 0 < p) (hr : 1 ≤ r) :
    toll r (encode (reduce p r ∘ u) (2*n)) (encode (reduce (2*p) r ∘ evenPath u) n)
      ≤ 240*n + 2*r^2/p^2*(rough u (2*n) + rough (evenPath u) n) + 20*r^2 := by
  have hu := price_bound hp hr u (2*n)
  have hv := price_bound (mul_pos (by norm_num) hp : 0 < 2*p) hr (evenPath u) n
  have hh := mul_nonneg (by positivity : 0 ≤ r^2/p^2) (rough_nonneg (evenPath u) n)
  rw [show 2*r^2/(2*p)^2 = (1/2)*(r^2/p^2) by field_simp] at hv
  push_cast at hu
  unfold toll
  simp only [div_eq_mul_inv] at hu hv hh ⊢
  linarith

theorem link_cost {n : ℕ} {F G : Vertex → ℝ} {t : ℝ}
    (hp : 0 < p) (hr : 1 ≤ r)
    (ha : changeCost m F G ≤ n*(50*p*p/r + 26*p) + r*rough u (2*n))
    (ht : t ≤ 240*n + 2*r^2/p^2*(rough u (2*n) + rough (evenPath u) n) + 20*r^2) :
    changeCost m F G/(p*r) + (p/r^2)*t ≤ 300*stepCharge n p r u := by
  have hr' : 0 < r := by linarith
  have ha' := div_le_div_of_nonneg_right ha (by positivity : 0 ≤ p*r)
  have ht' := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ p/r^2)
  refine (add_le_add ha' ht').trans ?_
  have hh : rough u (2*n) / p ≤ (rough u (2*n) + rough (evenPath u) n)/p :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (rough_nonneg _ _)) hp.le
  have he : ((n:ℝ)*(50*p*p/r+26*p)+r*rough u (2*n))/(p*r) =
      50*(n*p/r^2)+26*((n:ℝ)/r)+rough u (2*n)/p := by field_simp
  have hf : (p/r^2)*(240*(n:ℝ)+2*r^2/p^2*(rough u (2*n)+rough (evenPath u) n)+20*r^2) =
      240*(n*p/r^2)+2*((rough u (2*n)+rough (evenPath u) n)/p)+20*p := by field_simp
  rw [he,hf,stepCharge]
  have hg : 0 ≤ rough u (2*n) / p := div_nonneg (rough_nonneg _ _) hp.le
  linarith [div_le_self (Nat.cast_nonneg (α:=ℝ) n) hr,
    show 0 ≤ (n:ℝ)*p/r^2 by positivity,Nat.cast_nonneg (α:=ℝ) n]

theorem Loop.local_cost (h : Loop m (2*n) p u) (hp : 0 < p) (hr : 1 ≤ r)
    (hx : 0 ≤ ξ) (he : link m n p r ξ δ) :
    |score m δ (approx u (2*n) p r) - score m δ (approx (evenPath u) n (2*p) r)| ≤
      ξ * stepCharge n p r u := by
  have hi := he _ (h.in_book hp hr) _ (h.even.in_book (by positivity) hr)
  dsimp only at hi
  rw [test_at,test_at] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left
    (link_cost hp hr (h.area_step hp hr) (toll_bound _ _ hp hr))
      (by positivity : 0 ≤ ξ/300)).trans_eq (by ring))

#print axioms toll_bound
#print axioms link_cost
#print axioms Loop.local_cost

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real
variable {ξ : ℝ} {δ : Vertex → ℝ} {q : ℕ}

def credit (u : ℕ → Vertex) (n q : ℕ) (p r : ℝ) :=
  2*(n:ℝ) + 2*((n:ℝ)-1)*p + n*p*q/r^2 +
    (110*energy u n-12*rough u n)/p

theorem Loop.saving (h : Loop m (2*n) p u) :
    rough u (2*n) + rough (evenPath u) n +
      (110*energy (evenPath u) n - 12*rough (evenPath u) n)/2 ≤
        110*energy u (2*n) - 12*rough u (2*n) := by
  linarith [h.rough_step,rough_nonneg (evenPath u) n,bend_nonneg u n,energy_step u n]

theorem Loop.fund (h : Loop m (2*n) p u) (hp : 0 < p) (q : ℕ) (r : ℝ) :
    stepCharge n p r u + credit (evenPath u) n q (2*p) r ≤ credit u (2*n) (q+1) p r := by
  have hv := div_le_div_of_nonneg_right h.saving hp.le
  unfold stepCharge credit
  push_cast
  have hx : 0 ≤ (n:ℝ)*p/r^2 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at hv hx ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem Loop.wind_zero (h : Loop m 1 p u) (z : Vertex) : approx u 1 p r z = 0 := by
  have hz : rounded p r u 1 = rounded p r u 0 := by
    unfold rounded
    rw [h.ends 1 le_rfl]
  simp only [approx,wind,sum_range_one,hz,scan_same]
  norm_num [clamp]

theorem Loop.chain (hr : 1 ≤ r) (hx : 0 ≤ ξ) (hh : links m r ξ δ)
    (h : Loop m (2^q) (k:ℝ) u) (hk : 1 ≤ k) (hs : k*2^q ≤ 8*m^2) :
    |score m δ (approx u (2^q) k r)| ≤ ξ * credit u (2^q) q k r := by
  induction q generalizing k u with
  | zero =>
    rw [pow_zero] at h ⊢
    have he : score m δ (approx u 1 k r) = 0 := by simp [score, h.wind_zero]
    rw [he,abs_zero]
    apply mul_nonneg hx
    simp only [credit,h.one,Nat.cast_one,Nat.cast_zero]
    have hg := energy_nonneg u 1
    simp
    positivity
  | succ q ih =>
    rw [pow_succ'] at h hs ⊢
    have hn : 0 < 2^q := pow_pos (by decide) _
    have h1 : k ≤ 8*m^2 :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*2^q)).trans hs
    have h2 : 2^q ≤ 8*m^2 := le_trans (by omega : 2^q ≤ 2*2^q)
      ((Nat.le_mul_of_pos_left _ hk).trans hs)
    have h3 : (2*k)*2^q ≤ 8*m^2 := by
      rw [mul_comm 2 k,mul_assoc]; exact hs
    have ht := h.even
    rw [show 2*(k:ℝ) = ↑(2*k:ℕ) by push_cast; rfl] at ht
    have hq := ih ht (by omega) h3
    push_cast at hq
    have hp : (0:ℝ) < k := by positivity
    have hu := h.local_cost hp hr hx (hh (2^q) (mem_range.mpr (by omega))
      k (mem_range.mpr (by omega)) hk)
    have ha := (abs_add_le _ _).trans (add_le_add hu hq)
    rw [sub_add_cancel,← mul_add] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (h.fund hp q r) hx)

theorem Loop.final_bound (hr : 1 ≤ r) (hx : 0 ≤ ξ) (hh : links m r ξ δ)
    (h : Loop m (2^q) 1 u) (hs : 2^q ≤ 8*m^2) (hq : (q:ℝ) ≤ 30*r^2) :
    |score m δ (fun z => clamp (wind u (2^q) z))| ≤ ξ * (254*(2:ℝ)^q) := by
  have hu := Loop.chain (k:=1) (u:=u) (q:=q) hr hx hh (by simpa using h) (by simp) (by simpa using hs)
  rw [Nat.cast_one] at hu
  unfold approx at hu
  rw [rounded_end u hr] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hx)
  have he := energy_bound (n:=2^q) (fun i _ => h.step i)
  have ht : 0 < r := by linarith
  have hl : (2:ℝ)^q*1*q/r^2 ≤ 30 * (2:ℝ)^q := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (2:ℝ)^q)]
  unfold credit
  push_cast at he ⊢
  linarith [rough_nonneg u (2^q)]

#print axioms Loop.saving
#print axioms Loop.fund
#print axioms Loop.wind_zero
#print axioms Loop.chain
#print axioms Loop.final_bound

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {N m n : ℕ} {B ξ r t p d : ℝ} {g : Vertex → E → ℝ}

theorem exp_markov (h : Draws P μ Z) {f : E → ℝ} (hf : Part f)
    (hn : 0 < N) (ht : |t| ≤ 1) (d : ℝ) :
    P.real {ω | d + t^2 * N * (∫ x, f x ∂μ) ≤
        t * N * (reading f Z N ω - ∫ x, f x ∂μ)} ≤ exp (-d) := by
  let a := d + N*((t+t^2)*(∫ x, f x ∂μ))
  let S := {ω | d + t^2 * N * (∫ x, f x ∂μ) ≤
    t * N * (reading f Z N ω - ∫ x, f x ∂μ)}
  let F := fun ω => exp (t*N*reading f Z N ω)
  have hi : Integrable F P := (h.reading_part hf N).exp_integrable _
  have hp : 0 ≤ᵐ[P] F := Eventually.of_forall fun _ => (exp_pos _).le
  have he := mul_meas_ge_le_integral_of_nonneg hp hi (exp a)
  have hm : P.real S ≤ P.real {ω | exp a ≤ F ω} := by
    refine measureReal_mono ?_
    intro ω hω
    simp only [S,Set.mem_ofPred_eq] at hω
    exact exp_le_exp.mpr (by unfold a;linarith)
  apply le_of_mul_le_mul_left _ (exp_pos a)
  refine (mul_le_mul_of_nonneg_left hm (exp_pos a).le).trans
    (he.trans ((h.pressure hf ht hn).trans ?_))
  rw [← exp_add]
  apply le_of_eq
  congr 1
  unfold a;ring

theorem tilted_abs (h : Draws P μ Z) {f : E → ℝ} (hf : Part f)
    (hn : 0 < N) (ht : 0 < t) (ht' : t ≤ 1) (d : ℝ) :
    P.real {ω | ¬ |reading f Z N ω - ∫ x, f x ∂μ| ≤
      t * (∫ x, f x ∂μ) + d / (N*t)} ≤ 2 * exp (-d) := by
  let a := ∫ x, f x ∂μ
  let S (s : ℝ) := {ω | d + s^2 * N * a ≤ s * N * (reading f Z N ω - a)}
  have hu : {ω | ¬ |reading f Z N ω - a| ≤ t*a + d/(N*t)} ⊆ S t ∪ S (-t) := by
    intro ω hω
    rw [Set.mem_ofPred_eq,not_le,lt_abs] at hω
    have hp : 0 < (N:ℝ)*t := by positivity
    rcases hω with h1|h1
    · apply Or.inl
      simp only [S,Set.mem_ofPred_eq]
      linarith [(div_lt_iff₀ hp).mp (show d/(N*t) < _ from lt_sub_left_of_add_lt h1)]
    apply Or.inr
    simp only [S,Set.mem_ofPred_eq]
    linarith [(div_lt_iff₀ hp).mp (show d/(N*t) < _ from lt_sub_left_of_add_lt h1)]
  rw [two_mul]
  refine (measureReal_mono hu).trans ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · exact exp_markov h hf hn (t:=t) (by rwa [abs_of_pos ht]) d
  · exact exp_markov h hf hn (t:=-t) (by rwa [abs_neg,abs_of_pos ht]) d

#print axioms exp_markov
#print axioms tilted_abs

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {N m n : ℕ} {B ξ r t p d : ℝ} {g : Vertex → E → ℝ}

structure CellLaw (μ : Measure E) (g : Vertex → E → ℝ) (m : ℕ) (B : ℝ) : Prop where
  part : ∀ z ∈ board m, Part (g z)
  total : ∀ x, ∑ z ∈ board m, g z x ≤ 1
  mass : ∀ z ∈ board m, (∫ x, g z x ∂μ) ≤ B

def deviation {ι : Type*} [Fintype ι] (μ : Measure E) (g : Vertex → E → ℝ)
    (Y : ι → E) (z : Vertex) := sampleMean Y (g z) - ∫ x, g z x ∂μ

def assess (m : ℕ) (g : Vertex → E → ℝ) (f : Vertex → ℝ) (x : E) :=
  ∑ z ∈ board m, f z * g z x

omit [IsProbabilityMeasure μ] in
theorem CellLaw.assess_part (h : CellLaw μ g m B) {f : Vertex → ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : Part (assess m g f) := by
  constructor
  · exact Finset.measurable_fun_sum _ (fun z hz => measurable_const.mul (h.part z hz).measurable)
  · exact fun x => Finset.sum_nonneg fun z hz => mul_nonneg (hf z).1 ((h.part z hz).lower x)
  intro x
  exact (Finset.sum_le_sum (fun z hz => mul_le_of_le_one_left
    ((h.part z hz).lower x) (hf z).2)).trans (h.total x)

theorem CellLaw.integrate (h : CellLaw μ g m B) (f : Vertex → ℝ) :
    (∫ x, assess m g f x ∂μ) = ∑ z ∈ board m, f z * (∫ x, g z x ∂μ) := by
  unfold assess
  rw [integral_finsetSum _ (fun z hz => (h.part z hz).integrable.const_mul _)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

omit [MeasurableSpace X] in
theorem CellLaw.score_read (h : CellLaw μ g m B) (Z : ℕ → X → E)
    (N : ℕ) (ω : X) (f : Vertex → ℝ) :
    score m (deviation μ g (fun i : Fin N => Z i.val ω)) f =
      reading (assess m g f) Z N ω - ∫ x, assess m g f x ∂μ := by
  rw [h.integrate]
  simp only [score,deviation,sampleMean,reading,assess,mul_sub,Finset.sum_sub_distrib]
  congr 1
  simp_rw [← mul_div_assoc,Finset.mul_sum]
  rw [← Finset.sum_div,Finset.sum_comm]

def halfDiff (f q : Vertex → ℝ) (z : Vertex) := max 0 (f z - q z) / 2

theorem halfDiff_good {f q : Vertex → ℝ} (hf : ∀ z, |f z| ≤ 1)
    (hq : ∀ z, |q z| ≤ 1) (z : Vertex) : 0 ≤ halfDiff f q z ∧ halfDiff f q z ≤ 1 := by
  unfold halfDiff
  obtain ⟨_,h1⟩ := abs_le.mp (hf z)
  obtain ⟨h2,_⟩ := abs_le.mp (hq z)
  rw [max_def];split <;> constructor <;> linarith

theorem CellLaw.half_mass (h : CellLaw μ g m B) (f q : Vertex → ℝ) :
    (∫ x, assess m g (halfDiff f q) x ∂μ) ≤ B * changeCost m f q := by
  rw [h.integrate,changeCost,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  rw [mul_comm B]
  have he : 0 ≤ ∫ x, g z x ∂μ := integral_nonneg (h.part z hz).lower
  have hl : halfDiff f q z ≤ |f z - q z| := by
    unfold halfDiff
    rw [max_def];split <;> linarith [abs_nonneg (f z-q z),le_abs_self (f z-q z)]
  exact mul_le_mul hl (h.mass _ hz) he (abs_nonneg _)

theorem two_scores (m : ℕ) (δ f q : Vertex → ℝ) :
    score m δ f - score m δ q =
      2 * (score m δ (halfDiff f q) - score m δ (halfDiff q f)) := by
  simp only [score,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : 2*(halfDiff f q z - halfDiff q f z) = f z-q z := by
    unfold halfDiff; rw [max_def,max_def]
    split_ifs <;> linarith
  rw [← sub_mul,← sub_mul,← mul_assoc,he]

#print axioms CellLaw.assess_part
#print axioms CellLaw.integrate
#print axioms CellLaw.score_read
#print axioms halfDiff_good
#print axioms CellLaw.half_mass
#print axioms two_scores

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {N m n : ℕ} {B ξ r t p d : ℝ} {g : Vertex → E → ℝ}

def sampleDelta (μ : Measure E) (g : Vertex → E → ℝ) (Z : ℕ → X → E)
    (N : ℕ) (ω : X) := deviation μ g (fun i : Fin N => Z i.val ω)

theorem CellLaw.increment (hd : Draws P μ Z) (h : CellLaw μ g m B)
    (hn : 0 < N) (ht : 0 < t) (ht' : t ≤ 1) (d : ℝ)
    (f q : Vertex → ℝ) (hf : ∀ z, |f z| ≤ 1) (hq : ∀ z, |q z| ≤ 1) :
    P.real {ω | ¬ |score m (sampleDelta μ g Z N ω) f -
        score m (sampleDelta μ g Z N ω) q| ≤
        4 * (t*(B * changeCost m f q)+d/(N*t))} ≤ 4 * exp (-d) := by
  let S := fun u v => {ω | ¬ |reading (assess m g (halfDiff u v)) Z N ω -
      ∫ x, assess m g (halfDiff u v) x ∂μ| ≤
      t*(∫ x, assess m g (halfDiff u v) x ∂μ)+d/(N*t)}
  have he (u v) (hu : ∀ z, |u z| ≤ 1) (hv : ∀ z, |v z| ≤ 1) :
      P.real (S u v) ≤ 2 * exp (-d) :=
    tilted_abs (t:=t) (N:=N) (f:=assess m g (halfDiff u v)) hd
      (h.assess_part (f:=halfDiff u v) (halfDiff_good (f:=u) (q:=v) hu hv)) hn ht ht' d
  refine le_trans (measureReal_mono (s₂:=S f q ∪ S q f) ?_) ?_
  · intro ω hω
    by_contra hh
    have h1 : ω ∉ S f q := fun hn' => hh (Or.inl hn')
    have h2 : ω ∉ S q f := fun hn' => hh (Or.inr hn')
    simp only [S,Set.mem_ofPred_eq,not_not] at h1 h2
    apply hω
    rw [two_scores,sampleDelta,h.score_read,h.score_read,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h4 := mul_le_mul_of_nonneg_left (h.half_mass f q) ht.le
    have h5 := mul_le_mul_of_nonneg_left (h.half_mass q f) ht.le
    rw [changeCost.rev m q f] at h5
    exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
      (by linarith)
  exact (measureReal_union_le _ _).trans (by linarith [he f q hf hq,he q f hq hf])

variable {α : ℝ}

structure Tuning (N : ℕ) (r B ξ α : ℝ) : Prop where
  large : 1 ≤ r
  positive : 0 < α
  small : α ≤ 1
  linear : 1200 * α * B ≤ ξ
  entropy : 1200 * r^3 ≤ ξ * N * α

theorem Tuning.link_cost (h : Tuning N r B ξ α) (hn : 0 < N) (hp : 1 ≤ p)
    {a : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    4 * (α/(p*r)*(B*a) + d/(N*(α/(p*r)))) ≤ ξ/300 * (a/(p*r)+p/r^2*d) := by
  have ht := h.positive
  have hr := zero_lt_one.trans_le h.large
  have hp' := zero_lt_one.trans_le hp
  rw [mul_add,mul_add (ξ/300)]
  apply add_le_add
  · have hl := mul_le_mul_of_nonneg_right h.linear ha
    field_simp
    linarith
  have he := mul_le_mul_of_nonneg_right h.entropy hd
  field_simp
  linarith

#print axioms CellLaw.increment
#print axioms Tuning.link_cost

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {N m n : ℕ} {B ξ r t p d : ℝ} {g : Vertex → E → ℝ}

theorem pair_union {I J : Type*} {s : Finset I} {v : Finset J} {S : Set X}
    (A : I → J → Set X) (f : I → ℝ) (h : J → ℝ) (D : ℝ)
    (hu : S ⊆ ⋃ i ∈ s, ⋃ j ∈ v, A i j)
    (hA : ∀ i ∈ s, ∀ j ∈ v, P.real (A i j) ≤ D * (f i * h j)) :
    P.real S ≤ D * ((∑ i ∈ s, f i) * (∑ j ∈ v, h j)) := by
  refine (measureReal_mono hu (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => (measureReal_biUnion_finset_le _ _).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (hA i hi)

theorem exponential_cutoff (hN : 10 ≤ N) (hm : m+1 ≤ N) (hr : log N ≤ r^2) :
    4*exp (-(20*r^2)) * ((m:ℝ)+1)^8 * (↑(8*m^2+1:ℕ):ℝ)^2 ≤ 2*(1/(N:ℝ)^2) := by
  have h1 : 10 ≤ (N:ℝ) := by exact_mod_cast hN
  have h2 : 1 ≤ (N:ℝ) := by linarith
  have h0 : 0 < (N:ℝ) := by linarith
  have hh : (m:ℝ)+1 ≤ N := by exact_mod_cast hm
  have hu : (↑(8*m^2+1:ℕ):ℝ) ≤ (N:ℝ)^3 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (N:ℝ)),sq_le_sq₀ (by positivity : 0 ≤ (m:ℝ))
      h0.le |>.mpr (by linarith : (m:ℝ) ≤ N)]
  have he : exp (-(20*r^2)) ≤ ((N:ℝ)^20)⁻¹ := by
    refine (exp_le_exp.mpr (by linarith : -(20*r^2) ≤ -(20*log N))).trans_eq ?_
    rw [exp_neg,show (20:ℝ) = ↑(20:ℕ) by norm_num,exp_natCast_mul,exp_log h0]
  have hm' := pow_le_pow_left₀ (by positivity) hh 8
  have hu' := pow_le_pow_left₀ (by positivity) hu 2
  calc
    _ ≤ 4*((N:ℝ)^20)⁻¹ * N^8 * (N^3)^2 := by gcongr
    _ = 4/(N:ℝ)^6 := by field_simp
    _ ≤ _ := by
      field_simp
      nlinarith [show 10^4 ≤ (N:ℝ)^4 from pow_le_pow_left₀ (by norm_num) h1 _]

#print axioms pair_union
#print axioms exponential_cutoff

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {N m n : ℕ} {B ξ r t p d : ℝ} {g : Vertex → E → ℝ}

variable {α : ℝ}

theorem CellLaw.one_pair (hd : Draws P μ Z) (h : CellLaw μ g m B)
    (hn : 0 < N) (ht : Tuning N r B ξ α) (hp : 1 ≤ p)
    (w : Code (2*n)) (v : Code n) :
    P.real {ω | ¬ |score m (sampleDelta μ g Z N ω) (test p r w) -
        score m (sampleDelta μ g Z N ω) (test (2*p) r v)| ≤ (ξ/300) *
      (changeCost m (test p r w) (test (2*p) r v)/(p*r) + (p/r^2)*toll r w v)} ≤
        4 * exp (-(20*r^2)) * (exp (-price w) * exp (-price v)) := by
  have ht' : 0 < α/(p*r) := div_pos ht.positive
    (mul_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le ht.large))
  have hu : α/(p*r) ≤ 1 := (div_le_self ht.positive.le (one_le_mul_of_one_le_of_one_le hp ht.large)).trans ht.small
  have hv := h.increment hd hn ht' hu (toll r w v) (test p r w) (test (2*p) r v)
    (test_le _ _ _) (test_le _ _ _)
  refine le_trans (measureReal_mono ?_) (hv.trans_eq ?_)
  · intro ω hω hw
    apply hω
    exact hw.trans (ht.link_cost hn hp (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (add_nonneg (add_nonneg (price_nonneg w) (price_nonneg v)) (by positivity)))
  rw [mul_assoc 4,← exp_add,← exp_add]
  unfold toll
  congr 2
  ring

theorem CellLaw.one_link (hd : Draws P μ Z) (h : CellLaw μ g m B)
    (hn : 0 < N) (ht : Tuning N r B ξ α) (hp : 1 ≤ p) (n : ℕ) :
    P.real {ω | ¬ link m n p r ξ (sampleDelta μ g Z N ω)} ≤
        4 * exp (-(20*r^2)) * ((m:ℝ)+1)^8 := by
  let A := fun (w : Code (2*n)) (v : Code n) => {ω | ¬ |score m (sampleDelta μ g Z N ω)
    (test p r w) - score m (sampleDelta μ g Z N ω) (test (2*p) r v)| ≤ (ξ/300) *
    (changeCost m (test p r w) (test (2*p) r v)/(p*r) + (p/r^2)*toll r w v)}
  let f := fun {k} (w : Code k) => exp (-price w)
  have hs : {ω | ¬ link m n p r ξ (sampleDelta μ g Z N ω)} ⊆
      ⋃ w ∈ book m (2*n), ⋃ v ∈ book m n, A w v := by
    intro ω hω
    by_contra hh
    exact hω (fun w hw v hv => by
      by_contra he
      exact hh (mem_iUnion₂.mpr ⟨w,hw,mem_iUnion₂.mpr ⟨v,hv,he⟩⟩))
  refine (pair_union A f f _ hs (fun w _ v _ => h.one_pair hd hn ht hp w v)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn' : 0 ≤ ∑ v ∈ book m n, f v := Finset.sum_nonneg fun _ _ => (exp_pos _).le
  exact (mul_le_mul (book_mass m (2*n)) (book_mass m n) hn' (by positivity)).trans_eq (by ring)

#print axioms CellLaw.one_pair
#print axioms CellLaw.one_link

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Real
open scoped Classical
variable {E X : Type*} [MeasurableSpace E] [MeasurableSpace X]
    {μ : Measure E} [IsProbabilityMeasure μ] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {N m n : ℕ} {B ξ r t p d : ℝ} {g : Vertex → E → ℝ}

variable {α : ℝ}

theorem CellLaw.all_links (hd : Draws P μ Z) (h : CellLaw μ g m B)
    (hN : 10 ≤ N) (ht : Tuning N r B ξ α) (hm : m + 1 ≤ N) (hr : log N ≤ r^2) :
    P.real {ω | ¬ links m r ξ (sampleDelta μ g Z N ω)} ≤ 2 * (1 / (N:ℝ)^2) := by
  let s := Finset.range (8*m^2+1)
  let A := fun n j : ℕ => {ω | ¬ (1 ≤ j → link m n j r ξ (sampleDelta μ g Z N ω))}
  let D := 4 * exp (-(20*r^2)) * ((m:ℝ)+1)^8
  have hs : {ω | ¬ links m r ξ (sampleDelta μ g Z N ω)} ⊆
      ⋃ n ∈ s, ⋃ j ∈ s, A n j := by
    intro ω hω
    by_contra hh
    exact hω fun n hn j hj => by
      by_contra he
      exact hh (mem_iUnion₂.mpr ⟨n,hn,mem_iUnion₂.mpr ⟨j,hj,he⟩⟩)
  have he (n : ℕ) (_ : n ∈ s) (j : ℕ) (_ : j ∈ s) : P.real (A n j) ≤ D*(1*1) := by
    rw [one_mul,mul_one]
    by_cases hj : 1 ≤ j
    · simpa only [A,hj,true_implies] using h.one_link hd (by omega) ht
        (by exact_mod_cast hj : 1 ≤ (j:ℝ)) n
    have hz : A n j = ∅ := by ext; simp [A,hj]
    rw [hz,measureReal_empty];unfold D;positivity
  refine (pair_union A (fun _ => 1) (fun _ => 1) D hs he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,← sq]
  unfold s
  rw [Finset.card_range]
  exact exponential_cutoff hN hm hr

theorem eventual_links (hd : Draws P μ Z) {g : ℕ → Vertex → E → ℝ}
    {m : ℕ → ℕ} {B ξ r : ℕ → ℝ}
    (he : ∀ᶠ N in atTop, CellLaw μ (g N) (m N) (B N) ∧
      (∃ α, Tuning N (r N) (B N) (ξ N) α) ∧ m N + 1 ≤ N ∧ log N ≤ r N^2) :
    ∀ᵐ ω ∂P, ∀ᶠ N in atTop, links (m N) (r N) (ξ N) (sampleDelta μ (g N) Z N ω) := by
  let S := fun N => {ω | ¬ links (m N) (r N) (ξ N) (sampleDelta μ (g N) Z N ω)}
  have hs : ∀ᶠ N : ℕ in atTop, P.real (S N) ≤ 2*(1/(N:ℝ)^2) := by
    filter_upwards [he,eventually_ge_atTop (10:ℕ)] with N hN h1
    obtain ⟨h,⟨_,ht⟩,hm,hr⟩ := hN
    exact h.all_links hd h1 ht hm hr
  simpa [S] using almost_every_tail hs

#print axioms CellLaw.all_links
#print axioms eventual_links

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real
variable {ξ : ℝ} {δ : Vertex → ℝ} {q : ℕ}

theorem pad_power (hn : 0 < n) : ∃ q : ℕ, n ≤ 2^q ∧ 2^q ≤ 2*n := by
  have hex : ∃ q : ℕ, n ≤ 2^q := ⟨n,Nat.lt_two_pow_self.le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  generalize hq : Nat.find hex = q
  cases q with
  | zero => simp; omega
  | succ q =>
    have hh := Nat.find_min hex (show q < Nat.find hex by omega)
    rw [pow_succ]; omega

theorem depth_control {N : ℕ} (hs : 2^q ≤ 8*m^2) (hm : m+1 ≤ N)
    (hl : log N ≤ r^2) (hr : 1 ≤ r) : (q:ℝ) ≤ 30*r^2 := by
  have hn : 0 < N := by omega
  have hu : (2:ℝ)^q ≤ 8*(N:ℝ)^2 := by
    have hh : 2^q ≤ 8*N^2 := hs.trans (Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_left (by omega) 2))
    exact_mod_cast hh
  have hp := log_le_log (by positivity) hu
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at hp
  have h2 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)
  norm_num at hp h2 h3
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) q)]

theorem Loop.pad (h : Loop m n p u) {N : ℕ} (hn : n ≤ N) :
    Loop m N p u := ⟨h.box,fun i hi => h.ends i (hn.trans hi),h.step⟩

theorem Loop.wind_pad (h : Loop m n p u) {N : ℕ} (hn : n ≤ N) :
    wind u n = wind u N := by
  funext z
  exact sum_subset (Finset.range_mono hn) fun i _ hi => by
    have hh := le_of_not_gt (fun hl => hi (mem_range.mpr hl))
    rw [h.ends i hh,h.ends (i+1) (by omega),scan_same]

def allLoops (m : ℕ) (k : ℝ) (δ : Vertex → ℝ) :=
  ∀ n : ℕ, n ≤ 4*m^2 → ∀ u, Loop m n 1 u → (∀ z, |wind u n z| ≤ 1) →
    |score m δ (wind u n)| ≤ k * n

theorem links.loop_control {N : ℕ} (hh : links m r ξ δ)
    (hx : 0 ≤ ξ) (hm : m+1 ≤ N) (hl : log N ≤ r^2) (hr : 1 ≤ r) :
    allLoops m (508*ξ) δ := by
  intro n hn u hu hsmall
  rcases n.eq_zero_or_pos with h|h
  · subst n; simp [score,wind]
  obtain ⟨q,h1,h2⟩ := pad_power h
  have hs : 2^q ≤ 8*m^2 := by omega
  have hv := (hu.pad h1).final_bound hr hx hh hs (depth_control hs hm hl hr)
  have he : (fun z => clamp (wind u (2^q) z)) = wind u n := by
    rw [← hu.wind_pad h1]
    exact funext fun z => clamp_eq (hsmall z)
  rw [he] at hv
  refine hv.trans ?_
  have h' : (2:ℝ)^q ≤ 2*n := by exact_mod_cast h2
  linarith [mul_le_mul_of_nonneg_left h' hx]

#print axioms pad_power
#print axioms depth_control
#print axioms Loop.pad
#print axioms Loop.wind_pad
#print axioms links.loop_control

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset

abbrev Arc := Vertex × Vertex

def pathSum (f : Arc → ℝ) (u : ℕ → Vertex) (n : ℕ) :=
  ∑ i ∈ Finset.range n, f (u i,u (i+1))

structure Trail (s : Finset Arc) (u : ℕ → Vertex) : Prop where
  edges : ∀ f, pathSum f u s.card = ∑ e ∈ s, f e

def balanced (s : Finset Arc) :=
  ∀ f : Vertex → ℝ, (∑ e ∈ s, (f e.2 - f e.1)) = 0

variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}

theorem Trail.used (h : Trail s u) (i : ℕ) (hi : i < s.card) :
    (u i,u (i+1)) ∈ s := by
  by_contra he
  let f := fun e : Arc => if e = (u i,u (i+1)) then (1:ℝ) else 0
  have h0 : ∑ e ∈ s, f e = 0 := by simp [f,he]
  have hp : 0 < pathSum f u s.card :=
    Finset.sum_pos' (fun _ _ => by unfold f;split <;> norm_num)
      ⟨i,mem_range.mpr hi,by simp [f]⟩
  rw [h.edges,h0] at hp
  exact lt_irrefl _ hp

theorem Trail.occurs (h : Trail s u) {e : Arc} (he : e ∈ s) :
    ∃ i < s.card, (u i,u (i+1)) = e := by
  by_contra! hh
  let f := fun q : Arc => if q = e then (1:ℝ) else 0
  have hz : pathSum f u s.card = 0 := by
    exact sum_eq_zero fun i hi => by simp [f,hh i (mem_range.mp hi)]
  rw [h.edges] at hz
  simp [f,he] at hz

theorem Trail.difference (h : Trail s u) (f : Vertex → ℝ) :
    ∑ e ∈ s, (f e.2 - f e.1) = f (u s.card) - f (u 0) := by
  rw [← h.edges]
  exact sum_range_sub (fun i => f (u i)) _

theorem Trail.cycle (h : Trail s u) (hc : u s.card = u 0) : balanced s := by
  intro f; rw [h.difference,hc,sub_self]

theorem balanced.remove (hg : balanced g) (hs : balanced s) (he : s ⊆ g) : balanced (g \ s) := by
  intro f
  have hh := Finset.sum_sdiff he (f:=fun e => f e.2 - f e.1)
  rw [hs f,hg f,add_zero] at hh
  exact hh

theorem split_sum (f : Arc → ℝ) (u : ℕ → Vertex) (n m : ℕ) :
    pathSum f u (n+m) = pathSum f u n + pathSum f (fun i => u (n+i)) m := by
  rw [pathSum,Finset.sum_range_add]
  simp [pathSum,Nat.add_assoc]

def paste (u : ℕ → Vertex) (n : ℕ) (v : ℕ → Vertex) (i : ℕ) :=
  if i < n then u i else v (i-n)

theorem paste_initial (he : u n = v 0) {i} (hi : i ≤ n) :
    paste u n v i = u i := by
  rcases eq_or_lt_of_le hi with h|h
  · subst i;simp [paste,he]
  simp [paste,h]

theorem paste_tail (u : ℕ → Vertex) (v : ℕ → Vertex) (n i : ℕ) :
    paste u n v (n+i) = v i := by simp [paste]

theorem paste_sum (he : u n = v 0) (m : ℕ) (f : Arc → ℝ) :
    pathSum f (paste u n v) (n+m) = pathSum f u n + pathSum f v m := by
  rw [split_sum]
  have hh : (fun i => paste u n v (n+i)) = v := funext fun i => paste_tail u v n i
  rw [hh]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hn := mem_range.mp hi
  rw [paste_initial he hn.le,paste_initial he hn]

#print axioms Trail.used
#print axioms Trail.occurs
#print axioms Trail.difference
#print axioms Trail.cycle
#print axioms balanced.remove
#print axioms split_sum
#print axioms paste_initial
#print axioms paste_tail
#print axioms paste_sum

end NonLocalLib.Kernel.MassAssignment.Plane
