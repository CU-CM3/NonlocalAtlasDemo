module

public import Mathlib.Data.Int.Interval
public import NonLocalLib.Kernel.MatchTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed crossing counts for lattice triangles
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset

abbrev Vertex := ℤ × ℤ

def columns (m : ℕ) := Finset.Ico (0:ℤ) m

def board (m : ℕ) := (columns m) ×ˢ (columns m)

def ht (a b : Vertex) (i : ℤ) : ℝ :=
  a.2 + ((i:ℝ)-a.1) * ((b.2:ℝ)-a.2) / ((b.1:ℝ)-a.1)

def below (h : ℝ) (j : ℤ) : ℝ := if (j:ℝ) < h then 1 else 0

def rightScan (a b z : Vertex) : ℝ :=
  if a.1 ≤ z.1 ∧ z.1 < b.1 then below (ht a b z.1) z.2 else 0

def scan (a b z : Vertex) : ℝ := rightScan a b z - rightScan b a z

def triangle (a b c z : Vertex) := scan a b z + scan b c z + scan c a z

def det (a b c : Vertex) : ℝ :=
  ((b.1:ℝ)-a.1)*((c.2:ℝ)-a.2) - ((c.1:ℝ)-a.1)*((b.2:ℝ)-a.2)

theorem reverse_scan (a b z : Vertex) : scan b a z = -scan a b z := by
  simp [scan]

theorem scan_same (a z : Vertex) : scan a a z = 0 := sub_self _

theorem spin (a b c z : Vertex) : triangle a b c z = triangle b c a z := by
  unfold triangle;ring

theorem flip (a b c z : Vertex) : triangle a b c z = -triangle b a c z := by
  unfold triangle
  rw [reverse_scan a b,reverse_scan c a,reverse_scan b c];ring

theorem spin_det (a b c : Vertex) : det a b c = det b c a := by
  unfold det;ring

theorem flip_det (a b c : Vertex) : det a b c = -det b a c := by
  unfold det;ring

variable {a b c : Vertex} {i j : ℤ} {m : ℕ}

theorem ascending (h : a.1 ≤ b.1) (z : Vertex) : scan a b z = rightScan a b z := by
  have hn : ¬ (b.1 ≤ z.1 ∧ z.1 < a.1) := by omega
  simp [scan,rightScan,hn]

theorem sorted (h : a.1 ≤ b.1) (h' : b.1 ≤ c.1) (z : Vertex) :
    triangle a b c z = rightScan a b z + rightScan b c z - rightScan a c z := by
  rw [triangle,reverse_scan a c,ascending h,ascending h',ascending (h.trans h')]
  ring

#print axioms reverse_scan
#print axioms scan_same
#print axioms spin
#print axioms flip
#print axioms spin_det
#print axioms flip_det
#print axioms ascending
#print axioms sorted

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}

theorem left_height (h : a.1 ≤ i) (h' : i < b.1) (hs : b.1 ≤ c.1) :
    ((c.1:ℝ)-a.1) * |ht a b i - ht a c i| ≤ |det a b c| := by
  have h1 : (a.1:ℝ) ≤ i := by exact_mod_cast h
  have h2 : (i:ℝ) < b.1 := by exact_mod_cast h'
  have h3 : (b.1:ℝ) ≤ c.1 := by exact_mod_cast hs
  have hp : 0 < (b.1:ℝ)-a.1 := by linarith
  have hp' : 0 < (c.1:ℝ)-a.1 := by linarith
  have hq : ((c.1:ℝ)-a.1) * (ht a b i - ht a c i) =
      (((i:ℝ)-a.1)/((b.1:ℝ)-a.1)) * (-det a b c) := by
    unfold ht det; field_simp;ring
  rw [← abs_of_pos hp',←abs_mul,hq,abs_mul,abs_neg,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr h1) hp.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr (by linarith))

theorem right_height (hs : a.1 ≤ b.1) (h : b.1 ≤ i) (h' : i < c.1) :
    ((c.1:ℝ)-a.1) * |ht b c i - ht a c i| ≤ |det a b c| := by
  have h1 : (b.1:ℝ) ≤ i := by exact_mod_cast h
  have h2 : (i:ℝ) < c.1 := by exact_mod_cast h'
  have h3 : (a.1:ℝ) ≤ b.1 := by exact_mod_cast hs
  have hp : 0 < (c.1:ℝ)-b.1 := by linarith
  have hp' : 0 < (c.1:ℝ)-a.1 := by linarith
  have hq : ((c.1:ℝ)-a.1) * (ht b c i - ht a c i) =
      (((c.1:ℝ)-i)/((c.1:ℝ)-b.1)) * (-det a b c) := by
    unfold ht det; field_simp;ring
  rw [← abs_of_pos hp',←abs_mul,hq,abs_mul,abs_neg,abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr h2.le) hp.le)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hp).mpr (by linarith))

#print axioms left_height
#print axioms right_height

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}

theorem count_range {u v : ℤ} (h : u ≤ v) (s : Finset ℤ)
    (f : ℤ → ℝ) (h0 : ∀ i, i ∉ Finset.Ico u v → f i = 0)
    (B : ℝ) (hb : 0 ≤ B) (hf : ∀ i, u ≤ i → i < v → f i ≤ B) :
    ∑ i ∈ s, f i ≤ ((v:ℝ)-u)*B := by
  have he (i : ℤ) : f i ≤ if i ∈ Finset.Ico u v then B else 0 := by
    split
    next h' => exact hf i (Finset.mem_Ico.mp h').1 (Finset.mem_Ico.mp h').2
    next h' => exact (h0 i h').le
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hb
  have hs : (s.filter (· ∈ Finset.Ico u v)) ⊆ Finset.Ico u v := fun _ hi => (mem_filter.mp hi).2
  have ht := Finset.card_le_card hs
  rw [Int.card_Ico] at ht
  rw [← Int.cast_sub,← Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  exact_mod_cast ht

theorem below_one (s : Finset ℤ) {u v : ℝ} (hv : u ≤ v) :
    ∑ j ∈ s, |below u j - below v j| ≤ |u-v|+1 := by
  have h0 (j : ℤ) (hj : j ∉ Finset.Ico ⌈u⌉ ⌈v⌉) :
      |below u j - below v j| = 0 := by
    rcases lt_or_ge (j:ℝ) u with h|h
    · simp [below,h,h.trans_le hv]
    have he : v ≤ (j:ℝ) := le_of_not_gt fun h' =>
      hj (mem_Ico.mpr ⟨Int.ceil_le.mpr h,Int.lt_ceil.mpr h'⟩)
    simp [below,not_lt.mpr h,not_lt.mpr he]
  refine (count_range (Int.ceil_mono hv) s _ h0 1 zero_le_one ?_).trans ?_
  · intro j _ _
    unfold below
    split <;> split <;> norm_num
  rw [abs_of_nonpos (sub_nonpos.mpr hv)]
  linarith [Int.ceil_lt_add_one v,Int.le_ceil u]

theorem below_delta (s : Finset ℤ) (u v : ℝ) :
    ∑ j ∈ s, |below u j - below v j| ≤ |u-v|+1 := by
  rcases le_total u v with h|h
  · exact below_one s h
  simpa only [abs_sub_comm v u,abs_sub_comm (below v _) (below u _)] using below_one s h

#print axioms count_range
#print axioms below_one
#print axioms below_delta

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}

theorem triangle_column (h : a.1 ≤ b.1) (h' : b.1 ≤ c.1)
    (hi : a.1 ≤ i) (hi' : i < c.1) (m : ℕ) :
    ((c.1:ℝ)-a.1) * (∑ j ∈ columns m, |triangle a b c (i,j)|) ≤
      |det a b c| + ((c.1:ℝ)-a.1) := by
  have hw : (0:ℝ) ≤ c.1-a.1 := sub_nonneg.mpr (by exact_mod_cast hi.trans hi'.le)
  rcases lt_or_ge i b.1 with h1|h1
  · have he (j : ℤ) : triangle a b c (i,j) =
        below (ht a b i) j - below (ht a c i) j := by
      simp [sorted h h',rightScan,hi,hi',h1,not_le.mpr h1]
    simp_rw [he]
    exact (mul_le_mul_of_nonneg_left (below_delta _ _ _) hw).trans
      (by linarith [left_height hi h1 h'])
  have he (j : ℤ) : triangle a b c (i,j) =
      below (ht b c i) j - below (ht a c i) j := by
    simp [sorted h h',rightScan,hi,hi',h1,not_lt.mpr h1]
  simp_rw [he]
  exact (mul_le_mul_of_nonneg_left (below_delta _ _ _) hw).trans
    (by linarith [right_height h h1 hi'])

theorem triangle_row_zero (h : a.1 ≤ b.1) (h' : b.1 ≤ c.1)
    (hi : i ∉ Finset.Ico a.1 c.1) (m : ℕ) :
    (∑ j ∈ columns m, |triangle a b c (i,j)|) = 0 := by
  have ha : ¬ (a.1 ≤ i ∧ i < c.1) := fun hh => hi (mem_Ico.mpr hh)
  have hb : ¬ (a.1 ≤ i ∧ i < b.1) := by omega
  have hc : ¬ (b.1 ≤ i ∧ i < c.1) := by omega
  apply sum_eq_zero
  intro j _
  simp only [sorted h h',rightScan,ite_eq_right ha,ite_eq_right hb,ite_eq_right hc]
  norm_num

theorem triangle_sorted (h : a.1 ≤ b.1) (h' : b.1 ≤ c.1) (m : ℕ) :
    ∑ z ∈ board m, |triangle a b c z| ≤ |det a b c| + ((c.1:ℝ)-a.1) := by
  rw [board,sum_product]
  let w := (c.1:ℝ)-a.1
  rcases eq_or_lt_of_le (h.trans h') with h0|h0
  · have he (i : ℤ) : i ∉ Finset.Ico a.1 c.1 := by simp [h0]
    rw [sum_eq_zero (fun i _ => triangle_row_zero h h' (he i) _),h0,sub_self,add_zero]
    exact abs_nonneg _
  have hw : 0 < w := sub_pos.mpr (by exact_mod_cast h0)
  have hd : 0 ≤ (|det a b c|+w)/w := by positivity
  exact (count_range h0.le _ _ (fun i hi => triangle_row_zero h h' hi m) _ hd
    (fun i hi hi' => (le_div_iff₀' hw).mpr (triangle_column h h' hi hi' m))).trans_eq
    (mul_div_cancel₀ _ hw.ne')

#print axioms triangle_column
#print axioms triangle_row_zero
#print axioms triangle_sorted

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}

def close (a b : Vertex) (p : ℝ) :=
  |(b.1:ℝ)-a.1| ≤ p ∧ |(b.2:ℝ)-a.2| ≤ p

variable {p r : ℝ}

theorem close.rev (h : close a b p) : close b a p := by
  simpa only [close,abs_sub_comm (a.1:ℝ) _,abs_sub_comm (a.2:ℝ) _] using h

theorem close.weaken (h : close a b p) (hp : p ≤ r) : close a b r :=
  ⟨h.1.trans hp,h.2.trans hp⟩

theorem close.combine (h : close a b p) (h' : close b c r) : close a c (p+r) := by
  have hs {x y z : ℝ} (hx : |y-x| ≤ p) (hy : |z-y| ≤ r) : |z-x| ≤ p+r :=
    (abs_sub_le z y x).trans (by linarith)
  exact ⟨hs h.1 h'.1,hs h.2 h'.2⟩

def fee (a b c : Vertex) (m : ℕ) := ∑ z ∈ board m, |triangle a b c z|

theorem fee_spin (a b c : Vertex) (m : ℕ) :
    fee a b c m - |det a b c| = fee b c a m - |det b c a| := by
  unfold fee
  simp_rw [spin a b c,spin_det a b c]

theorem fee_flip (a b c : Vertex) (m : ℕ) :
    fee a b c m - |det a b c| = fee b a c m - |det b a c| := by
  unfold fee
  simp_rw [flip a b c,flip_det a b c,abs_neg]

theorem fee_bound (a b c : Vertex) (m : ℕ) (hab : close a b p)
    (hbc : close b c p) (hac : close a c p) : fee a b c m ≤ |det a b c| + p := by
  have hs (u v w : Vertex) (hu : u.1 ≤ v.1) (hv : v.1 ≤ w.1) (hh : close u w p) :
      fee u v w m - |det u v w| ≤ p := by
    unfold fee
    linarith [triangle_sorted hu hv m,(abs_le.mp hh.1).2]
  rw [add_comm,← sub_le_iff_le_add]
  rcases le_total a.1 b.1 with h|h
  · rcases le_total b.1 c.1 with h'|h'
    · exact hs a b c h h' hac
    rcases le_total a.1 c.1 with he|he
    · rw [fee_flip,fee_spin]; exact hs a c b he h' hab
    rw [fee_spin,fee_spin b]; exact hs c a b he h hbc.rev
  rcases le_total a.1 c.1 with h'|h'
  · rw [fee_flip]; exact hs b a c h h' hbc
  rcases le_total b.1 c.1 with he|he
  · rw [fee_spin]; exact hs b c a he h' hab.rev
  rw [fee_spin,fee_flip];exact hs c b a he h hac.rev

theorem small_det {x y z t : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hx : |x| ≤ p) (hy : |y| ≤ p) (hz : |z| ≤ r) (ht : |t| ≤ r) :
    |x*t-z*y| ≤ 2*p*r := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hx ht (abs_nonneg _) hp,mul_le_mul hz hy (abs_nonneg _) hr]

theorem fee_near (m : ℕ) (hab : close a b p) (hac : close a c r)
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    fee a b c m ≤ 2*p*r + (p+r) := by
  exact (fee_bound a b c m (hab.weaken (le_add_of_nonneg_right hr)) (hab.rev.combine hac)
    (hac.weaken (le_add_of_nonneg_left hp))).trans
      (add_le_add_left (small_det hp hr hab.1 hab.2 hac.1 hac.2) _)

#print axioms close.rev
#print axioms close.weaken
#print axioms close.combine
#print axioms fee_spin
#print axioms fee_flip
#print axioms fee_bound
#print axioms small_det
#print axioms fee_near

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}

def wind (u : ℕ → Vertex) (n : ℕ) (z : Vertex) :=
  ∑ i ∈ Finset.range n, scan (u i) (u (i+1)) z

def changeCost (m : ℕ) (f g : Vertex → ℝ) :=
  ∑ z ∈ board m, |f z - g z|

theorem changeCost.rev (m : ℕ) (f g : Vertex → ℝ) : changeCost m f g = changeCost m g f := by
  unfold changeCost
  exact sum_congr rfl fun _ _ => abs_sub_comm _ _

theorem changeCost.chain (m : ℕ) (f g h : Vertex → ℝ) :
    changeCost m f h ≤ changeCost m f g + changeCost m g h := by
  unfold changeCost
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => abs_sub_le _ _ _

theorem changeCost.sum (m : ℕ) {f g : Vertex → ℝ}
    (d : ℕ → Vertex → ℝ) (he : ∀ z, f z - g z = ∑ i ∈ Finset.range n, d i z) :
    changeCost m f g ≤ ∑ i ∈ Finset.range n, ∑ z ∈ board m, |d i z| := by
  rw [Finset.sum_comm]
  exact sum_le_sum fun z _ => (congrArg abs (he z)).le.trans (abs_sum_le_sum_abs _ _)

theorem fee_reverse (a b c : Vertex) (m : ℕ) : fee a b c m = fee b a c m := by
  unfold fee; simp_rw [flip a b c,abs_neg]

theorem quadrilateral (a b c d z : Vertex) :
    triangle a b c z + triangle a c d z =
    scan a b z - scan d c z + (scan b c z - scan a d z) := by
  unfold triangle
  rw [reverse_scan a c,reverse_scan d c,reverse_scan a d];ring

theorem snapped_cost (m : ℕ) (hu : u n = u 0) (hv : v n = v 0)
    (h : ∀ i < n, close (u i) (u (i+1)) p)
    (hs : ∀ i ≤ n, close (u i) (v i) r) (hp : 0 ≤ p) (hr : 0 ≤ r) (hr' : r ≤ p) :
    changeCost m (wind u n) (wind v n) ≤ n*(8*p*r + 6*p) := by
  let d := fun i z => triangle (u i) (u (i+1)) (v (i+1)) z +
    triangle (u i) (v (i+1)) (v i) z
  have he (z) : wind u n z - wind v n z = ∑ i ∈ Finset.range n, d i z := by
    have ht := Finset.sum_range_sub (fun i => scan (u i) (v i) z) n
    simp only [d,quadrilateral,sum_add_distrib]
    rw [ht,hu,hv,sub_self,add_zero,sum_sub_distrib];rfl
  refine (changeCost.sum m d he).trans ?_
  have hle (i) (hi : i ∈ Finset.range n) :
      (∑ z ∈ board m, |d i z|) ≤ 8*p*r + 6*p := by
    have hi' := Finset.mem_range.mp hi
    have ha := h i hi'
    have hb := hs (i+1) hi'
    have hd := hs i hi'.le
    have hb' := fee_near m ha.rev hb hp hr
    rw [← fee_reverse] at hb'
    have hd' := fee_near m (ha.combine hb) hd (add_nonneg hp hr) hr
    have hz : (∑ z ∈ board m, |d i z|) ≤
        fee (u i) (u (i+1)) (v (i+1)) m + fee (u i) (v (i+1)) (v i) m := by
      unfold fee
      rw [← sum_add_distrib]
      exact sum_le_sum fun z _ => abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_right hr' hr]
  exact (sum_le_sum hle).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

#print axioms changeCost.rev
#print axioms changeCost.chain
#print axioms changeCost.sum
#print axioms fee_reverse
#print axioms quadrilateral
#print axioms snapped_cost

end NonLocalLib.Kernel.MassAssignment.Plane
