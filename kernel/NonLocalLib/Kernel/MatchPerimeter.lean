module

public import NonLocalLib.Kernel.MatchBoundaries
public import NonLocalLib.Kernel.MatchHierarchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-layer enlargement inside a square
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

def halo (m : ℕ) (S : Finset Vertex) :=
  (board m \ S).filter fun z => ∃ y ∈ S, axial y z

def xs (S : Finset Vertex) := S.image Prod.fst
def ys (S : Finset Vertex) := S.image Prod.snd

theorem in_halo :
    z ∈ halo m S ↔ z ∈ board m ∧ z ∉ S ∧ ∃ y ∈ S, axial y z := by
  simp [halo,and_assoc]

theorem in_xs {i : ℤ} : i ∈ xs S ↔ ∃ j, (i,j) ∈ S := by
  simp [xs]

theorem in_ys {j : ℤ} : j ∈ ys S ↔ ∃ i, (i,j) ∈ S := by
  simp [ys]

theorem board_at (i j : ℤ) : (i,j) ∈ board m ↔ i ∈ columns m ∧ j ∈ columns m :=
  Finset.mem_product

theorem axes (h : S ⊆ board m) : xs S ⊆ columns m ∧ ys S ⊆ columns m := by
  constructor
  · intro i hi
    obtain ⟨j,hj⟩ := in_xs.mp hi
    exact ((board_at _ _).mp (h hj)).1
  intro j hj
  obtain ⟨i,hi⟩ := in_ys.mp hj
  exact ((board_at _ _).mp (h hi)).2

theorem propagate {P : ℤ → Prop}
    (hstep : ∀ i ∈ columns m, ∀ j ∈ columns m, i+1 = j ∨ j+1 = i → P i → P j)
    {i j : ℤ} (hi : i ∈ columns m) (hj : j ∈ columns m) (hp : P i) : P j := by
  simp only [columns,Finset.mem_Ico] at hi hj hstep
  suffices ∀ n : ℕ, ∀ l : ℤ, 0 ≤ l ∧ l < m → (l-i).natAbs ≤ n → P l
    from this (j-i).natAbs j hj le_rfl
  intro n
  induction n with
  | zero =>
    intro l _ hl
    rwa [show l = i by omega]
  | succ n ih =>
    intro l hl he
    rcases lt_trichotomy i l with h|h|h
    · exact hstep (l-1) (by omega) l hl (by omega) (ih (l-1) (by omega) (by omega))
    · rwa [← h]
    exact hstep (l+1) (by omega) l hl (by omega) (ih (l+1) (by omega) (by omega))

theorem across_column {i : ℤ} (hi : i ∈ columns m) (h : i ∉ xs (halo m S))
    (hs : S ⊆ board m) (hx : i ∈ xs S) : ∀ j ∈ columns m, (i,j) ∈ S := by
  obtain ⟨u,hu⟩ := in_xs.mp hx
  intro j hj
  refine propagate (P:=fun k => (i,k) ∈ S) ?_ ((board_at i u).mp (hs hu)).2 hj hu
  intro k _ l hl he hk
  by_contra hn
  exact h (in_xs.mpr ⟨l,in_halo.mpr ⟨(board_at _ _).mpr ⟨hi,hl⟩,hn,
    (i,k),hk,.inr ⟨rfl,he⟩⟩⟩)

theorem across_row {j : ℤ} (hj : j ∈ columns m) (h : j ∉ ys (halo m S))
    (hs : S ⊆ board m) (hy : j ∈ ys S) : ∀ i ∈ columns m, (i,j) ∈ S := by
  obtain ⟨u,hu⟩ := in_ys.mp hy
  intro i hi
  refine propagate (P:=fun k => (k,j) ∈ S) ?_ ((board_at u j).mp (hs hu)).1 hi hu
  intro k _ l hl he hk
  by_contra hn
  exact h (in_ys.mpr ⟨l,in_halo.mpr ⟨(board_at _ _).mpr ⟨hl,hj⟩,hn,
    (k,j),hk,.inl ⟨rfl,he⟩⟩⟩)

#print axioms in_halo
#print axioms in_xs
#print axioms in_ys
#print axioms board_at
#print axioms axes
#print axioms propagate
#print axioms across_column
#print axioms across_row

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

def thin (S : Finset Vertex) (b : ℕ) := (xs S).card ≤ b ∧ (ys S).card ≤ b

theorem columns_card (m : ℕ) : (columns m).card = m := by simp [columns]

theorem thin.of_axes (hx : xs T ⊆ xs S) (hy : ys T ⊆ ys S) : thin T S.card :=
  ⟨(Finset.card_le_card hx).trans card_image_le,(Finset.card_le_card hy).trans card_image_le⟩

theorem thin.size {b : ℕ} (ht : thin S b) (hs : S ⊆ board m) : S.card ≤ m*b := by
  have h : S ⊆ columns m ×ˢ ys S := fun z hz => mem_product.mpr
    ⟨(mem_product.mp (hs hz)).1,mem_image.mpr ⟨_,hz,rfl⟩⟩
  refine (Finset.card_le_card h).trans ?_
  rw [card_product,columns_card]
  exact Nat.mul_le_mul_left _ ht.2

theorem miss_line {f : Vertex → ℤ} {H : Finset Vertex} (h : H.card < m) :
    ∃ i ∈ columns m, i ∉ H.image f := by
  by_contra! ha
  have hs : columns m ⊆ H.image f := fun i hi => ha i hi
  have hq := (Finset.card_le_card hs).trans card_image_le
  rw [columns_card] at hq
  exact h.not_ge hq

theorem thin_side (hs : S ⊆ board m) :
    thin S (halo m S).card ∨ thin (board m \ S) (halo m S).card := by
  rcases le_or_gt m (halo m S).card with h|h
  · obtain ⟨hx,hy⟩ := axes hs
    have h := (columns_card m).le.trans h
    exact .inl ⟨(Finset.card_le_card hx).trans h,(Finset.card_le_card hy).trans h⟩
  obtain ⟨i,hi,hx⟩ := miss_line (f:=Prod.fst) h
  obtain ⟨j,hj,hy⟩ := miss_line (f:=Prod.snd) h
  by_cases hp : (i,j) ∈ S
  · have hu := across_column hi hx hs (in_xs.mpr ⟨j,hp⟩)
    have hv := across_row hj hy hs (in_ys.mpr ⟨i,hp⟩)
    right
    apply thin.of_axes
    · intro k hk
      obtain ⟨l,hl⟩ := in_xs.mp hk
      obtain ⟨he,hn⟩ := mem_sdiff.mp hl
      obtain ⟨hk',hl'⟩ := (board_at _ _).mp he
      by_contra hn'
      exact hn (across_column hk' hn' hs (in_xs.mpr ⟨j,hv k hk'⟩) l hl')
    intro l hl
    obtain ⟨k,hk⟩ := in_ys.mp hl
    obtain ⟨he,hn⟩ := mem_sdiff.mp hk
    obtain ⟨hk',hl'⟩ := (board_at _ _).mp he
    by_contra hn'
    exact hn (across_row hl' hn' hs (in_ys.mpr ⟨i,hu l hl'⟩) k hk')
  left
  apply thin.of_axes
  · intro k hk
    by_contra hn
    have ht := across_column (axes hs |>.1 hk) hn hs hk j hj
    exact hp (across_row hj hy hs (in_ys.mpr ⟨k,ht⟩) i hi)
  intro l hl
  by_contra hn
  have ht := across_row (axes hs |>.2 hl) hn hs hl i hi
  exact hp (across_column hi hx hs (in_xs.mpr ⟨l,ht⟩) j hj)

#print axioms columns_card
#print axioms thin.of_axes
#print axioms thin.size
#print axioms miss_line
#print axioms thin_side

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

def top (m : ℕ) (i : ℤ) := side (i,(m:ℤ)-1) 0
def base (i : ℤ) := side (i,0) 1
def left (i : ℤ) := side (0,i) 2
def right (m : ℕ) (i : ℤ) := side ((m:ℤ)-1,i) 3

def outer (m : ℕ) (S : Finset Vertex) :=
  ((xs S).image (top m) ∪ (xs S).image base) ∪
  ((ys S).image left ∪ (ys S).image (right m))

theorem outer_bound (m : ℕ) (S : Finset Vertex) :
    (outer m S).card ≤ ((xs S).card+(xs S).card)+((ys S).card+(ys S).card) :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    ((Finset.card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))

theorem boundary_side (hz : z ∈ S) (hb : z ∈ board m) (hn : across z d ∉ board m) :
    side z d ∈ outer m S := by
  rcases z with ⟨i,j⟩
  have hx := in_xs.mpr ⟨j,hz⟩
  have hy := in_ys.mpr ⟨i,hz⟩
  simp only [board,columns,mem_product,Finset.mem_Ico] at hb hn
  fin_cases d <;> simp only [across] at hn
  · refine mem_union.mpr (.inl (mem_union.mpr (.inl (mem_image.mpr ⟨i,hx,?_⟩))))
    rw [top,show j = (m:ℤ)-1 by omega];rfl
  · refine mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image.mpr ⟨i,hx,?_⟩))))
    rw [base,show j = 0 by omega];rfl
  · refine mem_union.mpr (.inr (mem_union.mpr (.inl (mem_image.mpr ⟨j,hy,?_⟩))))
    rw [left,show i = 0 by omega];rfl
  · refine mem_union.mpr (.inr (mem_union.mpr (.inr (mem_image.mpr ⟨j,hy,?_⟩))))
    rw [right,show i = (m:ℤ)-1 by omega];rfl

theorem board_perimeter (m : ℕ) : (border (board m)).card ≤ 4*m := by
  have hs : border (board m) ⊆ outer m (board m) := by
    intro e he
    obtain ⟨z,hz,d,rfl,hn⟩ := border_face he
    exact boundary_side hz hz hn
  obtain ⟨hx,hy⟩ := axes (m:=m) (Finset.Subset.refl _)
  have ha := Finset.card_le_card hx
  have hb := Finset.card_le_card hy
  rw [columns_card] at ha hb
  exact ((Finset.card_le_card hs).trans (outer_bound _ _)).trans (by omega)

#print axioms outer_bound
#print axioms boundary_side
#print axioms board_perimeter

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {s g t : Finset Arc} {a b c : Vertex} {u v : ℕ → Vertex} {n m j : ℕ}
variable {S T : Finset Vertex} {e : Arc} {z : Vertex} {d : Fin 4}

theorem boundary_direct (hs : S ⊆ board m) :
    border S ⊆ outer m S ∪ (faces (halo m S)).image Prod.swap := by
  intro e he
  obtain ⟨z,hz,d,rfl,hn⟩ := border_face he
  by_cases ha : across z d ∈ board m
  · have hh : across z d ∈ halo m S := in_halo.mpr ⟨ha,hn,z,hz,across_axial _ _⟩
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(side z d).swap,
      by rw [revoked];exact side_in_faces.mpr hh,rfl⟩))
  exact mem_union.mpr (.inl (boundary_side hz (hs hz) ha))

theorem boundary_reverse (m : ℕ) (S : Finset Vertex) :
    border (board m \ S) ⊆ outer m (board m \ S) ∪ faces (halo m S) := by
  intro e he
  obtain ⟨z,hz,d,rfl,hn⟩ := border_face he
  by_cases ha : across z d ∈ board m
  · have hh : across z d ∈ S := Classical.byContradiction fun q => hn (mem_sdiff.mpr ⟨ha,q⟩)
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    have hx := across_axial z d
    have hy : axial (across z d) z := by unfold axial at *;omega
    exact mem_union.mpr (.inr (side_in_faces.mpr (in_halo.mpr ⟨h1,h2,_,hh,hy⟩)))
  exact mem_union.mpr (.inl (boundary_side hz (mem_sdiff.mp hz).1 ha))

theorem perimeter (hs : S ⊆ board m) :
    ∃ T ⊆ board m, (T = S ∨ T = board m \ S) ∧ T.card ≤ m*(halo m S).card ∧
      (border T).card ≤ 8*(halo m S).card := by
  rcases thin_side hs with h|h
  · refine ⟨S,hs,Or.inl rfl,h.size hs,?_⟩
    have hu := (Finset.card_le_card (boundary_direct hs)).trans (card_union_le _ _)
    have h1 := card_image_le (f:=Prod.swap) (s:=faces (halo m S))
    rw [faces_card] at h1
    linarith [outer_bound m S,h.1,h.2]
  refine ⟨board m \ S,Finset.sdiff_subset,Or.inr rfl,h.size Finset.sdiff_subset,?_⟩
  have hu := (Finset.card_le_card (boundary_reverse m S)).trans (card_union_le _ _)
  rw [faces_card] at hu
  linarith [outer_bound m (board m \ S),h.1,h.2]

#print axioms boundary_direct
#print axioms boundary_reverse
#print axioms perimeter

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {m : ℕ} {S T : Finset Vertex} {u v : Vertex → ℝ} {a b ε r : ℝ}

def gridSum (m : ℕ) (u : Vertex → ℝ) := ∑ z ∈ board m, u z

structure Density (m : ℕ) (u : Vertex → ℝ) (a b : ℝ) : Prop where
  lower : 0 < a
  upper : 0 < b
  bounds : ∀ z ∈ board m, a/(m:ℝ)^2 ≤ u z ∧ u z ≤ b/(m:ℝ)^2

def margin (a b ε : ℝ) := 4*ε ≤ a ∧ 8*ε + (4*ε/a)*b ≤ a/2

theorem choose_margin (ha : 0 < a) (hb : 0 < b) : ∃ ε > 0, margin a b ε := by
  let ε := a^2/(16*a+8*b)
  have hp : 0 < ε := by unfold ε; positivity
  have hh : 8*ε + (4*ε/a)*b = a/2 := by unfold ε;field_simp;ring
  exact ⟨ε,hp,by linarith [show 0 ≤ (4*ε/a)*b by positivity],hh.le⟩

theorem Density.lo (h : Density m u a b) (hs : S ⊆ board m) :
    (S.card:ℝ) * (a/(m:ℝ)^2) ≤ ∑ z ∈ S, u z := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=S) (fun z hz => (h.bounds z (hs hz)).1))

theorem Density.hi (h : Density m u a b) (hs : S ⊆ board m) :
    ∑ z ∈ S, u z ≤ (S.card:ℝ) * (b/(m:ℝ)^2) := by
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s:=S) (fun z hz => (h.bounds z (hs hz)).2))

theorem Density.minimum (h : Density m u a b) (hm : 0 < m) : a ≤ gridSum m u := by
  have hq := h.lo (Finset.Subset.refl _)
  rw [show (board m).card = m^2 by simp [board,columns,sq],Nat.cast_pow,
    mul_div_cancel₀ _ (by positivity)] at hq
  exact hq

theorem discrepancy.total (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hm : 0 < m) (he : 0 < ε) :
    |gridSum m v - gridSum m u| ≤ 4*ε/m := by
  have hh := h _ (Finset.Subset.refl _)
  rw [sum_sub_distrib] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (show ((border (board m)).card:ℝ) ≤ 4*m by exact_mod_cast board_perimeter m)
    (by positivity : 0 ≤ ε/(m:ℝ)^2)).trans_eq ?_)
  field_simp

def ratio (m : ℕ) (u v : Vertex → ℝ) := gridSum m v / gridSum m u

theorem discrepancy.ratio_bound (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hu : Density m u a b) (hm : 0 < m) (he : 0 < ε) :
    |ratio m u v - 1| ≤ (4*ε/a)/m := by
  have hv := hu.minimum hm
  have ha := hu.lower
  have hp := ha.trans_le hv
  rw [ratio,div_sub_one hp.ne',abs_div,abs_of_pos hp]
  rw [div_le_iff₀ hp]
  refine (h.total hm he).trans ?_
  exact le_trans (le_of_eq (show 4*ε/(m:ℝ) = 4*ε/a/m*a by field_simp))
    (mul_le_mul_of_nonneg_left hv (by positivity))

theorem discrepancy.positive_ratio (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hu : Density m u a b) (hm : 4 ≤ m) (he : 0 < ε) (he' : margin a b ε) :
    1/2 ≤ ratio m u v ∧ |ratio m u v - 1| ≤ 1/(m:ℝ) := by
  have hp : 0 < m := by omega
  have hi := (h.ratio_bound hu hp he).trans
    (div_le_div_of_nonneg_right ((div_le_one hu.lower).mpr he'.1) (by positivity))
  have hk : 1/(m:ℝ) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  exact ⟨by linarith [(abs_le.mp hi).1],hi⟩

#print axioms choose_margin
#print axioms Density.lo
#print axioms Density.hi
#print axioms Density.minimum
#print axioms discrepancy.total
#print axioms discrepancy.ratio_bound
#print axioms discrepancy.positive_ratio

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {m : ℕ} {S T : Finset Vertex} {u v : Vertex → ℝ} {a b ε r : ℝ}

def errorSum (m : ℕ) (u v : Vertex → ℝ) (S : Finset Vertex) :=
  (∑ z ∈ S, v z) - ratio m u v * (∑ z ∈ S, u z)

theorem error_complement (hs : S ⊆ board m) (hu : 0 < gridSum m u) (v : Vertex → ℝ) :
    errorSum m u v (board m \ S) = -errorSum m u v S := by
  unfold errorSum
  rw [sum_sdiff_eq_sub hs,sum_sdiff_eq_sub hs,ratio]
  change gridSum m v - _ - gridSum m v / gridSum m u * (gridSum m u - _) = _
  rw [mul_sub,div_mul_cancel₀ _ hu.ne'];ring

theorem discrepancy.side_error (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hu : Density m u a b) (hm : 0 < m) (he : 0 < ε) (he' : margin a b ε)
    {k : ℕ} (hs : S ⊆ board m) (hc : S.card ≤ m*k) (hp : (border S).card ≤ 8*k) :
    |errorSum m u v S| ≤ (1/2) * (k*(a/(m:ℝ)^2)) := by
  have ha := hu.lower
  have hb := hu.upper
  have hv : |(∑ z ∈ S, v z) - (∑ z ∈ S, u z)| ≤ ε/(m:ℝ)^2*(8*k) := by
    have ht := h _ hs
    rw [sum_sub_distrib] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by positivity))
  have h1 : (∑ z ∈ S, u z) ≤ (m:ℝ)*k*(b/(m:ℝ)^2) :=
    (hu.hi hs).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  have h2 : 0 ≤ ∑ z ∈ S, u z := (show 0 ≤ (S.card:ℝ)*(a/(m:ℝ)^2) by positivity).trans (hu.lo hs)
  rw [show errorSum m u v S = ((∑ z ∈ S, v z) - (∑ z ∈ S, u z)) -
    (ratio m u v-1)*(∑ z ∈ S, u z) by unfold errorSum;ring]
  have hl := mul_le_mul (h.ratio_bound hu hm he) h1 h2 (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg h2]
  refine (add_le_add hv hl).trans ?_
  calc
    _ = (8*ε + 4*ε/a*b) * (k/(m:ℝ)^2) := by field_simp
    _ ≤ a/2 * (k/(m:ℝ)^2) := mul_le_mul_of_nonneg_right he'.2 (by positivity)
    _ = _ := by ring

theorem discrepancy.normalized (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hu : Density m u a b) (hm : 0 < m) (he : 0 < ε) (he' : margin a b ε)
    (hs : S ⊆ board m) :
    |errorSum m u v S| ≤ (1/2)*((halo m S).card*(a/(m:ℝ)^2)) := by
  obtain ⟨T,hT,hq,hc,hp⟩ := perimeter hs
  have hv := h.side_error hu hm he he' hT hc hp
  rcases hq with rfl|rfl
  · exact hv
  rwa [error_complement hs (hu.lower.trans_le (hu.minimum hm)),abs_neg] at hv

#print axioms error_complement
#print axioms discrepancy.side_error
#print axioms discrepancy.normalized

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {m : ℕ} {S T : Finset Vertex} {u v : Vertex → ℝ} {a b ε r : ℝ}

theorem halo_inside (m : ℕ) (S : Finset Vertex) : halo m S ⊆ board m :=
  fun _ hz => (in_halo.mp hz).1

theorem halo_disjoint (m : ℕ) (S : Finset Vertex) : Disjoint S (halo m S) :=
  Finset.disjoint_left.mpr fun _ hz h => (in_halo.mp h).2.1 hz

theorem discrepancy.reach (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hu : Density m u a b) (hm : 4 ≤ m) (he : 0 < ε) (he' : margin a b ε)
    (hs : S ⊆ board m) :
    ∑ z ∈ S, v z ≤ ratio m u v * ∑ z ∈ S ∪ halo m S, u z := by
  have hp : 0 < m := by omega
  have h1 := h.normalized hu hp he he' hs
  have h2 := (h.positive_ratio hu hm he he').1
  have ha := hu.lower
  have h3 := mul_le_mul h2 (hu.lo (halo_inside m S))
    (by positivity) (by linarith)
  rw [sum_union (halo_disjoint m S),mul_add]
  unfold errorSum at h1
  linarith [(abs_le.mp h1).2]

theorem discrepancy.totals (h : discrepancy m (ε/(m:ℝ)^2) (fun z => v z-u z))
    (hu : Density m u a b) (hm : 4 ≤ m) (he : 0 < ε) (he' : margin a b ε) :
    accurate (gridSum m u) (gridSum m v) (1/m) := by
  have ht := abs_le.mp (h.positive_ratio hu hm he he').2
  have hp := hu.lower.trans_le (hu.minimum (by omega))
  unfold ratio at ht
  exact ⟨(le_div_iff₀ hp).mp (by linarith [ht.1]),
    (div_le_iff₀ hp).mp (by linarith [ht.2])⟩

#print axioms halo_inside
#print axioms halo_disjoint
#print axioms discrepancy.reach
#print axioms discrepancy.totals

end NonLocalLib.Kernel.MassAssignment.Plane
