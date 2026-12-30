module

public import NonLocalLib.Kernel.MatchTriangles
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiscale polygon energy and summable code weights

Record rounded endpoints and the displacements at dyadic midpoints.
The energy splits telescopically. Weight each record by its cost at
every scale so the union bound is summable.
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

def turn (a b c : Vertex) : ℝ :=
  ((c.1:ℝ)-b.1-((b.1:ℝ)-a.1))^2 + ((c.2:ℝ)-b.2-((b.2:ℝ)-a.2))^2

theorem turn_nonneg (a b c : Vertex) : 0 ≤ turn a b c := by
  unfold turn; positivity

theorem fee_turn (m : ℕ) (hp : 0 ≤ p) (hr : 1 ≤ r)
    (hab : close a b p) (hbc : close b c p) :
    fee a b c m ≤ p*p/r + r * turn a b c + 2*p := by
  have hd : 0 < r := by linarith
  have hav := hab.combine hbc
  have hc := fee_bound a b c m (hab.weaken (le_add_of_nonneg_right hp))
    (hbc.weaken (le_add_of_nonneg_right hp)) hav
  have ht (x y : ℝ) (hx : |x| ≤ p) :
      r*|x*y| ≤ (p*p + r^2*y^2)/2 := by
    have hu := mul_le_mul_of_nonneg_right hx (abs_nonneg y)
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left hu hd.le,sq_nonneg (p - r*|y|),
      show (r*|y|)^2 = r^2*y^2 by rw [mul_pow,sq_abs]]
  have hm : det a b c =
      ((b.1:ℝ)-a.1)*((c.2:ℝ)-b.2-((b.2:ℝ)-a.2)) -
      ((b.2:ℝ)-a.2)*((c.1:ℝ)-b.1-((b.1:ℝ)-a.1)) := by unfold det; ring
  rw [hm] at hc
  have hz : |((b.1:ℝ)-a.1)*((c.2:ℝ)-b.2-((b.2:ℝ)-a.2)) -
      ((b.2:ℝ)-a.2)*((c.1:ℝ)-b.1-((b.1:ℝ)-a.1))| ≤ p*p/r + r*turn a b c := by
    refine (abs_sub _ _).trans ?_
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add r (p*p/r),mul_div_cancel₀ _ hd.ne']
    unfold turn
    have hnn := mul_nonneg (sq_nonneg r) (turn_nonneg a b c)
    unfold turn at hnn
    linarith [ht _ ((c.2:ℝ)-b.2-((b.2:ℝ)-a.2)) hab.1,
      ht _ ((c.1:ℝ)-b.1-((b.1:ℝ)-a.1)) hab.2,
      mul_nonneg (sq_nonneg r) (turn_nonneg a b c)]
  linarith

theorem pair_sum (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range (2*n), f i =
      ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    ring

theorem skip_cost (m n : ℕ) (hp : 0 ≤ p) (hr : 1 ≤ r)
    (h : ∀ i < 2*n, close (u i) (u (i+1)) p) :
    changeCost m (wind u (2*n)) (wind (fun i => u (2*i)) n) ≤
      n*(p*p/r + 2*p) + r*(∑ i ∈ Finset.range n, turn (u (2*i)) (u (2*i+1)) (u (2*i+2))) := by
  let d := fun i => triangle (u (2*i)) (u (2*i+1)) (u (2*i+2))
  have he (z) : wind u (2*n) z - wind (fun i => u (2*i)) n z =
      ∑ i ∈ Finset.range n, d i z := by
    rw [wind,wind,pair_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show 2*(i+1)=2*i+2 by omega]
    unfold d triangle
    rw [reverse_scan (u (2*i)) (u (2*i+2))];ring
  refine (changeCost.sum m d he).trans ?_
  have h1 (i) (hi : i ∈ Finset.range n) := fee_turn m hp hr
    (h (2*i) (by simp at hi;omega)) (h (2*i+1) (by simp at hi;omega))
  refine (sum_le_sum h1).trans_eq ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    sum_const,card_range,nsmul_eq_mul]
  ring

#print axioms turn_nonneg
#print axioms fee_turn
#print axioms pair_sum
#print axioms skip_cost

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}

def evenPath (u : ℕ → Vertex) (i : ℕ) := u (2*i)

def stretch (a b : Vertex) := ((b.1:ℝ)-a.1)^2 + ((b.2:ℝ)-a.2)^2

def energy (u : ℕ → Vertex) (n : ℕ) :=
  ∑ i ∈ Finset.range n, stretch (u i) (u (i+1))

def rough (u : ℕ → Vertex) (n : ℕ) :=
  ∑ i ∈ Finset.range n, turn (u i) (u (i+1)) (u (i+2))

def bend (u : ℕ → Vertex) (n : ℕ) :=
  ∑ i ∈ Finset.range n, turn (u (2*i)) (u (2*i+1)) (u (2*i+2))

theorem parallelogram (a b c : Vertex) :
    stretch a c + turn a b c = 2*(stretch a b + stretch b c) := by
  unfold stretch turn;ring

theorem energy_step (u : ℕ → Vertex) (n : ℕ) :
    energy (evenPath u) n + bend u n = 2 * energy u (2*n) := by
  unfold energy bend
  rw [← sum_add_distrib,pair_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold evenPath
  rw [show 2*(i+1)=2*i+2 by omega]
  exact parallelogram _ _ _

theorem energy_nonneg (u : ℕ → Vertex) (n : ℕ) : 0 ≤ energy u n :=
  sum_nonneg fun _ _ => by unfold stretch;positivity

theorem energy_bound (hu : ∀ i < n, close (u i) (u (i+1)) p) :
    energy u n ≤ n*(2*p^2) := by
  have hs (i) (hi : i ∈ Finset.range n) : stretch (u i) (u (i+1)) ≤ 2*p^2 := by
    have h := hu i (mem_range.mp hi)
    unfold stretch
    linarith [sq_le_sq.mpr (h.1.trans (le_abs_self _)),sq_le_sq.mpr (h.2.trans (le_abs_self _))]
  exact (sum_le_sum hs).trans_eq (by simp)

theorem rough_nonneg (u : ℕ → Vertex) (n : ℕ) : 0 ≤ rough u n :=
  sum_nonneg fun _ _ => turn_nonneg _ _ _

theorem bend_nonneg (u : ℕ → Vertex) (n : ℕ) : 0 ≤ bend u n :=
  sum_nonneg fun _ _ => turn_nonneg _ _ _

theorem bend_le (u : ℕ → Vertex) (n : ℕ) : bend u n ≤ rough u (2*n) := by
  rw [rough,pair_sum]
  exact sum_le_sum fun i _ => le_add_of_nonneg_right (turn_nonneg _ _ _)

theorem turn_odd (a b c d e : Vertex) :
    turn b c d ≤ (3/8)*turn a c e + (3/2)*(turn a b c + turn c d e) := by
  have hs (x y z : ℝ) : (x+y+z)^2 ≤ (3/2)*x^2 + 6*(y^2+z^2) := by
    nlinarith [sq_nonneg (x-2*(y+z)),sq_nonneg (y-z)]
  have ht (a b c d e : ℝ) :
      (d-c-(c-b))^2 ≤ (3/8)*(e-c-(c-a))^2 +
        (3/2)*((c-b-(b-a))^2 + (e-d-(d-c))^2) := by
    linarith [hs (e-c-(c-a)) (-(c-b-(b-a))) (-(e-d-(d-c)))]
  unfold turn
  linarith [ht a.1 b.1 c.1 d.1 e.1,ht a.2 b.2 c.2 d.2 e.2]

#print axioms parallelogram
#print axioms energy_step
#print axioms energy_nonneg
#print axioms energy_bound
#print axioms rough_nonneg
#print axioms bend_nonneg
#print axioms bend_le
#print axioms turn_odd

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}

structure Loop (m n : ℕ) (p : ℝ) (u : ℕ → Vertex) : Prop where
  box : ∀ i, 0 ≤ (u i).1 ∧ (u i).1 ≤ m ∧ 0 ≤ (u i).2 ∧ (u i).2 ≤ m
  ends : ∀ i ≥ n, u i = u 0
  step : ∀ i, close (u i) (u (i+1)) p

theorem Loop.even (h : Loop m (2*n) p u) : Loop m n (2*p) (evenPath u) where
  box _ := h.box _
  ends i hi := h.ends (2*i) (by omega)
  step i := by
    unfold evenPath
    rw [show 2*(i+1) = 2*i+2 by omega,two_mul p]
    exact (h.step (2*i)).combine (h.step (2*i+1))

theorem Loop.one (h : Loop m 1 p u) : rough u 1 = 0 := by
  simp [rough,h.ends 1 le_rfl,h.ends 2 (by decide),turn]

theorem Loop.shift (h : Loop m (2*n) p u) :
    (∑ i ∈ Finset.range n, turn (u (2*i+2)) (u (2*i+3)) (u (2*i+4))) ≤ bend u n := by
  let f := fun i => turn (u (2*i)) (u (2*i+1)) (u (2*i+2))
  have hx : f n = 0 := by
    simp only [f,h.ends _ (show 2*n ≤ 2*n by omega),h.ends _ (show 2*n ≤ 2*n+1 by omega),
      h.ends _ (show 2*n ≤ 2*n+2 by omega)]
    simp [turn]
  have ht := Finset.sum_range_sub f n
  rw [sum_sub_distrib,hx] at ht
  have h1 : (∑ i ∈ Finset.range n, f (i+1)) ≤ bend u n := by
    change _ ≤ ∑ i ∈ Finset.range n, f i
    linarith [show 0 ≤ f 0 from turn_nonneg _ _ _]
  refine le_trans ?_ h1
  exact le_of_eq (sum_congr rfl fun i _ => by unfold f;rw [show 2*(i+1)=2*i+2 by omega])

theorem Loop.rough_step (h : Loop m (2*n) p u) :
    rough u (2*n) ≤ 4 * bend u n + (3/8)*rough (evenPath u) n := by
  rw [rough,pair_sum]
  let f := fun i => turn (u (2*i)) (u (2*i+1)) (u (2*i+2))
  let g := fun i => turn (u (2*i+2)) (u (2*i+3)) (u (2*i+4))
  let t := fun i => turn (evenPath u i) (evenPath u (i+1)) (evenPath u (i+2))
  have h1 (i : ℕ) : turn (u (2*i)) (u (2*i+1)) (u (2*i+2)) +
      turn (u (2*i+1)) (u (2*i+1+1)) (u (2*i+1+2)) ≤
      f i + (3/8)*t i + (3/2)*(f i + g i) := by
    unfold f g t evenPath
    rw [show 2*(i+1)=2*i+2 by omega,show 2*(i+2)=2*i+4 by omega]
    linarith [turn_odd (u (2*i)) (u (2*i+1)) (u (2*i+2)) (u (2*i+3)) (u (2*i+4))]
  refine (sum_le_sum (fun i _ => h1 i)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  change bend u n + 3/8*rough (evenPath u) n +
    (3/2)*(bend u n + ∑ i ∈ Finset.range n, g i) ≤ _
  linarith [show (∑ i ∈ Finset.range n, g i) ≤ bend u n from h.shift]

#print axioms Loop.even
#print axioms Loop.one
#print axioms Loop.shift
#print axioms Loop.rough_step

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}

def unitLen (p r : ℝ) : ℤ := ⌈p/r⌉

def reduce (p r : ℝ) (a : Vertex) : Vertex :=
  (a.1 / unitLen p r,a.2 / unitLen p r)

def expand (p r : ℝ) (a : Vertex) : Vertex :=
  (a.1 * unitLen p r,a.2 * unitLen p r)

def rounded (p r : ℝ) (u : ℕ → Vertex) (i : ℕ) := expand p r (reduce p r (u i))

theorem pitch_pos (hp : 0 < p) (hr : 1 ≤ r) : 0 < unitLen p r :=
  Int.ceil_pos.mpr (div_pos hp (by linarith))

theorem round_int (hp : 0 < p) (hr : 1 ≤ r) (x : ℤ) :
    |((x / unitLen p r * unitLen p r : ℤ) : ℝ) - x| ≤ p/r := by
  have hh := pitch_pos hp hr
  have hl := Int.emod_nonneg x hh.ne'
  have hu := Int.emod_lt_of_pos x hh
  have hm : x / unitLen p r * unitLen p r - x = -(x % unitLen p r) := by
    linarith [Int.ediv_mul_add_emod x (unitLen p r)]
  rw [← Int.cast_sub,hm,Int.cast_neg,abs_neg,abs_of_nonneg (by exact_mod_cast hl)]
  have he : ((x % unitLen p r : ℤ) : ℝ) + 1 ≤ (unitLen p r:ℝ) := by exact_mod_cast hu
  unfold unitLen at he ⊢
  linarith [Int.ceil_lt_add_one (p/r)]

theorem Loop.round_cost (h : Loop m n p u) (hp : 0 < p) (hr : 1 ≤ r) :
    changeCost m (wind u n) (wind (rounded p r u) n) ≤ n*(8*p*(p/r)+6*p) := by
  apply snapped_cost m (h.ends n le_rfl) _ (fun i _ => h.step i) _ hp.le
    (div_nonneg hp.le (by linarith)) (div_le_self hp.le hr)
  · unfold rounded;rw [h.ends n le_rfl]
  intro i _
  exact ⟨round_int hp hr _,round_int hp hr _⟩

theorem rounded_end (u : ℕ → Vertex) (hr : 1 ≤ r) : rounded 1 r u = u := by
  have he : unitLen 1 r = 1 := le_antisymm
    (Int.ceil_le.mpr (by simpa using div_le_self (by norm_num : (0:ℝ) ≤ 1) hr))
    (pitch_pos zero_lt_one hr)
  funext i
  simp [rounded,reduce,expand,he]

theorem reduce_range (hp : 0 < p) (hr : 1 ≤ r) (m : ℕ)
    {x : ℤ} (hl : 0 ≤ x) (hu : x ≤ m) :
    0 ≤ x / unitLen p r ∧ x / unitLen p r ≤ m := by
  have hh := pitch_pos hp hr
  exact ⟨Int.ediv_nonneg hl hh.le,(Int.ediv_le_self _ hl).trans hu⟩

#print axioms pitch_pos
#print axioms round_int
#print axioms Loop.round_cost
#print axioms rounded_end
#print axioms reduce_range

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}

theorem code_error (hp : 0 < p) (hr : 1 ≤ r) (x : ℤ) :
    |((x / unitLen p r : ℤ) : ℝ) - (x:ℝ)/unitLen p r| ≤ 1 := by
  have h : 0 < (unitLen p r:ℝ) := by exact_mod_cast pitch_pos hp hr
  have ht := round_int hp hr x
  rw [Int.cast_mul] at ht
  rw [← mul_div_cancel_right₀ (↑(x / unitLen p r) : ℝ) h.ne',
    ← sub_div,abs_div,abs_of_pos h,div_le_iff₀ h,one_mul]
  exact ht.trans (Int.le_ceil _)

theorem code_second (hp : 0 < p) (hr : 1 ≤ r) (x y z : ℤ) :
    (((z / unitLen p r:ℤ):ℝ) - ↑(y / unitLen p r) -
      (↑(y / unitLen p r) - ↑(x / unitLen p r) : ℝ))^2 ≤
    32 + (2 * r^2/p^2) * ((z:ℝ) - y - ((y:ℝ) - x))^2 := by
  let t := unitLen p r
  let d := (z:ℝ) - y - ((y:ℝ) - x)
  let e := ((z / t:ℤ):ℝ) - ↑(y / t) - (↑(y / t) - ↑(x / t) : ℝ)
  have h1 := abs_le.mp (code_error hp hr x)
  have h2 := abs_le.mp (code_error hp hr y)
  have h3 := abs_le.mp (code_error hp hr z)
  have hf : |e - d / t| ≤ 4 := by
    unfold e d t
    simp only [sub_div]
    exact abs_le.mpr ⟨by linarith [h1.1,h2.2,h3.1],by linarith [h1.2,h2.1,h3.2]⟩
  have ht : 0 < (t:ℝ) := by exact_mod_cast pitch_pos hp hr
  have hg : (d/t)^2 ≤ (r^2/p^2)*d^2 := by
    rw [← div_pow r]
    have he : (t:ℝ)⁻¹ ≤ r/p := by
      rw [inv_le_iff_one_le_mul₀ ht,mul_comm,← mul_div_assoc,le_div_iff₀ hp,one_mul]
      exact (div_le_iff₀ (by linarith : 0 < r)).mp (Int.le_ceil _)
    rw [div_eq_mul_inv,mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (sq_nonneg _)
  have hh := sq_le_sq.mpr (hf.trans (le_abs_self _))
  change e^2 ≤ 32 + (2*r^2/p^2)*d^2
  rw [mul_div_assoc]
  nlinarith [sq_nonneg (e - 2*(d/t)),show e^2 = 2*(e-d/t)^2+2*(d/t)^2-(e-2*(d/t))^2 by ring]

theorem turn_code (hp : 0 < p) (hr : 1 ≤ r) (a b c : Vertex) :
    turn (reduce p r a) (reduce p r b) (reduce p r c) ≤
      64 + (2 * r^2/p^2)*turn a b c := by
  unfold turn reduce
  simp only
  linarith [code_second hp hr a.1 b.1 c.1,code_second hp hr a.2 b.2 c.2]

theorem rough_code (hp : 0 < p) (hr : 1 ≤ r) (u : ℕ → Vertex) (n : ℕ) :
    rough (reduce p r ∘ u) n ≤ 64*n + 2*r^2/p^2 * rough u n := by
  refine (sum_le_sum (s:=Finset.range n) (fun i _ =>
    turn_code hp hr (u i) (u (i+1)) (u (i+2)))).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,rough]
  ring

#print axioms code_error
#print axioms code_second
#print axioms turn_code
#print axioms rough_code

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}

def clamp (x : ℝ) := max (-1) (min 1 x)

theorem clamp_lip (x y : ℝ) : |clamp x - clamp y| ≤ |x-y| := by
  unfold clamp
  have h := abs_le.mp (le_refl |x-y|)
  obtain ⟨hl,hu⟩ := h
  rw [abs_le]
  have h0 := abs_nonneg (x-y)
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem clamp_range (x : ℝ) : |clamp x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq {x : ℝ} (hx : |x| ≤ 1) : clamp x = x := by
  rw [clamp,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

def approx (u : ℕ → Vertex) (n : ℕ) (p r : ℝ) (z : Vertex) :=
  clamp (wind (rounded p r u) n z)

theorem Loop.area_step (h : Loop m (2*n) p u) (hp : 0 < p) (hr : 1 ≤ r) :
    changeCost m (approx u (2*n) p r) (approx (evenPath u) n (2*p) r) ≤
      (n:ℝ)*(50*p*p/r + 26*p) + r*rough u (2*n) := by
  have ht : 0 < 2*p := by positivity
  let s := evenPath u
  have h1 := h.round_cost hp hr
  have h2 := h.even.round_cost ht hr
  have h3 := skip_cost m n hp.le hr (fun i _ => h.step i)
  change changeCost m (wind u (2*n)) (wind s n) ≤ _ + r*bend u n at h3
  have hh : changeCost m (approx u (2*n) p r) (approx s n (2*p) r) ≤
      changeCost m (wind (rounded p r u) (2*n)) (wind (rounded (2*p) r s) n) :=
    sum_le_sum fun _ _ => clamp_lip _ _
  refine hh.trans ((changeCost.chain _ _ (wind u (2*n)) _).trans ?_)
  rw [changeCost.rev m _ (wind u (2*n))]
  have hl := changeCost.chain m (wind u (2*n)) (wind s n) (wind (rounded (2*p) r s) n)
  change changeCost m (wind s n) (wind (rounded (2*p) r s) n) ≤ _ at h2
  push_cast at h1
  have h0 : 0 ≤ (n:ℝ)*p*p/r := div_nonneg (by positivity) (by linarith)
  simp only [div_eq_mul_inv] at h1 h2 h3 h0 ⊢
  linarith [mul_le_mul_of_nonneg_left (bend_le u n) (by linarith : 0 ≤ r)]

#print axioms clamp_lip
#print axioms clamp_range
#print axioms clamp_eq
#print axioms Loop.area_step

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real

theorem int_exp_bound (i : ℤ) :
    exp (-((i:ℝ)^2)) ≤ (1/2:ℝ)^i.natAbs := by
  have he : |(i:ℝ)| ≤ (i:ℝ)^2 := by
    rcases lt_or_ge i 0 with h|h
    · rw [abs_of_neg (by exact_mod_cast h)]
      have : (i:ℝ) ≤ -1 := by exact_mod_cast (by omega : i ≤ -1)
      nlinarith
    rcases eq_or_lt_of_le h with he|he
    · simp [← he]
    rw [abs_of_nonneg (by exact_mod_cast h)]
    have : 1 ≤ (i:ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
    nlinarith
  have hp : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp 1])
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hp i.natAbs)
  rw [← exp_natCast_mul,exp_le_exp,← Int.cast_natCast i.natAbs,Int.natCast_natAbs,Int.cast_abs]
  linarith

theorem int_mass (m : ℕ) :
    ∑ i ∈ Finset.Icc (-(m:ℤ)) m, exp (-((i:ℝ)^2)) ≤ 4 := by
  let X := (Finset.range (m+1)).image (fun j : ℕ => (j:ℤ))
  let Y := (Finset.range (m+1)).image (fun j : ℕ => -(j:ℤ))
  have hs : Finset.Icc (-(m:ℤ)) m ⊆ X ∪ Y := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rcases le_total 0 j with h|h
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩))
    exact mem_union.mpr (.inr (mem_image.mpr ⟨(-j).toNat,mem_range.mpr (by omega),by omega⟩))
  let f (i : ℤ) := (1/2:ℝ)^i.natAbs
  have hb (n : ℕ) : (∑ i ∈ Finset.range n, (1/2:ℝ)^i) ≤ 2 := by
    have ht := geom_sum_mul (1/2:ℝ) n
    nlinarith [show 0 ≤ (1/2:ℝ)^n by positivity]
  have hX : ∑ i ∈ X, f i ≤ 2 := by
    unfold X
    rw [sum_image (by intro i _ j _ h;simpa using h)]
    simpa [f] using hb (m+1)
  have hY : ∑ i ∈ Y, f i ≤ 2 := by
    unfold Y
    rw [sum_image (by intro i _ j _ h; simpa using h)]
    simpa [f] using hb (m+1)
  have hu : 0 ≤ ∑ i ∈ X ∩ Y, f i := sum_nonneg fun _ _ => by unfold f;positivity
  refine (sum_le_sum (fun i _ => int_exp_bound i)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (f:=f) hs (fun i _ _ => by unfold f; positivity)).trans ?_
  linarith [show (∑ i ∈ X ∪ Y, f i) + (∑ i ∈ X ∩ Y, f i) =
    (∑ i ∈ X, f i) + (∑ i ∈ Y, f i) from Finset.sum_union_inter]

#print axioms int_exp_bound
#print axioms int_mass

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real

abbrev Code (n : ℕ) := Vertex × Vertex × (Fin n → Vertex)

def starts (m : ℕ) := Finset.Icc (0:ℤ) m ×ˢ Finset.Icc (0:ℤ) m

def offsets (m : ℕ) := Finset.Icc (-(m:ℤ)) m ×ˢ Finset.Icc (-(m:ℤ)) m

def book (m n : ℕ) : Finset (Code n) :=
  starts m ×ˢ (starts m ×ˢ Fintype.piFinset (fun _ : Fin n => offsets (2*m)))

def delta (a b c : Vertex) := c - b - (b - a)

def encode (u : ℕ → Vertex) (n : ℕ) : Code n :=
  (u 0,u 1,fun i => delta (u i) (u (i+1:ℕ)) (u (i+2:ℕ)))

def atCode (w : Code n) : ℕ → Vertex
  | 0 => w.1
  | 1 => w.2.1
  | i+2 => (if h : i < n then w.2.2 ⟨i,h⟩ else 0) +
      (atCode w (i+1) - atCode w i) + atCode w (i+1)

theorem read_encode (u : ℕ → Vertex) (n : ℕ) (i : ℕ) (hi : i ≤ n+1) :
    atCode (encode u n) i = u i := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more i ih ih' =>
    rw [atCode,ih (by omega),ih' (by omega),dite_eq_left (by omega)]
    simp [encode,delta]

theorem Loop.in_book (h : Loop m n p u) (hp : 0 < p) (hr : 1 ≤ r) :
    encode (reduce p r ∘ u) n ∈ book m n := by
  let f := reduce p r ∘ u
  have hu (i : ℕ) :
      (0 ≤ (f i).1 ∧ (f i).1 ≤ m) ∧ (0 ≤ (f i).2 ∧ (f i).2 ≤ m) :=
    ⟨reduce_range hp hr _ (h.box i).1 (h.box i).2.1,
      reduce_range hp hr _ (h.box i).2.2.1 (h.box i).2.2.2⟩
  have hs (i : ℕ) : f i ∈ starts m :=
    mem_product.mpr ⟨Finset.mem_Icc.mpr (hu i).1,Finset.mem_Icc.mpr (hu i).2⟩
  refine mem_product.mpr ⟨hs 0,mem_product.mpr ⟨hs 1,Fintype.mem_piFinset.mpr ?_⟩⟩
  intro i
  change delta (f i) (f (i+1:ℕ)) (f (i+2:ℕ)) ∈ offsets (2*m)
  have h₀ := hu i
  have h₁ := hu (i+1)
  have h₂ := hu (i+2)
  simp only [offsets,mem_product,Finset.mem_Icc,delta,Prod.fst_sub,Prod.snd_sub]
  push_cast
  constructor <;> constructor <;> omega

#print axioms read_encode
#print axioms Loop.in_book

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real

def price {n : ℕ} (w : Code n) : ℝ :=
  ∑ i, (16 + ((w.2.2 i).1:ℝ)^2 + ((w.2.2 i).2:ℝ)^2)

theorem price_nonneg (w : Code n) : 0 ≤ price w := by
  exact sum_nonneg fun _ _ => by positivity

theorem price_encode (u : ℕ → Vertex) (n : ℕ) :
    price (encode u n) = 16*(n:ℝ) + rough u n := by
  rw [price,rough,← Fin.sum_univ_eq_sum_range]
  unfold encode delta turn
  simp only [Prod.fst_sub,Prod.snd_sub,Int.cast_sub,add_assoc]
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem price_bound (hp : 0 < p) (hr : 1 ≤ r) (u : ℕ → Vertex) (n : ℕ) :
    price (encode (reduce p r ∘ u) n) ≤ 80*n + 2*r^2/p^2 * rough u n := by
  rw [price_encode]
  linarith [rough_code hp hr u n]

def test (p r : ℝ) (w : Code n) (z : Vertex) :=
  clamp (wind (expand p r ∘ atCode w) n z)

theorem test_le (p r : ℝ) (w : Code n) (z : Vertex) : |test p r w z| ≤ 1 :=
  clamp_range _

theorem test_at (u : ℕ → Vertex) (n : ℕ) (p r : ℝ) :
    test p r (encode (reduce p r ∘ u) n) = approx u n p r := by
  funext z
  unfold test approx wind
  apply congrArg clamp
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [Function.comp_apply,rounded,read_encode (reduce p r ∘ u) n i (by omega),
    read_encode (reduce p r ∘ u) n (i+1) (by omega)]

#print axioms price_nonneg
#print axioms price_encode
#print axioms price_bound
#print axioms test_le
#print axioms test_at

end NonLocalLib.Kernel.MassAssignment.Plane

namespace NonLocalLib.Kernel.MassAssignment.Plane
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open scoped Classical
open Finset
variable {a b c : Vertex} {i j : ℤ} {m : ℕ}
variable {p r : ℝ} {n k : ℕ} {u v : ℕ → Vertex}
open Real

def kernel (z : Vertex) := exp (-(16 + (z.1:ℝ)^2 + (z.2:ℝ)^2))

theorem kernel_bound (m : ℕ) : (∑ z ∈ offsets m, kernel z) ≤ 1 := by
  let f := fun i : ℤ => exp (-((i:ℝ)^2))
  have he (x y : ℤ) : kernel (x,y) = exp (-16) * (f x * f y) := by
    unfold kernel f
    rw [← exp_add,← exp_add];congr 1;ring
  let s := Finset.Icc (-(m:ℤ)) m
  have hp : 0 ≤ ∑ i ∈ s, f i := sum_nonneg fun _ _ => (exp_pos _).le
  have hq : ∑ i ∈ s, f i ≤ 4 := int_mass m
  rw [offsets,sum_product]
  simp_rw [he,← mul_sum]
  rw [← Finset.sum_mul]
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  change (∑ i ∈ s, f i) * (∑ i ∈ s, f i) ≤ _
  exact (mul_le_mul hq hq hp (by norm_num)).trans
    (by linarith [add_one_le_exp 16])

theorem kernel_prod (m n : ℕ) :
    (∑ w ∈ Fintype.piFinset (fun _ : Fin n => offsets m), ∏ i, kernel (w i)) ≤ 1 := by
  rw [← Finset.prod_univ_sum (fun _ : Fin n => offsets m) (fun _ z => kernel z)]
  exact Finset.prod_le_one₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
    (fun _ _ => kernel_bound m)

theorem starts_count (m : ℕ) : (starts m).card = (m+1)^2 := by
  rw [starts,card_product,Int.card_Icc]
  simp [sq]

theorem book_mass (m n : ℕ) :
    (∑ w ∈ book m n, exp (-price w)) ≤ ((m:ℝ)+1)^4 := by
  rw [book,sum_product]
  have he (a b : Vertex) (w : Fin n → Vertex) :
      exp (-price (n:=n) (a,b,w)) = ∏ i, kernel (w i) := by
    unfold price kernel
    rw [← sum_neg_distrib,Real.exp_sum]
  simp_rw [sum_product,he]
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,starts_count]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (kernel_prod _ _) (by positivity)) (by positivity)).trans_eq ?_
  push_cast;ring

#print axioms kernel_bound
#print axioms kernel_prod
#print axioms starts_count
#print axioms book_mass

end NonLocalLib.Kernel.MassAssignment.Plane
