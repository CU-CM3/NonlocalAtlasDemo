module

public import NonLocalLib.Application.E7FifthExponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Cubic excess on short and long bonds

Caffarelli and Vázquez (2010), Section 4. Use exponential planes in
all directions. The cubic positive part gives a compact spatial test
after adding a positive margin. The far field uses the mass bound.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

/-- q is the exponential and η a positive spatially constant lift. -/
def excess (η w q : ℝ) := max (w-(q+η)) 0

def face (c k μ η q g : ℝ) := k * (q+η+μ) + c*q*g

def potential (c k μ η q g v : ℝ) :=
  face c k μ η q g * v^3/3 + k*v^4/6

def localFlux (c k μ η q g v : ℝ) :=
  (face c k μ η q g + 2*k*v/3) * v^2

theorem cube_tangent (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v^2 * (w-v) ≤ (w^3-v^3)/3 := by
  linarith only [mul_nonneg (sq_nonneg (w-v)) (add_nonneg hw (show 0 ≤ 2*v by positivity))]

theorem fourth_tangent (hv : 0 ≤ v) (hw : 0 ≤ w) :
    v^3 * (w-v) ≤ (w^4-v^4)/4 := by
  linarith only [mul_nonneg (sq_nonneg (w-v)) (show 0 ≤ w^2+2*w*v+3*v^2 by positivity)]

theorem cell_flux (hd : 0 ≤ face c k μ η q g) (hk : 0 ≤ k)
    (hx : v = excess η w q) (hy : n = excess η m Q) :
    localFlux c k μ η q g v * (m-w) ≤
      localFlux c k μ η q g v * (Q-q) +
        (potential c k μ η q g n - potential c k μ η q g v) := by
  have hv : 0 ≤ v := hx.symm ▸ le_max_right _ _
  have hn : 0 ≤ n := hy.symm ▸ le_max_right _ _
  rcases hv.eq_or_lt with h | h
  · rw [← h]
    simp only [localFlux,potential,zero_pow (by decide : 2 ≠ (0:ℕ)),
      zero_pow (by decide : 3 ≠ (0:ℕ)),zero_pow (by decide : 4 ≠ (0:ℕ)),
      mul_zero,zero_mul,zero_div,zero_add,sub_zero]
    positivity
  have hw : v = w-(q+η) := by
    rw [hx,excess,max_eq_left]
    by_contra! h'
    rw [hx,excess,max_eq_right h'.le] at h
    exact lt_irrefl _ h
  have hm : m-(Q+η) ≤ n := hy.symm ▸ le_max_left _ _
  have hp : 0 ≤ localFlux c k μ η q g v := by unfold localFlux; positivity
  calc
    _ ≤ localFlux c k μ η q g v * (Q-q + (n-v)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm,hw]) hp
    _ = localFlux c k μ η q g v * (Q-q) +
        (face c k μ η q g * (v^2*(n-v)) + 2*k/3*(v^3*(n-v))) := by
      unfold localFlux; ring
    _ ≤ _ := by
      gcongr
      unfold potential
      linarith only [mul_le_mul_of_nonneg_left (cube_tangent hv hn) hd,
        mul_le_mul_of_nonneg_left (fourth_tangent hv hn) hk]

#print axioms cube_tangent
#print axioms fourth_tangent
#print axioms cell_flux

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

def pickup (c k μ η q g v : ℝ) :=
  potential c k μ η (q*exp (-g)) g v

def charge (c k μ η q g v : ℝ) :=
  localFlux c k μ η q g v * (q*exp g-q) +
    (pickup c k μ η q g v - potential c k μ η q g v)

def bill (c k : ℝ) := 4*k+2*c

theorem face_pos (hk : 0 ≤ k) (hq : 0 ≤ q) (hm : 0 ≤ μ) (he : 0 ≤ η)
    (hg : |c*g| ≤ k) : 0 ≤ face c k μ η q g := by
  unfold face
  linarith only [mul_nonneg hk he,mul_nonneg hk hm,
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hg) hq]

theorem shift_charge (hk : 0 ≤ k) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hm : 0 ≤ μ) (he : 0 ≤ η) (hv : 0 ≤ v)
    (h₁ : |g| ≤ 1) :
    charge c k μ η q g v + charge c k μ η q (-g) v ≤
      (2*k*(q+η+μ+2*v/3)*q + 4*c*q^2 + 2*k*q*v/3)*v^2*g^2 := by
  have hpos : 0 ≤ k*(q+η+μ+2*v/3)*q*v^2 + k*q*v^3/3 := by positivity
  have hplus := Real.abs_exp_sub_one_sub_id_le h₁
  have hminus := Real.abs_exp_sub_one_sub_id_le (show |-g| ≤ 1 by rwa [abs_neg])
  rw [neg_sq] at hminus
  have hsum : exp g + exp (-g) - 2 ≤ 2*g^2 := by
    linarith only [(le_abs_self _).trans hplus,(le_abs_self _).trans hminus]
  have hdiff : g*(exp g-exp (-g)) ≤ 4*g^2 := by
    have h : |exp g-exp (-g)| ≤ 4*|g| := by
      have hee : g^2 ≤ |g| := by nlinarith [sq_abs g,abs_nonneg g]
      rw [abs_le]
      constructor <;> linarith only [hee,neg_le_abs g,le_abs_self g,
        (le_abs_self _).trans hplus,(neg_le_abs _).trans hplus,
        (le_abs_self _).trans hminus,(neg_le_abs _).trans hminus]
    apply (le_abs_self _).trans
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg g),sq_abs g]
  have hsign : 0 ≤ g*(exp g-exp (-g)) := by
    rcases le_total 0 g with hh|hh
    · exact mul_nonneg hh (sub_nonneg.mpr (exp_le_exp.mpr (by linarith only [hh])))
    · exact mul_nonneg_of_nonpos_of_nonpos hh
        (sub_nonpos.mpr (exp_le_exp.mpr (by linarith only [hh])))
  unfold charge pickup localFlux potential face
  rw [neg_neg]
  linarith only [mul_le_mul_of_nonneg_left hsum hpos,
    mul_le_mul_of_nonneg_left hdiff (show 0 ≤ c*q^2*v^2 by positivity),
    mul_nonneg (show 0 ≤ c*q*v^3/3 by positivity) hsign]

#print axioms face_pos
#print axioms shift_charge

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

theorem excess_mem (hw : 0 ≤ w) (hq : 0 ≤ q) (he : 0 ≤ η) :
    excess η w q ∈ Icc 0 w :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (add_nonneg hq he)) hw⟩

theorem excess_live (hx : v = excess η w q) (hv : v ≠ 0) : w = q+η+v := by
  unfold excess at hx
  have hh : 0 ≤ w-(q+η) := by
    by_contra! h
    exact hv (hx.trans (max_eq_right h.le))
  rw [max_eq_left hh] at hx
  linarith only [hx]

theorem charge_pair (hk : 0 ≤ k) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (hm : μ ∈ Icc 0 η) (hw : w ∈ Icc 0 L) (hx : v = excess η w q)
    (hg : |g| ≤ 1) :
    charge c k μ η q g v + charge c k μ η q (-g) v ≤
      2*bill c k * L * (w*v^2) * g^2 := by
  by_cases hv : v = 0
  · simp [hv,charge,localFlux,pickup,potential]
  have he := hm.1.trans hm.2
  have hv' : v ∈ Icc 0 w := hx.symm ▸ excess_mem hw.1 hq he
  apply (shift_charge hk hc hq hm.1 he hv'.1 hg).trans
  have hw' := excess_live hx hv
  have h₁ : (q+η+μ+2*v/3)*q ≤ 2*w*L := by
    have : q ≤ L := by linarith only [hw',hv'.1,he,hw.2]
    exact mul_le_mul (by linarith only [hw',hm.2,hv'.1,he,hq]) this hq
      (mul_nonneg (by norm_num) hw.1)
  have h₂ : q^2 ≤ w*L := by
    have : q ≤ w := by linarith only [hw',hv'.1,he]
    rw [sq]
    exact mul_le_mul this (this.trans hw.2) hq hw.1
  have h₃ : q*v ≤ w*L := by
    exact mul_le_mul (by linarith only [hw',hv'.1,he]) (hv'.2.trans hw.2) hv'.1 hw.1
  have h₄ : 2*k*(q+η+μ+2*v/3)*q + 4*c*q^2 + 2*k*q*v/3 ≤ 2*bill c k * L*w := by
    unfold bill
    linarith only [mul_le_mul_of_nonneg_left h₁ hk, mul_le_mul_of_nonneg_left h₂ hc,
      mul_le_mul_of_nonneg_left h₃ hk,
      mul_nonneg hk (mul_nonneg hw.1 (hw.1.trans hw.2))]
  rw [← mul_assoc _ w (v^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)) (sq_nonneg _)

def moved (c k μ η q g v n : ℝ) :=
  potential c k μ η q g n - pickup c k μ η q g v

theorem local_step (hk : 0 ≤ k) (hq : 0 ≤ q) (hm : μ ∈ Icc 0 η)
    (hx : v = excess η w q) (hy : n = excess η m (q*exp g)) (hg : |c*g| ≤ k) :
    localFlux c k μ η q g v * (m-w) ≤
      moved c k μ η q g v n + charge c k μ η q g v := by
  have h := cell_flux (face_pos hk hq hm.1 (hm.1.trans hm.2) hg) hk hx hy
  unfold moved charge
  linarith only [h]

#print axioms excess_mem
#print axioms excess_live
#print axioms charge_pair
#print axioms local_step

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

def stroke (μ η q v : ℝ) := (q+η+μ+2*v/3)*v^2

def push (q v : ℝ) := q*v^2

def turns (c k μ η q g v w l j : ℝ) :=
  k * stroke μ η q v * (l+j-2*w) + c * push q v * g * (l-j)

variable {l j f : ℝ}

theorem turns_eq :
    turns c k μ η q g v w l j =
      localFlux c k μ η q g v * (l-w) + localFlux c k μ η q (-g) v * (j-w) := by
  unfold turns stroke push localFlux face
  ring

theorem far_cost_nonneg (hc : 0 < c) (hk : 0 < k) (ha : 0 < a) (hr : 0 < r) (α : ℝ) :
    0 ≤ farCost α c k a r := by unfold farCost; positivity

theorem turns_far (hc : 0 < c) (hk : 0 < k) (ha : 0 < a)
    (hq : 0 < q) (hm : μ ∈ Icc 0 η) (hx : v = excess η w q)
    (hw : 0 ≤ w) (hr : 0 < r) (ho : 1 ≤ α) (ht : r ≤ t)
    (hg : |g| ≤ a*t) (hl : 0 ≤ l) (hj : 0 ≤ j) :
    t^(-α) * turns c k μ η q g v w l j ≤
      w*v^2 * (farCost α c k a r * (l+j)) := by
  by_cases hv : v = 0
  · simp [hv,turns,push,stroke]
  have he := hm.1.trans hm.2
  have hv' : 0 ≤ v := hx.symm ▸ (excess_mem hw hq.le he).1
  have hw' := excess_live hx hv
  let f := q+η+2*v/3
  have hf : 0 < f := by unfold f; positivity
  have hqf : q ≤ f := by unfold f; linarith only [hv',he]
  have hfw : f ≤ w := by unfold f; linarith only [hw',hv']
  have hμ : μ ∈ Icc 0 f := ⟨hm.1,by unfold f; linarith only [hm.2,hv',hq]⟩
  have ht' := hr.trans_le ht
  have hgf : |q*g| ≤ a*f*t := by
    rw [abs_mul,abs_of_pos hq]
    apply (mul_le_mul_of_nonneg_left hg hq.le).trans
    rw [mul_left_comm,← mul_assoc]
    gcongr
  have hp := pair_far hc hk ha hf hμ hr ho ht hgf hl hj
  have heq : turns c k μ η q g v w l j ≤ pair c k μ f (q*g) l j * v^2 := by
    have hb : 0 ≤ k*(f+μ)*v^2 := by have := hm.1; positivity
    unfold turns stroke push pair
    unfold f at hb hfw ⊢
    linarith only [mul_le_mul_of_nonneg_left hfw hb]
  calc
    _ ≤ t^(-α) * (pair c k μ f (q*g) l j * v^2) :=
      mul_le_mul_of_nonneg_left heq (by positivity)
    _ = (t^(-α) * pair c k μ f (q*g) l j) * v^2 := by ring
    _ ≤ (w*(farCost α c k a r*(l+j)))*v^2 :=
      mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_right hfw
        (mul_nonneg (far_cost_nonneg hc hk ha hr _) (add_nonneg hl hj)))) (sq_nonneg _)
    _ = _ := by ring

#print axioms turns_eq
#print axioms far_cost_nonneg
#print axioms turns_far

end NonLocalLib.Application.E7Fifth.Viscous
