module

public import NonLocalLib.Application.E7TailBond
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Cancellation for a quadratic moving front

Caffarelli and Vázquez (2010), arXiv:1001.0410v2, Section 5. Pair
opposite displacements against a quadratic ramp. Clip the tilt when
needed for a nonnegative coefficient, retaining a quadratic error.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

def ramp (t : ℝ) := max t 0
def quad (L t : ℝ) := L * (ramp t)^2
def speed (L t : ℝ) := 2 * L * ramp t
def load (L t w : ℝ) := w - quad L t + speed L t

theorem ramp_nonneg (t : ℝ) : 0 ≤ ramp t := le_max_right _ _

theorem quad_nonneg (hL : 0 ≤ L) (t : ℝ) : 0 ≤ quad L t :=
  mul_nonneg hL (sq_nonneg _)

theorem speed_nonneg (hL : 0 ≤ L) (t : ℝ) : 0 ≤ speed L t :=
  mul_nonneg (by positivity) (ramp_nonneg _)

theorem speed_square (L t : ℝ) : speed L t ^ 2 = 4 * L * quad L t := by
  unfold speed quad
  ring

theorem short_ramp (hL : 0 < L) (hq : quad L t ≤ L) : ramp t ≤ 1 := by
  have h := le_of_mul_le_mul_left (show L*(ramp t)^2 ≤ L*1 by simpa [quad] using hq) hL
  nlinarith only [h]

theorem quad_le_speed (hL : 0 < L) (hq : quad L t ≤ L) : quad L t ≤ speed L t := by
  have h := short_ramp hL hq
  unfold quad speed
  linarith only [mul_le_mul_of_nonneg_left (show ramp t ^ 2 ≤ 2*ramp t from by
    nlinarith only [h,ramp_nonneg t]) hL.le]

theorem live_load (hL : 0 < L) (hw : w ∈ Icc (0:ℝ) L)
    (hη : 0 ≤ η) (hx : v = excess η w (quad L t)) (hv : v ≠ 0) :
    quad L t ≤ w ∧ w ≤ load L t w ∧ speed L t ≤ load L t w ∧ load L t w ≤ 3*L := by
  have h₁ := (excess_mem hw.1 (quad_nonneg hL.le t) hη).1
  rw [← hx] at h₁
  have h₂ := excess_live hx hv
  have h₃ : quad L t ≤ w := by linarith only [h₁,h₂,hη]
  have h₄ := quad_le_speed hL (h₃.trans hw.2)
  have h₅ := short_ramp hL (h₃.trans hw.2)
  have h₆ : speed L t ≤ 2 * L := by
    rw [speed]
    exact mul_le_of_le_one_right (by positivity) h₅
  unfold load
  exact ⟨h₃, by linarith only [h₄], by linarith only [h₃],
    by linarith only [h₆,hw.2,quad_nonneg hL.le t]⟩

theorem ramp_lip (t g : ℝ) : |ramp (t+g) - ramp t| ≤ |g| := by
  unfold ramp
  rw [abs_le]
  rcases le_total 0 (t+g) with hp|hp
  · rw [max_eq_left hp]
    rcases le_total 0 t with ht|ht
    · rw [max_eq_left ht]; constructor <;> linarith [neg_le_abs g,le_abs_self g]
    rw [max_eq_right ht]; constructor <;> linarith [abs_nonneg g,le_abs_self g]
  rw [max_eq_right hp]
  rcases le_total 0 t with ht|ht
  · rw [max_eq_left ht]; constructor <;> linarith [neg_le_abs g,abs_nonneg g]
  rw [max_eq_right ht]; constructor <;> linarith [abs_nonneg g]

theorem quad_step (hL : 0 < L) (t g : ℝ) :
    quad L (t+g) - quad L t ≤ speed L t * g + L*g^2 := by
  have hh : ramp (t+g) ^ 2 ≤ ramp t ^ 2 + 2*ramp t*g + g^2 := by
    unfold ramp
    rcases le_total 0 (t+g) with h|h
    · rw [max_eq_left h]
      rcases le_total 0 t with ht|ht
      · rw [max_eq_left ht]; linarith
      rw [max_eq_right ht]
      nlinarith
    rw [max_eq_right h]
    linarith only [sq_nonneg (max t 0+g)]
  unfold quad speed
  linarith only [mul_le_mul_of_nonneg_left hh hL.le]

#print axioms ramp_nonneg
#print axioms quad_nonneg
#print axioms speed_nonneg
#print axioms speed_square
#print axioms short_ramp
#print axioms quad_le_speed
#print axioms live_load
#print axioms ramp_lip
#print axioms quad_step

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

def tax (c k : ℝ) := c^2/k
def tilt (c k L t g : ℝ) := max (-(k*quad L t)) (c*speed L t*g)
def flat (c k L η t g : ℝ) := k*(quad L t+η)+tilt c k L t g

theorem flat_nonneg (hk : 0 < k) (hη : 0 ≤ η) (c L t g : ℝ) :
    0 ≤ flat c k L η t g := by
  unfold flat tilt
  linarith only [mul_nonneg hk.le hη,le_max_left (-(k*quad L t)) (c*speed L t*g)]

theorem tilt_lower (c k L t g : ℝ) :
    c*speed L t*g ≤ tilt c k L t g := le_max_right _ _

theorem tilt_upper (hk : 0 < k) (hL : 0 < L) (c t g : ℝ) :
    tilt c k L t g ≤ c*speed L t*g + tax c k*L*g^2 := by
  unfold tilt
  refine max_le ?_ (le_add_of_nonneg_right (by unfold tax; positivity))
  unfold tax quad speed
  field_simp
  linarith only [sq_nonneg (k * ramp t+c*g)]

theorem tilt_abs (hk : 0 < k) (hc : 0 < c) (hL : 0 < L) (t g : ℝ) :
    |tilt c k L t g| ≤ c*speed L t*|g| := by
  have h := speed_nonneg hL.le t
  have ha : |c*speed L t*g| = c*speed L t*|g| :=
    by rw [abs_mul,abs_of_nonneg (mul_nonneg hc.le h)]
  rw [← ha,abs_le]
  refine ⟨(neg_abs_le _).trans (tilt_lower _ _ _ _ _),?_⟩
  exact max_le ((neg_nonpos.mpr (mul_nonneg hk.le (quad_nonneg hL.le _))).trans
    (abs_nonneg _)) (le_abs_self _)

theorem speed_shift (hL : 0 < L) (t g : ℝ) :
    (speed L (t-g)-speed L t)*g ≤ 2*L*g^2 := by
  have hh := ramp_lip t (-g)
  rw [← sub_eq_add_neg,abs_neg] at hh
  unfold speed
  rw [← mul_sub,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ |(ramp (t-g)-ramp t)*g| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])

theorem flat_change (hk : 0 < k) (hc : 0 < c) (hL : 0 < L) (η t g : ℝ) :
    flat c k L η (t-g) g - flat c k L η t g ≤
      -(k*speed L t*g) + (k+2*c+tax c k)*L*g^2 := by
  have h := quad_step hL t (-g)
  rw [← sub_eq_add_neg,neg_sq] at h
  unfold flat
  linarith only [mul_le_mul_of_nonneg_left h hk.le,tilt_lower c k L t g,
    tilt_upper hk hL c (t-g) g,mul_le_mul_of_nonneg_left (speed_shift hL t g) hc.le]

#print axioms flat_nonneg
#print axioms tilt_lower
#print axioms tilt_upper
#print axioms tilt_abs
#print axioms speed_shift
#print axioms flat_change

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

def faceFlux (c k L η t g v : ℝ) :=
  (k*(quad L t + η) + c*speed L t*g + 2*k*v/3) * v^2

def clipped (c k L η t g v : ℝ) := flat c k L η t g + 2*k*v/3

def cell (c k L η t g v : ℝ) :=
  flat c k L η t g * v^3/3 + k*v^4/6

def transferCell (c k L η t g v n : ℝ) :=
  cell c k L η t g n - cell c k L η (t-g) g v

def cellCost (c k L η t g v w : ℝ) :=
  (clipped c k L η t g v * (quad L (t+g)-quad L t) +
    (flat c k L η (t-g) g - flat c k L η t g)*v/3 +
    tax c k*L*g^2*w) * v^2

theorem tangent_flux (hk : 0 < k) (hη : 0 ≤ η)
    (hx : v = excess η w (quad L t)) (hy : n = excess η m (quad L (t+g))) (c : ℝ) :
    (clipped c k L η t g v * v^2) * (m-w) ≤
      (clipped c k L η t g v * v^2) * (quad L (t+g)-quad L t) +
        (cell c k L η t g n - cell c k L η t g v) := by
  let a := flat c k L η t g / k - (quad L t + η)
  have eq : face 0 k a η (quad L t) 0 = flat c k L η t g := by
    unfold face a
    field_simp
    ring
  have h := cell_flux (eq.symm ▸ flat_nonneg hk hη c L t g :
    0 ≤ face 0 k a η (quad L t) 0) hk.le hx hy
  simpa only [localFlux,eq,potential,clipped,cell] using h

theorem extra_cost (hk : 0 < k) (hL : 0 < L) (hw : 0 ≤ w) (hm : 0 ≤ m) (c η t g v : ℝ) :
    faceFlux c k L η t g v * (m-w) ≤
      clipped c k L η t g v * v^2 * (m-w) + tax c k*L*g^2*w*v^2 := by
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tilt_upper hk hL c t g) hw) (sq_nonneg v)
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (tilt_lower c k L t g) hm) (sq_nonneg v)
  unfold faceFlux clipped flat
  linarith only [ht,hb]

theorem one_bond (hk : 0 < k) (hL : 0 < L) (hη : 0 ≤ η)
    (hw : 0 ≤ w) (hm : 0 ≤ m)
    (hx : v = excess η w (quad L t)) (hy : n = excess η m (quad L (t+g))) (c : ℝ) :
    faceFlux c k L η t g v * (m-w) ≤
      transferCell c k L η t g v n + cellCost c k L η t g v w := by
  refine (extra_cost hk hL hw hm c η t g v).trans ?_
  apply (add_le_add_left (tangent_flux hk hη hx hy c) _).trans_eq
  unfold transferCell cellCost cell
  ring

#print axioms tangent_flux
#print axioms extra_cost
#print axioms one_bond

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

def baseValue (k L η t v : ℝ) := k*(quad L t+η) + 2*k*v/3

theorem base_le (hk : 0 < k) (hv : 0 ≤ v) (heq : w = quad L t + η + v) :
    baseValue k L η t v ≤ k*w := by
  rw [heq,baseValue]
  linarith only [mul_nonneg hk.le hv]

theorem tilt_cross (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hq : quad L t ≤ w) (g : ℝ) :
    tilt c k L t g * (speed L t * g) ≤ 4*c*L*w*g^2 := by
  have hd := speed_nonneg hL.le t
  calc
    _ ≤ |tilt c k L t g * (speed L t * g)| := le_abs_self _
    _ ≤ c * speed L t * |g| * (speed L t * |g|) := by
      rw [abs_mul,abs_mul (speed L t),abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_right (tilt_abs hk hc hL t g) (by positivity)
    _ = c * (speed L t)^2 * g^2 := by rw [← sq_abs g]; ring
    _ ≤ _ := by
      rw [speed_square]
      linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq
        (show 0 ≤ c*L by positivity)) (sq_nonneg g)]

theorem clipped_le (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hv : 0 ≤ v) (heq : w = quad L t + η + v)
    (hw : w ≤ F) (hd : speed L t ≤ F) (hg : |g| ≤ 1) :
    clipped c k L η t g v ≤ (k+c)*F := by
  have ha := (le_abs_self _).trans (tilt_abs hk hc hL t g)
  have hh := mul_le_of_le_one_right
    (mul_nonneg hc.le (speed_nonneg hL.le t)) hg
  have h₁ := (base_le hk hv heq).trans (mul_le_mul_of_nonneg_left hw hk.le)
  have h₂ := (ha.trans hh).trans (mul_le_mul_of_nonneg_left hd hc.le)
  unfold clipped flat
  unfold baseValue at h₁
  linarith only [h₁,h₂]

theorem clipped_change (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hη : 0 ≤ η) (hv : 0 ≤ v) (heq : w = quad L t + η + v)
    (hw : w ≤ F) (hd : speed L t ≤ F) (hg : |g| ≤ 1) :
    clipped c k L η t g v * (quad L (t+g)-quad L t) ≤
      baseValue k L η t v * (speed L t*g) + (k+5*c)*F*L*g^2 := by
  have hp : 0 ≤ clipped c k L η t g v :=
    add_nonneg (flat_nonneg hk hη _ _ _ _) (by positivity)
  have hl := mul_le_mul_of_nonneg_right (clipped_le hc hk hL hv heq hw hd hg)
    (show 0 ≤ L*g^2 by positivity)
  have h₁ := mul_le_mul_of_nonneg_left (quad_step hL t g) hp
  have h₂ := tilt_cross hc hk hL (show quad L t ≤ F by
    linarith only [heq,hη,hv,hw]) g
  unfold clipped flat at hl h₁ ⊢
  unfold baseValue
  linarith only [hl,h₁,h₂]

#print axioms base_le
#print axioms tilt_cross
#print axioms clipped_le
#print axioms clipped_change

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

def localNumber (c k : ℝ) := k+5*c+(k+2*c+tax c k)/3+tax c k

def pairNumber (c k : ℝ) := 2*localNumber c k + 2*(k+c)

theorem pairNumber_both (hc : 0 < c) (hk : 0 < k) :
    2*localNumber c k ≤ pairNumber c k ∧ 2*(k+c) ≤ pairNumber c k := by
  unfold pairNumber localNumber tax
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

theorem pairNumber_pos (hc : 0 < c) (hk : 0 < k) : 0 < pairNumber c k :=
  (show (0:ℝ) < 2*(k+c) by positivity).trans_le (pairNumber_both hc hk).2

theorem cost_single (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hη : 0 ≤ η) (hv : 0 ≤ v) (heq : w = quad L t + η + v)
    (hw : w ≤ F) (hd : speed L t ≤ F) (hg : |g| ≤ 1) :
    cellCost c k L η t g v w ≤
      ((baseValue k L η t v - k*v/3)*speed L t*g + localNumber c k*F*L*g^2)*v^2 := by
  have h₁ := clipped_change hc hk hL hη hv heq hw hd hg
  have h₂ := mul_le_mul_of_nonneg_right (flat_change hk hc hL η t g) hv
  have h₃ := mul_le_mul_of_nonneg_left hw (show 0 ≤ tax c k*L*g^2 by unfold tax; positivity)
  have hv' : v ≤ F := by linarith only [hw,heq,hη,quad_nonneg hL.le t]
  have h₄ := mul_le_mul_of_nonneg_left hv'
    (show 0 ≤ (k+2*c+tax c k)*L*g^2 by unfold tax; positivity)
  unfold cellCost
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
  unfold localNumber
  linarith only [h₁,h₂,h₃,h₄]

theorem cost_pair (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hη : 0 ≤ η) (hw : w ∈ Icc (0:ℝ) L)
    (hx : v = excess η w (quad L t)) (hg : |g| ≤ 1) :
    cellCost c k L η t g v w + cellCost c k L η t (-g) v w ≤
      pairNumber c k*L*g^2*(load L t w*v^2) := by
  by_cases hv : v = 0
  · simp [hv,cellCost]
  obtain ⟨_,h₁,h₂,_⟩ := live_load hL hw hη hx hv
  have hv' : 0 ≤ v := hx.symm ▸ (excess_mem hw.1 (quad_nonneg hL.le _) hη).1
  have hp := cost_single hc hk hL hη hv' (excess_live hx hv) h₁ h₂ hg
  have hn := cost_single hc hk hL hη hv' (excess_live hx hv) h₁ h₂
    (show |-g| ≤ 1 by rwa [abs_neg])
  have hf := hw.1.trans h₁
  have ht := mul_le_mul_of_nonneg_right (pairNumber_both hc hk).1
    (show 0 ≤ L*g^2*(load L t w*v^2) by positivity)
  linarith only [hp,hn,ht]

#print axioms pairNumber_both
#print axioms pairNumber_pos
#print axioms cost_single
#print axioms cost_pair

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

def turn (c k L η t g v w l j : ℝ) :=
  k * stroke 0 η (quad L t) v * (l+j-2*w) + c*(speed L t*v^2)*g*(l-j)

theorem turn_expand :
    turn c k L η t g v w l j =
      faceFlux c k L η t g v * (l-w) + faceFlux c k L η t (-g) v * (j-w) := by
  unfold turn stroke faceFlux
  ring

theorem load_mem (hL : 0 < L) (hη : 0 ≤ η) (hw : w ∈ Icc (0:ℝ) L)
    (hx : v = excess η w (quad L t)) :
    load L t w*v^2 ∈ Icc (0:ℝ) (3*L*v^2) := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨_,h₁,_,h₂⟩ := live_load hL hw hη hx hv
  exact ⟨mul_nonneg (hw.1.trans h₁) (sq_nonneg _),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)⟩

theorem far_side (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hη : 0 ≤ η) (hw : w ∈ Icc (0:ℝ) L) (hx : v = excess η w (quad L t)) (hv : v ≠ 0)
    (hR : 1 ≤ R) (hg : |g| ≤ R) :
    faceFlux c k L η t g v ≤ (k+c)*R*(load L t w*v^2) := by
  obtain ⟨_,h₁,h₂,_⟩ := live_load hL hw hη hx hv
  have hv' : 0 ≤ v := hx.symm ▸ (excess_mem hw.1 (quad_nonneg hL.le _) hη).1
  have h₃ := (base_le hk hv' (excess_live hx hv)).trans (mul_le_mul_of_nonneg_left h₁ hk.le)
  have h₄ := le_mul_of_one_le_right (mul_nonneg hk.le (hw.1.trans h₁)) hR
  have h₅ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    ((le_abs_self g).trans hg) (speed_nonneg hL.le t)).trans
    (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hR))) hc.le
  rw [faceFlux,← mul_assoc ((k+c)*R)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg v)
  unfold baseValue at h₃
  linarith only [h₃,h₄,h₅]

theorem far_turn (hc : 0 < c) (hk : 0 < k) (hL : 0 < L)
    (hη : 0 ≤ η) (hw : w ∈ Icc (0:ℝ) L) (hx : v = excess η w (quad L t))
    (hR : 1 ≤ R) (hg : |g| ≤ R) (hl : 0 ≤ l) (hj : 0 ≤ j) :
    turn c k L η t g v w l j ≤ (k+c)*R*(load L t w*v^2)*(l+j) := by
  by_cases hv : v = 0
  · simp [hv,turn,stroke]
  have h₁ := mul_le_mul_of_nonneg_right (far_side hc hk hL hη hw hx hv hR hg) hl
  have h₂ := mul_le_mul_of_nonneg_right (far_side hc hk hL hη hw hx hv hR
    (show |-g| ≤ R by rwa [abs_neg])) hj
  have hv' : 0 ≤ v := hx.symm ▸ (excess_mem hw.1 (quad_nonneg hL.le _) hη).1
  have hq := quad_nonneg hL.le t
  have hw' := hw.1
  have hh : 0 ≤ (k*(quad L t+η)+2*k*v/3)*v^2*w := by positivity
  rw [turn_expand]
  unfold faceFlux at h₁ h₂ ⊢
  linarith only [h₁,h₂,hh]

#print axioms turn_expand
#print axioms load_mem
#print axioms far_side
#print axioms far_turn

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
