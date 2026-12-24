module

public import NonLocalLib.Application.M1GridTransform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# M1 · Real Fourier multipliers and the discrete energy pairing

Du, Ju, Li and Qiao (2018), §3, PDF pp. 6–8.
Conjugate symmetry is checked before returning to real grid functions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic
open NonLocalLib.Kernel.DoubleWell
open scoped ComplexConjugate
variable {M N : ℕ} [NeZero M] [NeZero N]

def act (w x : Field M N) (i : Site M N) :=
  (synthesize (fun k => (w k:ℂ) * F x k) i).re

lemma F_act (w : Field M N) (h : Function.Even w) (x : Field M N) (k : Site M N) :
    F (act w x) k = (w k:ℂ) * F x k := by
  let g := fun l => (w l:ℂ) * F x l
  have hg (l) : g (-l) = conj (g l) := by simp [g,h l,F_neg]
  have e : (fun i => (act w x i : ℂ)) = synthesize g := funext (synthesize_real g hg)
  rw [F,e,analyze_synthesize]

def multiplier (w : Field M N) (h : Function.Even w) : Field M N →ₗ[ℝ] Field M N where
  toFun := act w
  map_add' x y := by
    apply F_injective
    funext k
    rw [F_add, F_act w h, F_act w h, F_act w h,F_add,mul_add]
  map_smul' c x := by
    apply F_injective
    funext k
    change F (act w (c • x)) k = F (c • act w x) k
    rw [F_smul, F_act w h,F_act w h,F_smul,mul_left_comm]

lemma F_multiplier (w : Field M N) (h : Function.Even w) (x : Field M N) (k : Site M N) :
    F (multiplier w h x) k = (w k:ℂ) * F x k := F_act w h x k

lemma synthesize_dot (f : Modes M N) (y : Field M N) :
    (∑ i, synthesize f i * (y i:ℂ)) =
      (normFactor M N:ℂ) * ∑ k, f k * conj (F y k) := by
  simp only [synthesize_sum,F_sum,map_sum,map_mul,Complex.conj_ofReal,
    mul_assoc,← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem multiplier_dot (w : Field M N) (h : Function.Even w) (x y : Field M N) :
    dot (multiplier w h x) y = normFactor M N *
      ∑ k, w k * ((F x k).re * (F y k).re + (F x k).im * (F y k).im) := by
  have e := congrArg Complex.re (synthesize_dot (fun k => (w k:ℂ) * F x k) y)
  simp only [Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re,Complex.conj_im,Complex.conj_re,mul_zero,zero_mul,add_zero,
    sub_zero,mul_neg,sub_neg_eq_add] at e
  rw [dot]
  refine e.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma symmetric (w : Field M N) (h : Function.Even w) (x y : Field M N) :
    dot (multiplier w h x) y = dot (multiplier w h y) x := by
  rw [multiplier_dot,multiplier_dot]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma positive (w : Field M N) (h : Function.Even w) (hw : ∀ k, 0 ≤ w k)
    (x : Field M N) : 0 ≤ dot (multiplier w h x) x := by
  rw [multiplier_dot]
  exact mul_nonneg (by unfold normFactor; positivity) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (hw k) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

lemma dissipative (w : Field M N) (h : Function.Even w) (hw : ∀ k, w k ≤ 0)
    (x : Field M N) : dot x (multiplier w h x) ≤ 0 := by
  rw [show dot x (multiplier w h x) = dot (multiplier w h x) x by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _, multiplier_dot]
  exact mul_nonpos_of_nonneg_of_nonpos (by unfold normFactor; positivity)
    (Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonpos_of_nonneg (hw k) (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)))

lemma commute (w v : Field M N) (h : Function.Even w) (g : Function.Even v) (x : Field M N) :
    multiplier w h (multiplier v g x) = multiplier v g (multiplier w h x) := by
  apply F_injective
  funext k
  simp only [F_multiplier]
  ring

#print axioms multiplier_dot
#print axioms positive
#print axioms dissipative

end NonLocalLib.Application.M1.Periodic
