module

public import NonLocalLib.Application.N18Bounds
public import NonLocalLib.Kernel.Resolvent
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N18 · Perturbing the two resolvents

Take Tₕ already extended by zero to the full space. For a shift
aI+bT let v and w solve the two systems on a fixed datum f. Only the
projected left inverse of the discrete system is needed. There is no
assumption that the two operators are simultaneously diagonalizable.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NonLocalLib.Kernel.Resolvent

namespace NonLocalLib.Application.N18Bounds.Spatial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T U P : E →L[ℝ] E} {f : E}

structure Solutions (T U P : E →L[ℝ] E) (f : E) (a b : ℝ → ℝ) where
  v : ℝ → E
  w : ℝ → E
  H : ℝ → E →L[ℝ] E
  exactEq : ∀ t ∈ Ioc (0:ℝ) 1, a t • v t + b t • T (v t) = f
  discreteEq : ∀ t ∈ Ioc (0:ℝ) 1, a t • w t + b t • U (w t) = f
  inverse : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, H t (a t • x + b t • U x) = P x

abbrev First (T U P : E →L[ℝ] E) (f : E) :=
  Solutions T U P f (fun t => t^2) (fun _ => 1)
abbrev Second (T U P : E →L[ℝ] E) (f : E) :=
  Solutions T U P f (fun _ => 1) (fun t => t^2)

namespace Solutions
variable {a b : ℝ → ℝ} (R : Solutions T U P f a b)
def difference (t : ℝ) := P (T (R.v t) - U (R.w t))

lemma perturb {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    R.difference t = a t • R.H t (T (R.v t) - U (R.v t)) := by
  have e : b t • (T (R.v t) - U (R.w t)) = a t • (R.w t - R.v t) := by
    have q := (R.exactEq t ht).trans (R.discreteEq t ht).symm
    rw [smul_sub,smul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm,add_left_comm,add_assoc] using q)
  have m := congrArg U e
  simp only [map_smul,map_sub] at m
  rw [difference,← R.inverse t ht,map_sub,m,← map_smul]
  apply congrArg (R.H t)
  simp only [smul_sub]
  abel
end Solutions

def scale (h α : ℝ) := h^(2*α)

structure Comparison (R : First T U P f) (S : Second T U P f)
    (h α η F C : ℝ) where
  neg : E → ℝ
  pos : E → ℝ
  contract : ∀ t ∈ Ioc (0:ℝ) 1, ‖P (T (R.v t))‖ ≤ F ∧ ‖P (U (R.w t))‖ ≤ F
  regular : ∀ t ∈ Ioc (0:ℝ) 1, neg (R.v t) ≤ t^(-1-α+2*η)*F
  discrete : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ‖R.H t x‖ ≤ t^(-1-α) * pos x
  elliptic : ∀ x, pos (T x - U x) ≤ C * scale h α * neg x
  ellipticL2 : ∀ x, ‖T x - U x‖ ≤ C * scale h α * ‖x‖
  second : ∀ t ∈ Ioc (0:ℝ) 1, ‖S.v t‖ ≤ F ∧ ∀ x, ‖S.H t x‖ ≤ ‖x‖

namespace Comparison

variable {R : First T U P f} {S : Second T U P f} {h α η F C : ℝ}

lemma near (D : Comparison R S h α η F C) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖R.difference t‖ ≤ 2*F := by
  have p := D.contract t ht
  rw [Solutions.difference,map_sub,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add p.1 p.2)

lemma far (D : Comparison R S h α η F C) (hh : 0 < h) (hc : 0 ≤ C)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ‖S.difference t‖ ≤ C * scale h α * F := by
  obtain ⟨v,q⟩ := D.second t ht
  rw [S.perturb ht,one_smul]
  exact (q _).trans ((D.ellipticL2 _).trans
    (mul_le_mul_of_nonneg_left v (by unfold scale; positivity)))

end Comparison
end NonLocalLib.Application.N18Bounds.Spatial
