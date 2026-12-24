module

public import NonLocalLib.Application.S12InterpolationJet
public import NonLocalLib.Application.S12InterpolationTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Propagation of errors through untouched axes

Positive partition-of-unity weights keep the previous
error bound. Each additional coordinate contributes only
its scalar value error. We work with a common upper
bound Hmax for the directional steps.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι]
variable {h x : ι → ℝ} {i j : ι} {u v : ScalarMap ι}

variable {B Hmax K : ℝ} {s : List ι}

structure Mesh (h : ι → ℝ) (Hmax : ℝ) : Prop where
  pos : ∀ i, 0 < h i
  upper : ∀ i, h i ≤ Hmax

omit [DecidableEq ι] in
theorem Mesh.sq (m : Mesh h Hmax) (i : ι) : h i ^ 2 ≤ Hmax^2 :=
  pow_le_pow_left₀ (m.pos i).le (m.upper i) _

def Twice (u : ScalarMap ι) : Prop :=
  ∀ i, Partial i u (PD i u) ∧ Partial i (PD i u) (PD i (PD i u))

omit [DecidableEq ι] in
theorem pair_error {w : ScalarMap ι} {A C : ℝ} (a : BoundedBy (u-v) A)
    (b : BoundedBy (v-w) B) (le : A+B ≤ C) : BoundedBy (u-w) C := by
  intro x
  exact (abs_sub_le (u x) (v x) (w x)).trans ((add_le_add (a x) (b x)).trans le)

omit [DecidableEq ι] in
theorem BoundedBy.mono (a : BoundedBy u B) (le : B ≤ K) : BoundedBy u K :=
  fun x => (a x).trans le

theorem BoundedBy.lift (a : BoundedBy (u-v) B) (h : ι → ℝ) (i : ι) :
    BoundedBy (V h i u - V h i v) B := by
  rw [← V_sub]
  exact fun x => stable (h i) (f := line i (u-v) x) (fun _ => a _) (x i)

theorem propagate (m : Mesh h Hmax) (hb : 0 ≤ B) (r : Twice u) (b : Order2 u B)
    (e : BoundedBy (v-u) (K*B*Hmax^2)) (s : List ι) :
    BoundedBy (tensor h s v - u) ((K+4*s.length)*B*Hmax^2) := by
  induction s with
  | nil => simpa only [tensor,List.length_nil,Nat.cast_zero,mul_zero,add_zero] using e
  | cons i s ih =>
    rw [tensor]
    apply pair_error (ih.lift h i) (estimate_V (m.pos i) (r i).1 (r i).2 hb (b i i))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left (m.sq i) (by positivity : 0 ≤ 4*B)]

def constant (s : List ι) : ℝ := 80+4*s.length

theorem assemble (m : Mesh h Hmax) (hb : 0 ≤ B) (r : Twice u) (b : Order2 u B)
    (e : BoundedBy (v-u) (80*B*Hmax^2)) {t : List ι} (le : t.length ≤ s.length) :
    BoundedBy (tensor h t v - u) (constant s*B*Hmax^2) := by
  apply (propagate m hb r b e t).mono
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hb
  unfold constant
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)) _

#print axioms propagate

end NonLocalLib.Application.S12.Interpolation
