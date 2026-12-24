module

public import NonLocalLib.Application.M5Propagation
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel NonLocalLib.Kernel.TimeStep
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.M5.Accuracy

/-!
# M5 · The reflected stencil on smooth extensions

On each axis the two neighboring values are taken from a smooth
extension of the exact solution. They can coincide at the boundary.
Cancellation of the odd Taylor terms is proved by applying the mean
value estimate four times to an even difference.
-/

variable {ι : Type*} {T A M τ dx dy : ℝ} {N : ℕ}

structure Axis (h M : ℝ) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  a : ℝ → ℝ
  b : ℝ → ℝ
  c : ℝ → ℝ
  df : ∀ t ∈ Icc (-h) h, HasDerivAt f (g t) t
  dg : ∀ t ∈ Icc (-h) h, HasDerivAt g (a t) t
  da : ∀ t ∈ Icc (-h) h, HasDerivAt a (b t) t
  db : ∀ t ∈ Icc (-h) h, HasDerivAt b (c t) t
  cap : ∀ t ∈ Icc (-h) h, |c t| ≤ M

namespace Axis

variable {h : ℝ} (z : Axis h M)

private theorem integrate {x v : ℝ → ℝ} {L : ℝ}
    (d : ∀ t ∈ Icc 0 h, HasDerivAt x (v t) t)
    (b : ∀ t ∈ Icc 0 h, |v t| ≤ L) (p : 0 ≤ L) (zero : x 0 = 0) :
    ∀ t ∈ Icc 0 h, |x t| ≤ L*h := by
  intro t ht
  have e := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s hs => (d s hs).hasDerivWithinAt (s := Icc 0 h))
    (fun s hs => by simpa only [Real.norm_eq_abs] using b s (Ico_subset_Icc_self hs)) t ht
  rw [Real.norm_eq_abs,zero,sub_zero,sub_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_left ht.2 p)

private theorem reflect {x v : ℝ → ℝ}
    (d : ∀ t ∈ Icc (-h) h, HasDerivAt x (v t) t) (t : ℝ) (ht : t ∈ Icc 0 h) :
    HasDerivAt (fun s => x (-s)) (-v (-t)) t := by
  have m : -t ∈ Icc (-h) h := ⟨neg_le_neg ht.2, (neg_nonpos.mpr ht.1).trans (ht.1.trans ht.2)⟩
  simpa [Function.comp_def] using (d (-t) m).comp t (hasDerivAt_id' t).neg

theorem central (hp : 0 < h) (mp : 0 ≤ M) :
    |z.a 0 - (z.f (-h) + z.f h - 2*z.f 0)/h^2| ≤ 2*M*h^2 := by
  let y (r : ℝ) := z.f r + z.f (-r) - 2*z.f 0 - r^2*z.a 0
  let v (r : ℝ) := z.g r - z.g (-r) - 2*r*z.a 0
  let a (r : ℝ) := z.a r + z.a (-r) - 2*z.a 0
  let b (r : ℝ) := z.b r - z.b (-r)
  let c (r : ℝ) := z.c r + z.c (-r)
  have inc : Icc 0 h ⊆ Icc (-h) h := Icc_subset_Icc_left (neg_nonpos.mpr hp.le)
  have dy (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt y (v t) t := by
    have j : HasDerivAt (fun r => r^2*z.a 0) (2*t*z.a 0) t := by
      simpa using! ((hasDerivAt_id' t).pow 2).mul_const (z.a 0)
    have q := (((z.df t (inc ht)).add (reflect z.df t ht)).sub_const (2*z.f 0)).sub j
    simpa only [v, sub_eq_add_neg] using! q
  have dv (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt v (a t) t := by
    have j : HasDerivAt (fun r => 2*r*z.a 0) (2*z.a 0) t := by
      simpa using! ((hasDerivAt_id' t).const_mul 2).mul_const (z.a 0)
    simpa only [a,sub_neg_eq_add] using!
      ((z.dg t (inc ht)).sub (reflect z.dg t ht)).sub j
  have da (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt a (b t) t := by
    simpa only [b,sub_eq_add_neg] using!
      ((z.da t (inc ht)).add (reflect z.da t ht)).sub_const (2*z.a 0)
  have db (t : ℝ) (ht : t ∈ Icc 0 h) : HasDerivAt b (c t) t := by
    simpa only [c,sub_neg_eq_add] using! (z.db t (inc ht)).sub (reflect z.db t ht)
  have j (t : ℝ) (ht : t ∈ Icc 0 h) : |c t| ≤ 2*M := by
    have m : -t ∈ Icc (-h) h := ⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1).trans hp.le⟩
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (z.cap t (inc ht)) (z.cap _ m))
  have e := integrate db j (by positivity) (by simp [b])
  have k := integrate da e (by positivity) (by simp [a,two_mul])
  have l := integrate dv k (by positivity) (by simp [v])
  have r := integrate dy l (by positivity) (by simp [y,two_mul]) h (right_mem_Icc.mpr hp.le)
  rw [abs_sub_comm,div_sub' (by positivity : h^2 ≠ 0),abs_div,
    abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (by positivity)]
  unfold y at r
  rw [add_comm (z.f (-h))]
  exact r.trans_eq (by ring)

end Axis

variable (g : Neighbours ι)

def laplace (dx dy : ℝ) (u : ι → ℝ) (i : ι) :=
  (u (g.left i) + u (g.right i) - 2*u i)/dx^2 +
  (u (g.down i) + u (g.up i) - 2*u i)/dy^2

/-- For reflected nodes the two specified endpoint values are
equal. A smooth even extension provides the required local sections. -/
structure Local (w : Path ι T A) (g : Neighbours ι) (N : ℕ) (τ dx dy M : ℝ) where
  x : ℕ → ι → Axis dx M
  y : ℕ → ι → Axis dy M
  midX : ∀ n < N, ∀ i, (x n i).f 0 = w.sample τ n i
  midY : ∀ n < N, ∀ i, (y n i).f 0 = w.sample τ n i
  left : ∀ n < N, ∀ i, (x n i).f (-dx) = w.sample τ n (g.left i)
  right : ∀ n < N, ∀ i, (x n i).f dx = w.sample τ n (g.right i)
  down : ∀ n < N, ∀ i, (y n i).f (-dy) = w.sample τ n (g.down i)
  up : ∀ n < N, ∀ i, (y n i).f dy = w.sample τ n (g.up i)
  law : ∀ n < N, ∀ i, w.rhs τ n i = (x n i).a 0 + (y n i).a 0

-- claim: M5-t3-2@2
/-- Corrected Theorem 3.2. Local uniform consistency at all samples,
including reflected boundary samples, gives the uniform error rate. -/
theorem reflected (w : Path ι T A) (h : Local w g N τ dx dy M)
    (hp : 0 < τ) (hx : 0 < dx) (hy : 0 < dy) (mp : 0 ≤ M)
    (finish : atStep τ N ≤ T) (cfl : τ/dx^2 + τ/dy^2 ≤ 1/2)
    (u : ℕ → ι → ℝ) (init : u 0 = w.sample τ 0)
    (steps : ∀ n < N, Step (stencil g (τ/dx^2) (τ/dy^2)) τ (u n) (u (n+1)) 0) :
    (∀ n ≤ N, ∀ i, |u n i - w.sample τ n i| ≤ Path.envelope T A 0 (2*M) (τ,dx,dy)) ∧
    Tendsto (Path.envelope T A 0 (2*M)) (𝓝 (0,0,0)) (𝓝 0) := by
  refine ⟨w.estimate (D := laplace g dx dy) hp finish le_rfl (by positivity)
    ?_ ?_ ?_ ?_ u init steps, Path.vanishes _ _ _ _⟩
  · rw [mul_zero]
    exact stencil_growth g (by positivity) (by positivity) cfl
  · intro i
    simp [stencil]
  · intro x i
    unfold laplace stencil
    ring
  intro n hn i
  have j := (h.x n i).central hx mp
  have k := (h.y n i).central hy mp
  rw [h.midX n hn i,h.left n hn i,h.right n hn i] at j
  rw [h.midY n hn i,h.down n hn i,h.up n hn i] at k
  rw [h.law n hn i,laplace,add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add j k)

#print axioms reflected

end NonLocalLib.Application.M5.Accuracy

end
