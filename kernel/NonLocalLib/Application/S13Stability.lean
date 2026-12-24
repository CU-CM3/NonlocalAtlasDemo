module

public import NonLocalLib.Application.S13
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S13 · Comparison for exponential time stages

Subtract the two exact stage curves. The weighted finite diffusion
is nonpositive at a maximum of the difference. Time-dependent scalar
barriers can therefore be used instead of a matrix exponential.
-/

@[expose] public section

noncomputable section

open NonLocalLib.Kernel.FiniteDiffusion Set

namespace NonLocalLib.Application.S13

variable {ι : Type*} [Fintype ι] {w : ι → ι → ℝ}
  {κ τ : ℝ} {x y u v : ι → ℝ} {F G : ι → ℝ → ℝ}

theorem lip {x y : ℝ} (hκ : 2 ≤ κ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |reaction κ x - reaction κ y| ≤ (κ+1) * |x-y| := by
  have hs : 0 ≤ x^2 + x*y + y^2 := by nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have h0 : x^2 + x*y + y^2 ≤ 3 := by
    have h1 := sq_le_sq.mpr (show |x| ≤ |(1:ℝ)| from by simpa using hx)
    have h2 := sq_le_sq.mpr (show |y| ≤ |(1:ℝ)| from by simpa using hy)
    nlinarith [sq_nonneg (x-y)]
  have h : reaction κ x - reaction κ y = (κ+1-(x^2+x*y+y^2))*(x-y) := by
    unfold reaction
    ring
  rw [h, abs_mul, abs_of_nonneg (by linarith : 0 ≤ κ+1-(x^2+x*y+y^2))]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

#print axioms lip

theorem Stage.upperDifference (hw : ∀ i j, 0 ≤ w i j) (hκ : 0 < κ) (hτ : 0 < τ)
    (s : Stage w κ τ x y F) (r : Stage w κ τ u v G)
    (b d : ℝ → ℝ) (hc : ContinuousOn b (Icc 0 τ))
    (hd : ∀ t, t ∈ Ioc 0 τ → HasDerivAt b (d t) t)
    (h0 : ∀ i, x i - u i ≤ b 0)
    (hr : ∀ i t, t ∈ Ioc 0 τ → F i t - G i t ≤ κ*b t + d t) :
    ∀ i, y i - v i ≤ b τ := by
  obtain ⟨Y,cY,lY,rY,eY⟩ := s
  obtain ⟨V,cV,lV,rV,eV⟩ := r
  let D := fun i t => Y i t - V i t - b t
  have aux : ∀ i t, t ∈ Icc 0 τ → D i t ≤ 0 := by
    apply no_excess hτ.le D (fun i => ((cY i).sub (cV i)).sub hc)
    · intro i
      simpa [D, lY, lV] using sub_nonpos.mpr (h0 i)
    · intro i t ht hgt hm
      have h := at_max hw (u := fun j => D j t) (i := i) hm
      have e : diffusion w (fun j => D j t) i = diffusion w (fun j => Y j t) i -
          diffusion w (fun j => V j t) i := by
        unfold diffusion
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold D
        ring
      rw [e] at h
      refine ⟨_, ((eY i t ht).sub (eV i t ht)).sub (hd t ht), ?_⟩
      have q := mul_pos hκ hgt
      unfold D at q
      linarith only [q,h,hr i t ht]
  intro i
  have h := aux i τ ⟨hτ.le, le_rfl⟩
  unfold D at h
  rw [rY,rV] at h
  exact sub_nonpos.mp h

#print axioms Stage.upperDifference

theorem Stage.compare (hw : ∀ i j, 0 ≤ w i j) (hκ : 0 < κ) (hτ : 0 < τ)
    (s : Stage w κ τ x y F) (r : Stage w κ τ u v G)
    (b d : ℝ → ℝ) (hc : ContinuousOn b (Icc 0 τ))
    (hd : ∀ t, t ∈ Ioc 0 τ → HasDerivAt b (d t) t)
    (h0 : ∀ i, |x i - u i| ≤ b 0)
    (hr : ∀ i t, t ∈ Ioc 0 τ → |F i t - G i t| ≤ κ*b t + d t) :
    ∀ i, |y i - v i| ≤ b τ := by
  have hp := Stage.upperDifference hw hκ hτ s r b d hc hd
    (fun i => (le_abs_self _).trans (h0 i))
    (fun i t ht => (le_abs_self _).trans (hr i t ht))
  have hn := Stage.upperDifference hw hκ hτ r s b d hc hd
    (fun i => le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact h0 i))
    (fun i t ht => le_trans (le_abs_self _) (by rw [abs_sub_comm]; exact hr i t ht))
  exact fun i => abs_le.mpr ⟨by linarith only [hn i], hp i⟩

#print axioms Stage.compare

theorem Stage.linear (hw : ∀ i j, 0 ≤ w i j) (hκ : 0 < κ) (hτ : 0 < τ)
    (s : Stage w κ τ x y F) (r : Stage w κ τ u v G)
    {a D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h0 : ∀ i, |x i - u i| ≤ a)
    (hr : ∀ i t, t ∈ Ioc 0 τ → |F i t - G i t| ≤ (κ+1)*a + D) :
    ∀ i, |y i - v i| ≤ a + τ*(a+D) := by
  apply Stage.compare hw hκ hτ s r (fun t => a + t*(a+D)) (fun _ => a+D)
  · fun_prop
  · intro t _
    simpa using ((hasDerivAt_id' t).mul_const (a+D)).const_add a
  · simpa using h0
  · intro i t ht
    have := ht.1
    linarith only [hr i t ht, show 0 ≤ κ*t*(a+D) by positivity]

#print axioms Stage.linear

theorem Stage.quadratic (hw : ∀ i j, 0 ≤ w i j) (hκ : 0 < κ) (hτ : 0 < τ)
    (s : Stage w κ τ x y F) (r : Stage w κ τ u v G)
    {a D P : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D) (hP : 0 ≤ P)
    (h0 : ∀ i, |x i - u i| ≤ a)
    (hr : ∀ i t, t ∈ Ioc 0 τ → |F i t - G i t| ≤ (κ+1)*a + D + t*((κ+1)*a+P)) :
    ∀ i, |y i - v i| ≤ a + τ*(a+D) + τ^2/2*(a+P) := by
  apply Stage.compare hw hκ hτ s r (fun t => a + t*(a+D) + t^2/2*(a+P))
    (fun t => a+D + t*(a+P))
  · fun_prop
  · intro t _
    have e := (((hasDerivAt_id' t).mul_const (a+D)).const_add a).add
      ((((hasDerivAt_id' t).pow 2).div_const 2).mul_const (a+P))
    convert e using 1
    ring
  · simpa using h0
  · intro i t ht
    have := ht.1
    linarith only [hr i t ht, show 0 ≤ κ*t*D by positivity,
      show 0 ≤ κ*t^2/2*(a+P) by positivity]

#print axioms Stage.quadratic

end NonLocalLib.Application.S13
