module

public import NonLocalLib.Kernel.SquareMaximum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper and lower scalar barriers for an L² path

Time differentiability is imposed in L². There is no pointwise
assumption of differentiability at almost every spatial point.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SquareOrder

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable [IsFiniteMeasure μ] {w v : ℝ → Lp ℝ 2 μ} {p q : ℝ → ℝ} {t : ℝ}

theorem upper (ht : 0 ≤ t) (hw : ∀ s, HasDerivAt w (v s) s)
    (hp : ∀ s, HasDerivAt p (q s) s)
    (h0 : ∀ᵐ x ∂μ, w 0 x ≤ p 0)
    (hf : ∀ s ∈ Ioc (0:ℝ) t, ∀ᵐ x ∂μ, p s < w s x → v s x ≤ q s) :
    ∀ᵐ x ∂μ, w t x ≤ p t := by
  let u := Lp.const 2 μ (1:ℝ)
  let z := fun s => w s - p s • u
  let d := fun s => v s - q s • u
  have hu : ∀ᵐ x ∂μ, u x = 1 := Lp.coeFn_const _ _ _
  have he (f : Lp ℝ 2 μ) (a : ℝ) : ∀ᵐ x ∂μ, (f-a • u : Lp ℝ 2 μ) x = f x - a := by
    filter_upwards [Lp.coeFn_sub f (a • u), Lp.coeFn_smul a u, hu] with x hx hy hz
    simp only [hx,Pi.sub_apply,hy,Pi.smul_apply,hz,smul_eq_mul,mul_one]
  have hd (s : ℝ) : HasDerivAt z (d s) s := by
    have hh := (hw s).sub ((hp s).smul (hasDerivAt_const s u))
    simp only [smul_zero,zero_add] at hh
    exact hh
  have hz : ∀ᵐ x ∂μ, z 0 x ≤ 0 := by
    filter_upwards [he (w 0) (p 0),h0] with x hx hy
    exact hx.le.trans (sub_nonpos.mpr hy)
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hn : ∀ᵐ x ∂μ, z t x ≤ 0 := by
    apply nonpositive ht hc.continuousOn hz
    intro s hs
    refine ⟨d s,hd s,?_⟩
    filter_upwards [he (w s) (p s),he (v s) (q s),hf s hs] with x hx hy h
    intro h'
    exact hy.le.trans (sub_nonpos.mpr (h (sub_pos.mp (h'.trans_eq hx))))
  filter_upwards [he (w t) (p t),hn] with x hx hy
  exact sub_nonpos.mp (hx.ge.trans hy)

theorem absolute (ht : 0 ≤ t) (hw : ∀ s, HasDerivAt w (v s) s)
    (hp : ∀ s, HasDerivAt p (q s) s)
    (h0 : ∀ᵐ x ∂μ, |w 0 x| ≤ p 0)
    (hf : ∀ s ∈ Ioc (0:ℝ) t, ∀ᵐ x ∂μ,
      (p s < w s x → v s x ≤ q s) ∧ (p s < -w s x → -v s x ≤ q s)) :
    ∀ᵐ x ∂μ, |w t x| ≤ p t := by
  have hupper := upper ht hw hp
    (h0.mono fun x hx => (abs_le.mp hx).2)
    (fun s hs => (hf s hs).mono fun x hx => hx.1)
  have hlow : ∀ᵐ x ∂μ, (-w t : Lp ℝ 2 μ) x ≤ p t := by
    apply upper (w := fun s => -w s) (v := fun s => -v s) ht (fun s => (hw s).neg) hp
    · filter_upwards [h0,Lp.coeFn_neg (w 0)] with x hx hy
      exact hy.le.trans (neg_le.mp (abs_le.mp hx).1)
    intro s hs
    filter_upwards [hf s hs,Lp.coeFn_neg (w s),Lp.coeFn_neg (v s)] with x hx hy hz
    exact fun h => hz.le.trans (hx.2 (h.trans_eq hy))
  filter_upwards [hupper,hlow,Lp.coeFn_neg (w t)] with x hp hn he
  exact abs_le.mpr ⟨neg_le.mp (he.ge.trans hn),hp⟩

#print axioms absolute

end NonLocalLib.Kernel.SquareOrder
