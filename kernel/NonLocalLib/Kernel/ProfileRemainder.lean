module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileGenerator
public import NonLocalLib.Kernel.ProfileDiagonal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A uniform remainder for the homogeneous loss after an arbitrary restart
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {q : Lp ℝ 2 μ} {u : ℝ → Lp ℝ 2 μ} {b : ℝ}

theorem Acts.after (h : Acts k d A) (hd : Loss μ d)
    (ha : 0 ≤ b) (hl : ∀ᵐ x ∂μ, b ≤ d x) (hu : Orbit A u)
    (hq : A q = 0) (ht : Tendsto u atTop (𝓝 q)) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ s : ℝ, 0 ≤ s → ∀ᵐ x ∂μ,
      let r := u (T+s) x - q x - exp (-d x*s)*(u T x - q x)
      |r| ≤ ε*s ∧ ∀ δ : ℝ, 0 < δ → δ ≤ b → |r| ≤ ε/δ := by
  have hc : Tendsto (fun s => SquareOrder.ceiling μ k*‖u s - q‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp ht).const_mul (SquareOrder.ceiling μ k)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and (hc.eventually (gt_mem_nhds he)))
  let w := fun s => u (T+s)-q
  have hw : Orbit A w := hu.subtract hq T
  obtain ⟨f,g,hg,h0,hf⟩ := hd.scalar (w 0)
  let v := fun s => w s - f s
  have hv (s : ℝ) : HasDerivAt v (A (w s) - g s) s := (hw s).sub (hg s)
  refine ⟨T,(hT T le_rfl).1,fun s hs => ?_⟩
  have hz : ∀ᵐ x ∂μ, |v 0 x| ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    unfold v
    rw [h0,sub_self,hx,Pi.zero_apply,abs_zero]
  have hi := SquareOrder.two_rates hs he.le le_rfl ha hv hz (by
    intro r hr
    filter_upwards [hl,h (w r),hf r,Lp.coeFn_sub (w r) (f r),Lp.coeFn_sub (A (w r)) (g r)]
      with x hx h₁ h₂ h₃ h₄
    refine ⟨d x,ha.trans hx,hx,?_⟩
    unfold v
    rw [h₃,h₄,Pi.sub_apply,Pi.sub_apply,h₁,h₂.2,neg_zero,zero_mul,exp_zero,mul_one]
    rw [show spread k (w r) x - d x * w r x - -d x * f r x + d x * (w r x - f r x) =
      spread k (w r) x by ring]
    exact (row_estimate k _ _).trans (hT (T+r) (le_add_of_nonneg_right hr.1.le)).2.le)
  simp only [neg_zero,zero_mul,exp_zero,mul_one,zero_add] at hi
  filter_upwards [hi,hf s,Lp.coeFn_sub (w s) (f s),Lp.coeFn_sub (u (T+s)) q,
    Lp.coeFn_sub (u T) q] with x hx hy hz₁ hz₂ hz₃
  unfold v at hx
  rw [hz₁,Pi.sub_apply,hy.1] at hx
  unfold w at hx
  rw [add_zero,hz₂,hz₃,Pi.sub_apply,Pi.sub_apply] at hx
  exact hx

end NonLocalLib.Kernel.ProfileFlow
