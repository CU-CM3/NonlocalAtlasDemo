module

public import NonLocalLib.Application.G8MinimumGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the closed graph to ordinary square-integrable derivatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

theorem square_limit {S V : Type*} [MeasurableSpace S] {m : Measure S}
    [NormedAddCommGroup V] {v : Lp V 2 m} {a : ℕ → Lp V 2 m} {f : ℕ → S → V}
    (ha : Tendsto a atTop (𝓝 v)) (hf : ∀ n, ⇑(a n) =ᵐ[m] f n) :
    Tendsto (fun n => ∫ x, ‖v x - f n x‖^2 ∂m) atTop (𝓝 0) := by
  have ht := ((ha.const_sub v).norm.pow 2)
  rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [sq_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub v (a n),hf n] with x hx hy
  rw [hx,Pi.sub_apply,hy]

theorem graph_h1 {v : Lp ℝ 2 (μ.restrict Ω)} {D : Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}
    (h : (v,D) ∈ hPairs (μ.restrict Ω)) : H1 μ Ω v D := by
  obtain ⟨x,hx,ht⟩ := approximated h
  have h₁ : ∀ n, ∃ f : E → ℝ, ContDiff ℝ 1 f ∧ ⇑(x n).1 =ᵐ[μ.restrict Ω] f ∧
      ⇑(x n).2 =ᵐ[μ.restrict Ω] fderiv ℝ f := hx
  choose f hf he hd using h₁
  rw [nhds_prod_eq] at ht
  refine ⟨Lp.memLp _,Lp.memLp _,f,hf,fun n => (Lp.memLp _).ae_eq (he n),
    fun n => (Lp.memLp _).ae_eq (hd n),?_,?_⟩
  · simpa only [Real.norm_eq_abs,sq_abs] using square_limit ht.fst he
  exact square_limit ht.snd hd

end NonLocalLib.Application.G8.Balls.Variational
