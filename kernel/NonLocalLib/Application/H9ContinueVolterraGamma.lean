module

public import NonLocalLib.Application.H9ContinueVolterraSwap
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Adding integration orders to continuous gamma kernels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

theorem gamma_cont (h : Stable k α cfl β θ) (hp : 1 < p) :
    Continuous (gammaWeight p) := by
  rw [← show (fun t => bromwich 1 t (scalarMode p)) = gammaWeight p from
    funext (scalar_inverse h hp zero_lt_one)]
  exact (scalar_decay h hp).bromwich_cont zero_lt_one

theorem gamma_add (h : Stable k α cfl β θ) (hp : 1 < p) (hq : 0 < q) :
    fracI q (gammaWeight p) = gammaWeight (p+q) := by
  funext t
  have hpq := hp.trans (lt_add_of_pos_right _ hq)
  have hi (r : ℝ) (hr : 1 < r) :
      gammaWeight r = fun u => bromwich 1 u (scalarMode r) :=
    (funext (scalar_inverse h hr zero_lt_one)).symm
  rw [hi p hp,(scalar_decay h hp).frac_bromwich hq zero_lt_one,hi (p+q) hpq]
  unfold bromwich exponential
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  have hn : line 1 y ≠ 0 := slitPlane_ne_zero (Or.inl (by simp [line]))
  simp only [smul_eq_mul,scalar_mul _ _ hn]

def gammaKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (p t : ℝ) :
    E →L[ℂ] E := gammaWeight p t • ContinuousLinearMap.id ℂ E

theorem gammaKernel_cont (h : Stable k α cfl β θ) (hp : 1 < p) :
    Continuous (gammaKernel E p) := (gamma_cont h hp).smul continuous_const

variable [CompleteSpace E]

theorem frac_gammaKernel (h : Stable k α cfl β θ) (hp : 1 < p) (hq : 0 < q) :
    fracI q (gammaKernel E p) = gammaKernel E (p+q) := by
  funext t
  unfold gammaKernel
  rw [← gamma_add h hp hq]
  simp only [fracI,smul_smul,smul_eq_mul,integral_smul_const]

theorem gamma_duhamel (h : Stable k α cfl β θ) (hp : 1 < p) (hq : 0 < q)
    {u : ℝ → E} (hu : IntegrableOn u (Ioo 0 t)) (ht : 0 < t) :
    fracI q (duhamel (gammaKernel E p) u) t = duhamel (gammaKernel E (p+q)) u t := by
  rw [frac_duhamel (gammaKernel_cont h hp) hu hq ht,frac_gammaKernel h hp hq]

#print axioms gamma_duhamel

end NonLocalLib.Application.H9Continue
