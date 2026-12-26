module

public import NonLocalLib.Application.H9ContinueVolterraGraph
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The original fractional evolution operator on each source pulse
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

variable [CompleteSpace E]

theorem graph.impulse (h : Stable k α cfl β θ) (hm : sectorial M) (hn : 1 ≤ m)
    (t : ℝ) (x : E) :
    graph M ((fracI α (H9Continue.impulse M m α) t) x)
      (H9Continue.impulse M m α t x - gammaWeight (m+α) t • x) := by
  obtain ⟨C,hC⟩ := mode_decay h hm hn
  have hd := hC.scaled h.pos h.sector_slit
  have he := scalar_decay h hC.order
  let X := fun y => I • exponential t
    (fun z => scalarMode α z • continuousMode M m α z) (line 1 y)
  let Y := fun y => I • exponential t (continuousMode M m α) (line 1 y)
  let Z := fun y => I • exponential t (scalarMode (m+α)) (line 1 y)
  have hi : Integrable X := hd.vertical_integrable zero_lt_one t
  have hj : Integrable Y := hC.vertical_integrable zero_lt_one t
  have hl : Integrable Z := he.vertical_integrable zero_lt_one t
  have hi' : Integrable (fun y => X y x) := (ContinuousLinearMap.apply ℂ E x).integrable_comp hi
  have hj' : Integrable (fun y => Y y x) := (ContinuousLinearMap.apply ℂ E x).integrable_comp hj
  have hg : graph M (∫ y, X y x) (∫ y, Y y x - Z y • x) := by
    apply graph.integral hm hi' (hj'.sub (hl.smul_const x))
    filter_upwards with y
    have hz : line 1 y ∈ sectorPoints θ := right_sector h.angle (by simp [line])
    have hx := ((graph.resolvent_mode h hm hz m x).smul
      (exp ((t:ℂ)*line 1 y))).smul I
    simp only [X,Y,Z,exponential,clm_smul,smul_sub,smul_eq_mul,mul_smul] at hx ⊢
    exact hx
  rw [integral_sub hj' (hl.smul_const x),integral_smul_const,
    ← ContinuousLinearMap.integral_apply hi,← ContinuousLinearMap.integral_apply hj] at hg
  have hh := hg.smul normalization
  rw [smul_sub,smul_smul] at hh
  unfold H9Continue.impulse
  rw [hC.frac_bromwich h.pos zero_lt_one t,← scalar_inverse h hC.order zero_lt_one t,
    bromwich,bromwich,bromwich,clm_smul,clm_smul,
    smul_eq_mul]
  exact hh

#print axioms graph.impulse

end NonLocalLib.Application.H9Continue
