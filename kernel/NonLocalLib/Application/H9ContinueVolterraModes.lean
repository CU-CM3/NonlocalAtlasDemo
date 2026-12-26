module

public import NonLocalLib.Application.H9ContinueVolterraLaw
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Evolution identity for source monomials and integrable forcing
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

variable [CompleteSpace E] {D : ℝ → E}

theorem frac_monomial (h : Stable k α cfl β θ) (i : ℕ) (ht : 0 < t) (x : E) :
    fracI α (fun r => divided i r • x) t = gammaWeight ((i:ℝ)+1+α) t • x := by
  rw [← frac_divided h i ht]
  simp only [fracI,smul_smul,smul_eq_mul,integral_smul_const]

theorem PulseLaw.mode (h : Stable k α cfl β θ) (hm : sectorial M)
    (ht : 0 < t) (i : ℕ) (x : E) :
    PulseLaw M α t (fun r => impulse M (i+1) α r x) (fun r => divided i r • x) := by
  have hn : 1 ≤ i+1 := by omega
  have hc := impulse_cont h hm hn
  constructor
  · exact frac_int h.pos ht (hc.clm_apply continuous_const)
  · exact frac_int h.pos ht ((divided_cont i).smul continuous_const)
  · rw [frac_apply hc h.pos ht,frac_monomial h i ht]
    simpa only [Nat.cast_add,Nat.cast_one] using graph.impulse h hm hn t x

def dividedKernel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (i : ℕ)
    (r : ℝ) : E →L[ℂ] E := divided i r • ContinuousLinearMap.id ℂ E

omit [CompleteSpace E] in
theorem dividedKernel_cont (i : ℕ) : Continuous (dividedKernel E i) :=
  (divided_cont i).smul continuous_const

omit [CompleteSpace E] in
theorem divided_duhamel (i : ℕ) (D : ℝ → E) :
    duhamel (dividedKernel E i) D = taylorTail D (i+1) := by
  funext t
  rw [duhamel,taylor_integral D i]
  rfl

theorem PulseLaw.remainder (h : Stable k α cfl β θ) (hm : sectorial M)
    (ht : 0 < t) (i : ℕ) (hD : IntegrableOn D (Ioo 0 t)) :
    PulseLaw M α t (duhamel (impulse M (i+1) α) D) (taylorTail D (i+1)) := by
  have hn : 1 ≤ i+1 := by omega
  have hc := impulse_cont h hm hn
  have hg := dividedKernel_cont (E := E) i
  rw [← divided_duhamel]
  refine ⟨duhamel_outer_int hc hD h.pos ht,duhamel_outer_int hg hD h.pos ht,?_⟩
  rw [frac_duhamel hc hD h.pos ht,frac_duhamel hg hD h.pos ht,duhamel,duhamel,duhamel,
    ← integral_sub (duhamel_int hc hD) (duhamel_inner_int hg hD h.pos ht)]
  apply graph.integral hm (duhamel_inner_int hc hD h.pos ht)
    ((duhamel_int hc hD).sub (duhamel_inner_int hg hD h.pos ht))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with r hr
  have hp := sub_pos.mpr hr.2
  have he := (PulseLaw.mode h hm hp i (D r)).equation
  rw [frac_apply hc h.pos hp] at he
  simp only [Pi.sub_apply,← frac_apply hg h.pos hp]
  exact he

#print axioms PulseLaw.remainder

end NonLocalLib.Application.H9Continue
