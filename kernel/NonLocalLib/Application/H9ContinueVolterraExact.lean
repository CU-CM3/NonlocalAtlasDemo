module

public import NonLocalLib.Application.H9ContinueVolterraContour
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Causal continuous extension of the exact source response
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

def impulse (M : Submodule ℂ (E × E)) (m : ℕ) (α t : ℝ) :=
  bromwich 1 t (continuousMode M m α)

variable [CompleteSpace E]

theorem exact_diff (h : Stable k α cfl β θ) (hm : sectorial M) (m : ℕ) :
    DifferentiableOn ℂ (continuousMode M m α) (sectorPoints θ) := by
  apply ((reciprocal_diff m).mono h.sector_slit).smul
  exact resolvent_holomorphic ((power_diff α).mono h.sector_slit)
    (fun _ hz => (hm.slit _ (h.sector_power hz)).spec)

theorem mode_decay (h : Stable k α cfl β θ) (hm : sectorial M) (hn : 1 ≤ m) :
    ∃ C, Decay (continuousMode M m α) θ (m+α) C := by
  obtain ⟨D,hD,hf⟩ := continuous_mode_bound h hm
  have he : (1:ℝ) ≤ m := by exact_mod_cast hn
  refine ⟨D,h.angle,h.limit,by linarith [h.pos],hD,exact_diff h hm m,?_⟩
  rintro _ ⟨r,φ,hr,hφ,rfl⟩
  rw [point_norm hr.le,neg_add]
  exact hf m r φ hr hφ

theorem impulse_exact (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : 0 < t) :
    impulse M m α t = exactPulse M m α θ t := by
  obtain ⟨C,hC⟩ := mode_decay h hm hn
  exact (hC.full_eq_bromwich ht.le (inv_pos.mpr ht) zero_lt_one).symm

theorem impulse_causal (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : t ≤ 0) : impulse M m α t = 0 := by
  obtain ⟨C,hC⟩ := mode_decay h hm hn
  exact hC.causal zero_lt_one ht

theorem impulse_cont (h : Stable k α cfl β θ) (hm : sectorial M) (hn : 1 ≤ m) :
    Continuous (impulse M m α) := by
  obtain ⟨C,hC⟩ := mode_decay h hm hn
  exact hC.bromwich_cont zero_lt_one

#print axioms impulse_exact
#print axioms impulse_cont

end NonLocalLib.Application.H9Continue
