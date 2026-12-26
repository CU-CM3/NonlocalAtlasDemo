module

public import NonLocalLib.Application.H9ContinueVolterraFractional
public import NonLocalLib.Application.H9ContinueVolterraExact
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The resolvent graph and Bochner integrals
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

variable {v Av u Au : E}

theorem clm_smul (a : ℂ) (B : E →L[ℂ] E) (x : E) : (a • B) x = a • B x := rfl

theorem graph.add (h : graph M v Av) (h' : graph M u Au) :
    graph M (v+u) (Av+Au) := M.add_mem h h'

theorem graph.zero (M : Submodule ℂ (E × E)) : graph M 0 0 := M.zero_mem

theorem graph.iff_resolvent (hm : sectorial M) :
    graph M v Av ↔ inverseAt M 1 (v-Av) = v := by
  have hr := (hm.slit 1 (by simp [slitPlane])).spec
  constructor
  · intro h
    simpa using hr.left v Av h
  · intro h
    simpa only [h,one_smul,sub_sub_cancel] using hr.right (v-Av)

theorem graph.integral [CompleteSpace E] (hm : sectorial M) {μ : Measure ℝ} {f g : ℝ → E}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (ha : ∀ᵐ s ∂μ, graph M (f s) (g s)) :
    graph M (∫ s, f s ∂μ) (∫ s, g s ∂μ) := by
  rw [graph.iff_resolvent hm,← integral_sub hf hg,
    ← ContinuousLinearMap.integral_comp_comm (inverseAt M 1)
      (show Integrable (fun s => f s - g s) μ from hf.sub hg)]
  exact integral_congr_ae (ha.mono fun _ hs => (graph.iff_resolvent hm).mp hs)

theorem scalar_power (hz : z ≠ 0) (m : ℕ) (α : ℝ) :
    scalarMode α z * (z⁻¹)^m = scalarMode (m+α) z := by
  rw [scalarMode,scalarMode,neg_add_rev,ofReal_add,ofReal_neg (m:ℝ),ofReal_natCast,
    Complex.cpow_add _ _ hz,cpow_neg,cpow_natCast,inv_pow]

theorem graph.resolvent_mode (h : Stable k α cfl β θ) (hm : sectorial M)
    (hz : z ∈ sectorPoints θ) (m : ℕ) (x : E) :
    graph M ((scalarMode α z • continuousMode M m α z) x)
      (continuousMode M m α z x - scalarMode (m+α) z • x) := by
  have hr := (hm.slit _ (h.sector_power hz)).spec
  have hn := slitPlane_ne_zero (h.sector_slit hz)
  have he : scalarMode α z * z^(α:ℂ) = 1 := by
    rw [scalarMode,ofReal_neg,← Complex.cpow_add _ _ hn,neg_add_cancel,cpow_zero]
  have hh := (hr.right x).smul (scalarMode α z * (z⁻¹)^m)
  rw [smul_sub,smul_smul,mul_right_comm,he,one_mul,scalar_power hn] at hh
  rw [continuousMode,clm_smul,clm_smul,
    smul_smul,scalar_power hn]
  exact hh

theorem Decay.scaled (h : Decay F θ p C) (ha : 0 < α)
    (hs : sectorPoints θ ⊆ slitPlane) :
    Decay (fun z => scalarMode α z • F z) θ (α+p) C := by
  refine ⟨h.angle,h.limit,by linarith [h.order],h.pos,
    ((power_diff (-α)).mono hs).smul h.diff,fun z hz => ?_⟩
  have hn := norm_pos_iff.mpr (slitPlane_ne_zero (hs hz))
  rw [norm_smul,scalarMode,norm_cpow_real,neg_add,Real.rpow_add hn,
    ← mul_assoc,mul_comm C, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound _ hz) (by positivity)

#print axioms graph.resolvent_mode

end NonLocalLib.Application.H9Continue
