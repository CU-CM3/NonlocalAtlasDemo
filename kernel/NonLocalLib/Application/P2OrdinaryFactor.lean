module

public import NonLocalLib.Application.P2OrdinaryArc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Independence from orientations without a path hypothesis
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Ordinary
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open Direction

variable {W : V μ → ℝ} {τ : V μ → S μ}

def scalarEnergy (W : V μ → ℝ) := W ∘ (pole μ).embed

theorem embed_norm (d : Direction μ) (y : S μ) :
    ∀ᵐ x ∂μ, ‖d.embed y x‖ = |y x| := by
  filter_upwards [d.embed_ae y, d.unit] with x hv he
  rw [hv,norm_smul,he,mul_one,Real.norm_eq_abs]

theorem represented (d : Direction μ) (y : S μ) (hy : ∀ᵐ x ∂μ, 0 < y x) :
    free (d.embed y) ∧ lengths (d.embed y) = y := by
  have eq : ∀ᵐ x ∂μ, ‖d.embed y x‖ = y x := by
    filter_upwards [embed_norm d y,hy] with x hx hp
    rw [hx,abs_of_pos hp]
  constructor
  · filter_upwards [eq,hy] with x hx hp
    rw [← norm_ne_zero_iff,hx]
    exact hp.ne'
  · exact Lp.ext ((lengths_ae _).trans eq)

theorem length_positive {Y : V μ} (h : free Y) : ∀ᵐ x ∂μ, 0 < lengths Y x := by
  filter_upwards [lengths_ae Y,h] with x hl hn
  rw [hl]
  exact norm_pos_iff.mpr hn

theorem Law.factor (law : Law W τ) (Y : V μ) (h : free Y) :
    W Y = scalarEnergy W (lengths Y) := by
  let y := lengths Y
  let Z := (transverse Y).embed y
  let U := (pole μ).embed y
  have hY : ∀ᵐ x ∂μ, ‖Y x‖ = ‖Z x‖ := by
    filter_upwards [lengths_ae Y,embed_norm (transverse Y) y] with x hy he
    rw [show ‖Z x‖ = |lengths Y x| from he,hy,abs_of_nonneg (norm_nonneg _)]
  have hU : ∀ᵐ x ∂μ, ‖U x‖ = ‖Z x‖ :=
    by
      filter_upwards [embed_norm (pole μ) y, embed_norm (transverse Y) y] with x hu hz
      exact hu.trans hz.symm
  have hf : free U := (represented _ _ (length_positive h)).1
  have eo : ∀ᵐ x ∂μ, ⟪Y x,Z x⟫ = 0 := by
    filter_upwards [(transverse Y).embed_ae y] with x hx
    rw [real_inner_comm,show Z x = y x • side (Y x) from hx,real_inner_smul_left,
      (side_orth _).1,mul_zero]
  have eu : ∀ᵐ x ∂μ, ⟪U x,Z x⟫ = 0 := by
    filter_upwards [(transverse Y).embed_ae y,(pole μ).embed_ae y] with x hx hp
    rw [real_inner_comm,show Z x = y x • side (Y x) from hx,show U x = y x • axis 0 from hp,
      real_inner_smul_left,real_inner_smul_right,(side_orth _).2,mul_zero,mul_zero]
  exact (law.quarter h hY eo).trans (law.quarter hf hU eu).symm

theorem Law.on_positive (law : Law W τ) (d : Direction μ) (y : S μ)
    (hy : ∀ᵐ x ∂μ, 0 < y x) : W (d.embed y) = scalarEnergy W y := by
  have ⟨h,e⟩ := represented d y hy
  exact (law.factor _ h).trans (congrArg (scalarEnergy W) e)

theorem Direction.inner (d : Direction μ) (a b : S μ) :
    ⟪d.embed a,d.embed b⟫ = ⟪a,b⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [d.embed_ae a,d.embed_ae b,d.unit] with x hx hy hd
  simp only [hx,hy,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hd,one_pow,mul_one,Real.inner_apply]
  ring

#print axioms Law.factor

end NonLocalLib.Application.P2.Ordinary
