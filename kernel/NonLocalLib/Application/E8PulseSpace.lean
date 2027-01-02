module

public import NonLocalLib.Application.E8PathsEvolution
public import NonLocalLib.Application.B8JumpSigns
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import NonLocalLib.Application.E8PulseCoercive
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Hilbert realization with exactly the restricted form
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E8.Pulse

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm NonLocalLib.Kernel.MintyStep
open NonLocalLib.Application.B8.Jump NonLocalLib.Application.B7.Flow

variable {α c M T r : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {J : X →L[ℝ] H}

structure Realizes (α c : ℝ) (J : X →L[ℝ] H) : Prop where
  order : 0 < α
  upper : α < 1
  weight : 0 < c
  space : ∀ u, u ∈ V α c ↔ ∃ x, J x = u
  pair : ∀ x y, ⟪x,y⟫ = form (kernel α c) (J y) (J x)

omit [CompleteSpace X] in
theorem Realizes.norm (hj : Realizes α c J) (x : X) :
    ‖x‖^2 = energy (kernel α c) (J x) := by
  rw [← real_inner_self_eq_norm_sq,hj.pair]
  simp only [form,energy,product,integrand,sq]

omit [CompleteSpace X] in
theorem Realizes.mem (hj : Realizes α c J) (x : X) : J x ∈ V α c :=
  (hj.space _).mpr ⟨x,rfl⟩

abbrev Pairs := Space ((volume : Measure ℝ).prod (volume : Measure ℝ))
abbrev source (α c : ℝ) := graph (volume : Measure ℝ) (Ioo 0 1) (kernel α c)

def field (α c : ℝ) : source α c →L[ℝ] H :=
  (WithLp.fstL 2 ℝ H Pairs).comp (source α c).subtypeL

def gradient (α c : ℝ) : source α c →L[ℝ] Pairs :=
  (WithLp.sndL 2 ℝ H Pairs).comp (source α c).subtypeL

theorem belongs (z : source α c) :
    WithLp.toLp 2 (field α c z,gradient α c z) ∈ source α c := z.property

theorem embedding (ha : 0 < α) (hc : 0 < c) :
    ∃ K : ℝ≥0, AntilipschitzWith K (gradient α c) := by
  let b := margin α c
  have hb : 0 < b := margin_pos α hc
  refine ⟨⟨Real.sqrt (1+b⁻¹),Real.sqrt_nonneg _⟩,
    (gradient α c).antilipschitz_of_bound ?_⟩
  intro z
  have hk := nonneg α hc
  have hz := (graph_iff (measurable _ _) hk).mpr ⟨_,belongs z⟩
  have he := identify hk (belongs z) (belongs z)
  rw [real_inner_self_eq_norm_sq] at he
  have hq : ‖gradient α c z‖^2 = energy (kernel α c) (field α c z) := by
    rw [he]
    simp only [form,energy,product,integrand,sq]
  have h₁ := control ha hc _ hz
  rw [← hq] at h₁
  have h₂ : ‖field α c z‖^2 ≤ b⁻¹*‖gradient α c z‖^2 :=
    (le_inv_mul_iff₀ hb).mpr h₁
  change ‖z‖ ≤ Real.sqrt (1+b⁻¹)*‖gradient α c z‖
  apply le_of_sq_le_sq _ (by positivity)
  have hp : ‖z‖^2 = ‖field α c z‖^2+‖gradient α c z‖^2 :=
    WithLp.prod_norm_sq_eq_of_L2 z.val
  rw [hp,mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [h₂]

end NonLocalLib.Application.E8.Pulse
