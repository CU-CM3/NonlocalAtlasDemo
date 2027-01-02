module

public import NonLocalLib.Application.C9ScaleIdentification
public import NonLocalLib.Application.C9EmbeddingRadial
public import NonLocalLib.Application.C10Blowup
public import NonLocalLib.Application.C9DirichletTheorem
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import NonLocalLib.Application.C9EscapeAmplification
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · Failure of minimization and of flux representation on the exterior set
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Escape

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Compact (Khomogeneous)
open scoped ContDiff
open Scale

variable {n : ℕ} {s p q a b r : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ}

open Dirichlet Rotation

variable [NeZero n]

def BrokenMinimum (s p : ℝ) (g : X → ℝ) :=
  ∀ B : ℝ, ∃ v : X → ℝ, Smooth v ∧ Member s p v ∧
    cost s p v - (∫ x in exterior n, g x*v x) < B

def MissingFlux (s q : ℝ) (g : X → ℝ) :=
  ¬ ∃ A : X → X, MemLp A (ENNReal.ofReal q) volume ∧
    ∀ v, Smooth v → (∫ x, ⟪A x,grad s v x⟫) = ∫ x in exterior n, g x*v x

omit [NeZero n] in
theorem no_lower_bound {g : X → ℝ} (h : Amplifies s p g) : BrokenMinimum s p g := by
  obtain ⟨C,hC⟩ := h
  intro B
  obtain ⟨v,hv,hm,he,ha⟩ := hC (C-B)
  exact ⟨v,hv,hm,by linarith only [he,ha]⟩

omit [NeZero n] in
theorem estimate (hp : p.HolderConjugate q) {A : X → X}
    (ha : MemLp A (ENNReal.ofReal q) volume) (hf : Member s p f) :
    (∫ x, ⟪A x,grad s f x⟫) ≤ (∫ x, ‖A x‖^q)^(1/q) * (cost s p f)^(1/p) := by
  let _ := hp.symm.ennrealOfReal
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hp.symm
    (ae_of_all _ fun x => norm_nonneg (A x)) (ae_of_all _ fun x => norm_nonneg (grad s f x))
    ha.norm hf.2.2.1.norm
  refine le_trans ?_ h
  have hi : Integrable (fun x => ‖A x‖*‖grad s f x‖) :=
    ha.norm.integrable_mul hf.2.2.1.norm
  refine le_trans (le_abs_self _) (abs_integral_le_integral_abs.trans ?_)
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi
  filter_upwards with x
  exact abs_real_inner_le_norm _ _

omit [NeZero n] in
theorem no_flux (hp : p.HolderConjugate q) {g : X → ℝ} (h : Amplifies s p g) :
    MissingFlux s q g := by
  obtain ⟨C,hC⟩ := h
  rintro ⟨A,ha,h⟩
  obtain ⟨v,hv,hm,he,hv'⟩ := hC ((∫ x, ‖A x‖^q)^(1/q)*C^(1/p))
  have hi := estimate hp ha hm
  rw [h v hv,he] at hi
  exact hv'.not_ge hi

theorem both (hs : 0 < s) (hl : s < 1) (hp : p.HolderConjugate q) :
    IsOpen (exterior n) ∧ MemLp (load (n := n) s q) (ENNReal.ofReal q) volume ∧
    BrokenMinimum s p (load (n := n) s q) ∧ MissingFlux s q (load (n := n) s q) := by
  have he := amplification (n := n) hs hl hp
  exact ⟨open_exterior _,finite hs (exp_pos hp.symm),no_lower_bound he,no_flux hp he⟩

#print axioms both

end NonLocalLib.Application.C9.Escape
