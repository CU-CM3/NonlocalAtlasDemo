module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectPower
public import NonLocalLib.Application.C9DirectTests
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · The power flux lies in the dual Lebesgue space
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}




open PowerMinimum

variable {F : Space n → Space n → ℝ} {g φ : Space n → ℝ}
    {Q : Space n → Space n → Space n}


theorem flux_mem (hp : p.HolderConjugate q) (V : LpV n p) :
    MemLp (fun x => flux p x (V x)) (ENNReal.ofReal q) volume := by
  have h := exp_gt hp
  have he := sub_pos.mpr h
  have hi := (Lp.memLp V).norm_rpow_div (q:=ENNReal.ofReal (p-1))
    (Or.inr (ENNReal.ofReal_pos.mpr he).ne') ENNReal.ofReal_ne_top
  have e : p / (p-1) = q := (div_eq_iff he.ne').mpr (by rw [mul_comm,hp.sub_one_mul_conj])
  rw [ENNReal.toReal_ofReal he.le,← ENNReal.ofReal_div_of_pos he,e] at hi
  apply MemLp.of_le_mul (c:=p) hi
  · have := (Lp.stronglyMeasurable V).measurable
    apply Measurable.aestronglyMeasurable
    unfold flux
    fun_prop
  · filter_upwards with x
    rw [flux_norm h,Real.norm_of_nonneg (by positivity)]

theorem no_power_equation (hp : p.HolderConjugate q)
    (hn : Escape.MissingFlux s q g) (z : Graph n p) :
    ¬ tested (Escape.exterior n) s (flux p) g z := by
  intro h
  exact hn ⟨_,flux_mem hp z.snd,fun v hv => h v hv.1 hv.2.1 hv.2.2⟩

end NonLocalLib.Application.C9.Direct
