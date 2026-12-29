module
public import NonLocalLib.Kernel.Unclip
public import NonLocalLib.Kernel.StressEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform square estimates for varying observables
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
variable {F G : α → ℝ} {A R : ℕ → α → ℝ}

structure Quadratic (ν : Measure α) (F : α → ℝ) (C : ℝ) : Prop where
  mem : MemLp F 2 ν
  bound : (∫ x, (F x)^2 ∂ν) ≤ C

theorem quadratic_mono {ν' : Measure α} (h : Quadratic ν F C) (hl : ν' ≤ ν) :
    Quadratic ν' F C :=
  ⟨h.mem.mono_measure hl,
    (integral_mono_measure hl (.of_forall fun _ => sq_nonneg _) h.mem.integrable_sq).trans h.bound⟩

theorem quadratic_of_cost (hF : AEStronglyMeasurable F ν) (hG : Integrable G ν)
    (hB : (∫ x, G x ∂ν) ≤ B) (hM : 0 ≤ M) (h : ∀ x, (F x)^2 ≤ M*G x) :
    Quadratic ν F (M*B) := by
  have hi : Integrable (fun x => (F x)^2) ν := (hG.const_mul M).mono'
    ((hF.aemeasurable.pow_const 2).aestronglyMeasurable) (.of_forall fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h x)
  refine ⟨(memLp_two_iff_integrable_sq hF).mpr hi,?_⟩
  exact (integral_mono hi (hG.const_mul M) h).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hB hM))

theorem Quadratic.sub (h : Quadratic ν F C) (hg : MemLp G 2 ν) :
    Quadratic ν (fun x => F x - G x) (2*C + 2*(∫ x, (G x)^2 ∂ν)) := by
  have h₁ := h.mem.integrable_sq.const_mul 2
  have h₂ := hg.integrable_sq.const_mul 2
  have hm : MemLp (fun x => F x - G x) 2 ν := h.mem.sub hg
  refine ⟨hm,(integral_mono hm.integrable_sq (h₁.add h₂) (fun x => ?_)).trans ?_⟩
  · simp only [Pi.add_apply]
    linarith [sq_nonneg (F x + G x)]
  simp only [Pi.add_apply]
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  linarith [h.bound]

theorem Quadratic.l1 [IsFiniteMeasure ν] (ha : ∀ n, Quadratic ν (A n) C) (hg : MemLp G 2 ν)
    (h : Small ν (fun n x => A n x - G x)) :
    Tendsto (fun n => ∫ x, |A n x - G x| ∂ν) atTop (𝓝 0) :=
  h.l1 (fun n => ((ha n).sub hg).mem) (fun n => ((ha n).sub hg).bound)

#print axioms quadratic_mono
#print axioms quadratic_of_cost
#print axioms Quadratic.sub
#print axioms Quadratic.l1

end NonLocalLib.Kernel.BondPassage
