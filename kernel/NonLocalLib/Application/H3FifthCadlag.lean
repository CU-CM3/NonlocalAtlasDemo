module

public import NonLocalLib.Application.H3FifthNoFixed
public import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H3 · Jointly measurable evaluation of càdlàg spatial paths and their left limits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3Fifth

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
variable {Ω W I : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
    {P : Measure Ω} {Q : Measure W} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {β c t s r x u v δ ε : ℝ}
open NonLocalLib.Kernel.InverseClock Function
namespace Change
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {A : Ω → ℝ → E} {U : W → ℝ → ℝ}


def upperMesh (n : ℕ) (t : ℝ) :=
  ((⌊t*((n:ℝ)+1)⌋ : ℝ)+1)/((n:ℝ)+1)

theorem upperMesh_limit (t : ℝ) : Tendsto (fun n => upperMesh n t) atTop (𝓝[>] t) := by
  have hl (n : ℕ) : t < upperMesh n t := by
    unfold upperMesh
    exact (lt_div_iff₀ (by positivity)).mpr (Int.lt_floor_add_one _)
  have hu (n : ℕ) : upperMesh n t ≤ t + mesh n := by
    unfold upperMesh mesh
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact add_le_add_left (Int.floor_le _) _
  have hm : Tendsto (fun n => t + mesh n) atTop (𝓝 t) := by simpa using mesh_limit.const_add t
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm (fun n => (hl n).le) hu,
      Eventually.of_forall hl⟩

omit [SecondCountableTopology E] in
theorem joint (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t)) :
    Measurable (fun p : Ω × ℝ => A p.1 p.2) := by
  have h (n : ℕ) : Measurable (fun p : Ω × ℝ => A p.1 (upperMesh n p.2)) := by
    have hs : Measurable (fun p : Ω × ℤ => A p.1 (((p.2:ℝ)+1)/((n:ℝ)+1))) :=
      measurable_from_prod_countable_left fun k => hm (((k:ℝ)+1)/((n:ℝ)+1))
    exact hs.comp (measurable_fst.prodMk (measurable_snd.mul_const ((n:ℝ)+1)).floor)
  apply measurable_of_tendsto_metrizable h
  exact tendsto_pi_nhds.mpr fun p => ((ha p.1).isRightContinuous p.2).tendsto.comp
    (upperMesh_limit p.2)

omit [SecondCountableTopology E] in
theorem joint_left (ha : ∀ ω, IsCadlag (A ω)) (hm : ∀ t, Measurable (fun ω => A ω t)) :
    Measurable (fun p : Ω × ℝ => leftLim (A p.1) p.2) := by
  have h (n : ℕ) : Measurable (fun p : Ω × ℝ => A p.1 (p.2-mesh n)) :=
    (joint ha hm).comp (measurable_fst.prodMk (measurable_snd.sub_const _))
  apply measurable_of_tendsto_metrizable h
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨l,hl⟩ := (ha p.1).tendsto_nhdsLT p.2
  rw [leftLim_eq_of_tendsto hl]
  exact hl.comp (mesh_left p.2)

#print axioms joint
#print axioms joint_left

end Change

end NonLocalLib.Application.H3Fifth
