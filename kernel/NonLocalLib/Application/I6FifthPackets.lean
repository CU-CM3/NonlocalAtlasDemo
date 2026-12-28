module

public import NonLocalLib.Application.I6FifthWindow
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cosine multiplication preserves the real span of sine products
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
namespace Axes
variable (E : Axes d)

variable (T : Board d h C N ι σ)

def sine (k : Fin d → ℤ) : C(↥(body T), ℝ) :=
  ⟨fun x => E.atom k x.1, (E.atom_cont k).comp continuous_subtypeVal⟩

def cosine (j : Fin d) : C(↥(body T), ℝ) :=
  ⟨fun x => Real.cos (E.angle j x.1),Real.continuous_cos.comp
    ((E.angle_cont j).comp continuous_subtypeVal)⟩

def packet := Submodule.span ℝ (Set.range (E.sine T))

theorem sine_member (k : Fin d → ℤ) : E.sine T k ∈ E.packet T :=
  Submodule.subset_span ⟨_,rfl⟩

theorem changed (k : Fin d → ℤ) (j : Fin d) (r : ℤ) (x : Plane d) :
    E.atom (Function.update k j r) x =
    Real.sin (r * E.angle j x) * ∏ i ∈ Finset.univ.erase j, Real.sin (k i * E.angle i x) := by
  rw [atom,← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem frequency_shift (k : Fin d → ℤ) (j : Fin d) :
    E.cosine T j * E.sine T k = (1/2:ℝ) •
      (E.sine T (Function.update k j (k j+1)) + E.sine T (Function.update k j (k j-1))) := by
  ext x
  change Real.cos (E.angle j x.1) * E.atom k x.1 = (1/2:ℝ) *
    (E.atom (Function.update k j (k j+1)) x.1 + E.atom (Function.update k j (k j-1)) x.1)
  rw [E.changed,E.changed]
  have he := E.changed k j (k j) x.1
  rw [Function.update_eq_self] at he
  rw [he,Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,
    Real.sin_add,Real.sin_sub]
  ring

def multipliers : Subalgebra ℝ C(↥(body T), ℝ) where
  carrier := {g | ∀ w ∈ E.packet T, g*w ∈ E.packet T}
  algebraMap_mem' := by
    intro r w hw
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (E.packet T).smul_mem _ hw
  add_mem' := by
    intro g r hg hr w hw
    rw [add_mul]
    exact (E.packet T).add_mem (hg _ hw) (hr _ hw)
  mul_mem' := by
    intro g r hg hr w hw
    rw [mul_assoc]
    exact hg _ (hr _ hw)

theorem cosine_member (j : Fin d) : E.cosine T j ∈ E.multipliers T := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    rw [E.frequency_shift]
    exact (E.packet T).smul_mem _ ((E.packet T).add_mem (E.sine_member T _) (E.sine_member T _))
  | zero => rw [mul_zero]; exact (E.packet T).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (E.packet T).add_mem h₁ h₂
  | smul r _ _ h₁ => rw [mul_smul_comm]; exact (E.packet T).smul_mem r h₁

#print axioms cosine_member

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
