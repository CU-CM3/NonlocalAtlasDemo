module

public import NonLocalLib.Application.P10StateBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition and transposition of force entries
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']


theorem clm_add (f g : V →L[ℝ] U) (a : V) : (f+g) a = f a + g a := rfl
theorem clm_sub (f g : V →L[ℝ] U) (a : V) : (f-g) a = f a - g a := rfl
theorem clm_zero (a : V) : (0 : V →L[ℝ] U) a = 0 := rfl

namespace Consistent
variable {R : Bridge U V Z} (A B : Consistent R)

def add : Consistent R where
  micro n := A.micro n + B.micro n
  regular := A.regular + B.regular
  uniform := by
    obtain ⟨a,ha⟩ := A.uniform
    obtain ⟨b,hb⟩ := B.uniform
    exact ⟨a+b,fun n => (norm_add_le _ _).trans (add_le_add (ha n) (hb n))⟩
  strong u := by
    simpa only [clm_add,map_add,add_sub_add_comm,zero_add]
      using (A.strong u).add (B.strong u)

def sub : Consistent R where
  micro n := A.micro n - B.micro n
  regular := A.regular - B.regular
  uniform := by
    obtain ⟨a,ha⟩ := A.uniform
    obtain ⟨b,hb⟩ := B.uniform
    exact ⟨a+b,fun n => (norm_sub_le _ _).trans (add_le_add (ha n) (hb n))⟩
  strong u := by
    have h := (A.strong u).sub (B.strong u)
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [clm_sub,clm_sub,map_sub,sub_sub_sub_comm]

def comp : Consistent R where
  micro n := (A.micro n).comp (B.micro n)
  regular := A.regular.comp B.regular
  uniform := by
    obtain ⟨a,ha⟩ := A.uniform
    obtain ⟨b,hb⟩ := B.uniform
    refine ⟨a*b,fun n => ((A.micro n).opNorm_comp_le _).trans ?_⟩
    exact mul_le_mul (ha n) (hb n) (norm_nonneg _) ((norm_nonneg _).trans (ha n))
  strong u := A.propagate (B.strong u)

def small (R : Bridge U V Z) (T : ℕ → V →L[ℝ] V)
    (ht : Tendsto (fun n => ‖T n‖) atTop (𝓝 0)) : Consistent R where
  micro := T
  regular := 0
  uniform := by
    obtain ⟨a,ha⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
    exact ⟨a,fun n => by simpa using ha _ (mem_range_self n)⟩
  strong u := by
    simp only [clm_zero,map_zero,sub_zero]
    refine squeeze_zero_norm (fun n => ((T n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (R.le n u) (norm_nonneg _))) ?_
    simpa only [zero_mul] using ht.mul_const ‖u‖

def one (R : Bridge U V Z) : Consistent R where
  micro _ := .id ℝ V
  regular := .id ℝ U
  uniform := ⟨1,fun _ => ContinuousLinearMap.norm_id_le⟩
  strong u := by simp

end Consistent

/-- The pairing is compatible with the *entire* sampling sequence. -/
structure Pairing (R : Bridge U V Z) (T : Bridge U' V' Z') where
  bulk : V →L[ℝ] V' →L[ℝ] ℝ
  limit : Z →L[ℝ] U' →L[ℝ] ℝ
  onSamples : ∀ u z, Tendsto (fun n => bulk (R.sample n u) (T.sample n z)) atTop
    (𝓝 (limit (R.embed u) z))

variable {R : Bridge U V Z} {T : Bridge U' V' Z'}

/-- A force entry and its exact transpose on the dual exponent. -/
structure Entry (D : Pairing R T) where
  direct : Consistent R
  dual : Consistent T
  adjoint : ∀ n u z, D.bulk (direct.micro n u) z = D.bulk u (dual.micro n z)

namespace Entry
variable {D : Pairing R T} (A B : Entry D)

def plus : Entry D where
  direct := A.direct.add B.direct
  dual := A.dual.add B.dual
  adjoint n u z := by
    change D.bulk (A.direct.micro n u + B.direct.micro n u) z =
      D.bulk u (A.dual.micro n z + B.dual.micro n z)
    rw [map_add,clm_add,map_add,A.adjoint,B.adjoint]

def minus : Entry D where
  direct := A.direct.sub B.direct
  dual := A.dual.sub B.dual
  adjoint n u z := by
    change D.bulk (A.direct.micro n u - B.direct.micro n u) z =
      D.bulk u (A.dual.micro n z - B.dual.micro n z)
    rw [map_sub,clm_sub,map_sub,A.adjoint,B.adjoint]

def after : Entry D where
  direct := A.direct.comp B.direct
  dual := B.dual.comp A.dual
  adjoint n u z := (A.adjoint n (B.direct.micro n u) z).trans
    (B.adjoint n u (A.dual.micro n z))

def identity (D : Pairing R T) : Entry D where
  direct := Consistent.one R
  dual := Consistent.one T
  adjoint _ _ _ := rfl

end Entry

end NonLocalLib.Application.P10.Periodic.State
