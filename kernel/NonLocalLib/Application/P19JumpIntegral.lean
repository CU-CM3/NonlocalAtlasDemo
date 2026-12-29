module
public import NonLocalLib.Application.P19JumpFormula
public import NonLocalLib.Application.P19JumpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Derive the full jump budget from data in finitely many directions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

theorem Matches.finite (hm : Matches T B) (hd : d = k+1) (hs : BasisData U w B) :
    Integrable T.jump (crackMass T) := by
  have : NeZero d := ⟨by omega⟩
  have hi (i j : Fin d) : Integrable (fun x => |⟪T.jump x,unitRay (B i+B j)⟫ *
      ⟪T.normal x,unitRay (B i+B j)⟫|) (crackMass T) := by
    by_cases hn : B i+B j = 0
    · simp [hn,unitRay]
    obtain ⟨F⟩ := (hs i j hn).fields hn
    exact ((hm i j hn).product_integrable F hd (normalized_norm hn)).abs
  obtain ⟨C,_,hc⟩ := samples_lower B
  have hf : Integrable (fun x => samples B (T.jump x) (T.normal x)) (crackMass T) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
  exact (hf.const_mul C).mono' T.measurable.aestronglyMeasurable
    (T.charts.unit_ae.mono fun x hx => hc _ _ hx)

theorem pair_integrable (hi : Integrable T.jump (crackMass T)) (p q : Body d) :
    Integrable (fun x => ⟪T.jump x,p⟫ * ⟪T.normal x,q⟫) (crackMass T) := by
  have hp : Integrable (fun x => ⟪T.jump x,p⟫) (crackMass T) := Integrable.inner_const hi p
  apply hp.mul_bdd (dot_measurable T.charts.normal q).aestronglyMeasurable (c:=‖q‖)
  filter_upwards [T.charts.unit_ae] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hx,one_mul])

def faceCoeff (T : TraceCarrier k U w) (p q : Body d) (x : Body d) :=
  jumpForm (T.jump x) (T.normal x) p q

theorem face_integrable (hi : Integrable T.jump (crackMass T)) (p q : Body d) :
    Integrable (faceCoeff T p q) (crackMass T) :=
  ((pair_integrable hi p q).add (pair_integrable hi q p)).div_const 2

def faceTensor (hi : Integrable T.jump (crackMass T)) (A : Set (Body d)) :
    Body d →ₗ[ℝ] Body d →ₗ[ℝ] ℝ := by
  let L := fun p q => ∫ x in A, faceCoeff T p q x ∂crackMass T
  have hh (p q) : Integrable (faceCoeff T p q) ((crackMass T).restrict A) :=
    (face_integrable hi p q).integrableOn
  refine LinearMap.mk₂ ℝ L ?_ ?_ ?_ ?_
  · intro p q r
    unfold L
    rw [← integral_add (hh p r) (hh q r)]
    simp only [faceCoeff,LinearMap.map_add₂]
  · intro a p q
    unfold L
    rw [← integral_smul]
    simp only [faceCoeff,LinearMap.map_smul₂]
  · intro p q r
    unfold L
    rw [← integral_add (hh p q) (hh p r)]
    simp only [faceCoeff,map_add]
  intro a p q
  unfold L
  rw [← integral_smul]
  simp only [faceCoeff,map_smul]

#print axioms Matches.finite
#print axioms pair_integrable
#print axioms face_integrable

end NonLocalLib.Application.P19.BoundedDeformation
