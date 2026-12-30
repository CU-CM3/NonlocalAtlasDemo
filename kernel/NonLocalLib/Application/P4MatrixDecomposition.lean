module

public import NonLocalLib.Application.P4MatrixAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Paired endpoint decomposition and its constant-coefficient specialization

The paired matrix acts in the decomposition obtained by interchanging
endpoints. With constant shear modulus the printed formula also applies.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

variable {u : V → V}

def pressure (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x : V) : ℝ :=
  tau s w κ η x * dilation (dom s) w (projected u) dist x

def scalarFlux (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x y : V) : ℝ :=
  omega s w x y * (sigma s w κ η x * (meanTensor s w u x).trace)

/-- Difference of the displacements in the order used for -L. -/
def fromBase (u : V → V) (x y : V) := u x - u y

theorem fromBase_square (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s)) (x : V) :
    MemLp (fromBase u x) 2 (dom s) := by
  have := H.rows.finite
  exact (memLp_const (u x)).sub hu

theorem projection_flip (u : V → V) (x y : V) :
    ⟪x-y,u x - u y⟫ = projected u x y * dist x y := by
  rw [projected_dist,← neg_sub y x,← neg_sub (u y) (u x),
    inner_neg_left,inner_neg_right,neg_neg,real_inner_comm]

theorem cross_action_value (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ)
    (u : V → V) (x z : V) :
    crossAction s (crossTerm s w κ η x) (fromBase u x) z =
      pressure s w κ η u z • rowVector w x z := by
  rw [crossAction,pressure,dilation,rowVector,smul_smul,← integral_const_mul,
    ← integral_mul_const,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with y
  have he : fromBase u x y - fromBase u x z = u z - u y := by unfold fromBase; abel
  rw [he,crossTerm,op_scale,rankOne_apply,projection_flip,smul_smul]
  congr 1
  ring

theorem base_action_value (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x : V) :
    (∫ y, baseLine s w κ η x y (fromBase u x y) ∂dom s) =
      pressure s w κ η u x • firstRow s w x := by
  rw [pressure,dilation,← integral_const_mul,← integral_smul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [baseLine,op_scale,rankOne_apply,rowVector,real_inner_smul_left,fromBase,
    projection_flip,smul_smul]

theorem scalar_action (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s)) (hx : x ∈ s)
    (y : V) : scalarFlux s w κ η u x y • direction x y =
      pressure s w κ η u x • rowVector w x y := by
  by_cases h : x = y
  · simp [direction,rowVector,h]
  have hd := dist_ne_zero.mpr h
  obtain ⟨c,hc,hb⟩ := H.rows.lower
  have hm := (hc.trans_le (hb x hx)).ne'
  rw [scalarFlux,tensor_trace H.rows hu hx,trace,omega,direction,
    pressure,rowVector,tau,smul_smul,smul_smul]
  congr 1
  unfold dom
  field_simp

/-- The two-endpoint pressure divergence. -/
def pressureAction (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ)
    (u : V → V) (x y : V) : V :=
  (scalarFlux s w κ η u x y + scalarFlux s w κ η u y x) • direction x y

theorem pressure_action (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s))
    (hx : x ∈ s) {y : V} (hy : y ∈ s) :
    pressureAction s w κ η u x y = pressure s w κ η u y • rowVector w x y +
      pressure s w κ η u x • rowVector w x y := by
  rw [pressureAction,add_smul,scalar_action H hu hx,add_comm]
  have h := scalar_action H hu hy x
  rw [direction_rev x y,rowVector,H.symmetric x hx y hy,← neg_sub x y,
    smul_neg,smul_neg,smul_neg,neg_inj] at h
  exact congrArg (· + _) h

#print axioms fromBase_square
#print axioms projection_flip
#print axioms cross_action_value
#print axioms base_action_value
#print axioms scalar_action
#print axioms pressure_action

end NonLocalLib.Application.P4.Body

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open InnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {x : V}

variable {u : V → V}

/-- Shear contribution inside (7a). -/
def shearAction (w : V → V → ℝ) (η : V → ℝ) (u : V → V) (x y : V) : V :=
  WithLp.toLp 2 ((shearFlux w η u x y + shearFlux w η u y x).mulVec (direction x y).ofLp)

/-- The negative of the operator L in (12). -/
def negativeL (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) (x : V) : V :=
  (∫ y, shearAction w η u x y ∂dom s) + ∫ y, pressureAction s w κ η u x y ∂dom s

def kernel28 (e : Endpoints) (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x y : V) : Op3 :=
  phiOne e w η x y + phiTwo s w κ η x y

theorem kernel28_action_int (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s)
    (hu : MemLp u 2 (dom s)) :
    Integrable (fun y => kernel28 e s w κ η x y (u y)) (dom s) := by
  have h₁ := action_integrable (phiOne_square e H hx) hu
  have h₂ := (phiTwo_action H hx hu).1
  exact (h₁.add h₂).congr (ae_of_all _ fun _ => rfl)

theorem kernel28_separate (e : Endpoints) (H : Coefficients s w κ η) (hx : x ∈ s)
    (hu : MemLp u 2 (dom s)) :
    (∫ y, kernel28 e s w κ η x y (fromBase u x y) ∂dom s) =
      matrix29 e s w κ η x (u x) - ∫ y, kernel28 e s w κ η x y (u y) ∂dom s := by
  have hk : Integrable (kernel28 e s w κ η x) (dom s) :=
    (phiOne_int e H hx).add (phiTwo_int H hx)
  change _ = (∫ y, kernel28 e s w κ η x y ∂dom s) (u x) - _
  rw [ContinuousLinearMap.integral_apply hk,← integral_sub
    (hk.apply_continuousLinearMap _) (kernel28_action_int e H hx hu)]
  exact integral_congr_ae (ae_of_all _ fun _ => map_sub _ _ _)

theorem shear_row (H : Coefficients s w κ η) (hx : x ∈ s) (hu : MemLp u 2 (dom s)) :
    Integrable (shearAction w η u x) (dom s) ∧
    (∫ y, shearAction w η u x y ∂dom s) =
      ∫ y, phiOne .paired w η x y (fromBase u x y) ∂dom s := by
  have hs : shearAction w η u x =ᵐ[dom s] fun y => phiOne .paired w η x y (fromBase u x y) := by
    filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
    rw [shearAction,shear_flux_action H hx hy]
    rfl
  exact ⟨(action_integrable (phiOne_square _ H hx) (fromBase_square H hu x)).congr hs.symm,
    integral_congr_ae hs⟩

theorem pressure_row (H : Coefficients s w κ η) (hx : x ∈ s) (hu : MemLp u 2 (dom s)) :
    Integrable (pressureAction s w κ η u x) (dom s) ∧
    (∫ y, pressureAction s w κ η u x y ∂dom s) =
      ∫ y, phiTwo s w κ η x y (fromBase u x y) ∂dom s := by
  obtain ⟨_,hc,he⟩ := phiTwo_action H hx (fromBase_square H hu x)
  have hi : Integrable (fun y => pressure s w κ η u x • rowVector w x y) (dom s) :=
    (pressure s w κ η u x • ContinuousLinearMap.id ℝ V).integrable_comp (H.vector_int hx)
  have hs : pressureAction s w κ η u x =ᵐ[dom s] fun y =>
      crossAction s (crossTerm s w κ η x) (fromBase u x) y +
        pressure s w κ η u x • rowVector w x y := by
    filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet] with y hy
    rw [pressure_action H hu hx hy,cross_action_value]
  refine ⟨(hc.add hi).congr hs.symm,?_⟩
  rw [he,integral_congr_ae hs,integral_add hc hi,integral_smul,base_action_value]
  rfl

/-- Identification of the local matrix at variable shear. Every input
is from the coefficient hypotheses and membership in L². -/
theorem paired_decomposition (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s))
    (hx : x ∈ s) :
    Integrable (shearAction w η u x) (dom s) ∧
    Integrable (pressureAction s w κ η u x) (dom s) ∧
    Integrable (fun y => kernel28 .paired s w κ η x y (u y)) (dom s) ∧
    negativeL s w κ η u x = matrix29 .paired s w κ η x (u x) -
      ∫ y, kernel28 .paired s w κ η x y (u y) ∂dom s := by
  obtain ⟨ha,he⟩ := shear_row H hx hu
  obtain ⟨hb,hf⟩ := pressure_row H hx hu
  have hv := fromBase_square H hu x
  refine ⟨ha,hb,kernel28_action_int _ H hx hu,?_⟩
  rw [negativeL,he,hf,← kernel28_separate .paired H hx hu,
    ← integral_add (action_integrable (phiOne_square .paired H hx) hv) (phiTwo_action H hx hv).1]
  rfl

theorem constant_decomposition (H : Coefficients s w κ η) (hu : MemLp u 2 (dom s))
    (hx : x ∈ s) (hc : ∀ᵐ y ∂dom s, η y = η x) :
    negativeL s w κ η u x = matrix29 .printed s w κ η x (u x) -
      ∫ y, kernel28 .printed s w κ η x y (u y) ∂dom s := by
  rw [(paired_decomposition H hu hx).2.2.2,endpoints_agree H hx hc]
  congr 1
  apply integral_congr_ae
  filter_upwards [hc] with y hy
  simp only [kernel28,phiOne,Endpoints.other,hy]

#print axioms kernel28_action_int
#print axioms kernel28_separate
#print axioms shear_row
#print axioms pressure_row
#print axioms paired_decomposition
#print axioms constant_decomposition

end NonLocalLib.Application.P4.Body
