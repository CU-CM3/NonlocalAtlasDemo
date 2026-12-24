module

public import NonLocalLib.Application.I8
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.I8.Cross

/-!
# I8 · Weighted exterior data for the Dirichlet problem

For the zero-extension energy space, the exterior-to-interior part of
the squared norm is the squared L² norm of √K(y,x) v(x). This allows
the exterior datum to be paired by weighting it in the same way. The
ordinary exterior L² norm of the normal derivative is never assumed.
-/

variable {X Y E Q : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Q]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Q} [SFinite μ] [SFinite ν]

local notation "H" => Lp ℝ 2 μ
local notation "Z" => Lp ℝ 2 ν
local notation "Pair" => Lp ℝ 2 (ν.prod μ)

variable {K : Y → X → ℝ}

def lift (K : Y → X → ℝ) (z : Z) (p : Y × X) := √(K p.1 p.2) * z p.1

/-- Formula (2.4) for the normal derivative of a zero-exterior test. -/
def normal (μ : Measure X) (K : Y → X → ℝ) (v : Lp ℝ 2 μ) (y : Y) :=
  -(∫ x, K y x * v x ∂μ)

private theorem pairing (hk : ∀ y x, 0 ≤ K y x)
    (z : Z) (hz : MemLp (lift K z) 2 (ν.prod μ))
    (v : H) (V : Pair) (rep : ⇑V =ᵐ[ν.prod μ] fun p => √(K p.1 p.2)*v p.2) :
    Integrable (fun y => z y * normal μ K v y) ν ∧
    ⟪hz.toLp _, V⟫ = -(∫ y, z y * normal μ K v y ∂ν) := by
  let F := fun p : Y × X => z p.1 * (K p.1 p.2 * v p.2)
  have he : (fun p => ⟪hz.toLp _ p,V p⟫) =ᵐ[ν.prod μ] F := by
    filter_upwards [hz.coeFn_toLp,rep] with p h₁ h₂
    rw [h₁,h₂,lift]
    simp only [Real.inner_apply,F]
    have sq := Real.sq_sqrt (hk p.1 p.2)
    linear_combination v p.2 * z p.1 * sq
  have hi : Integrable F (ν.prod μ) := (L2.integrable_inner (𝕜 := ℝ) (hz.toLp _) V).congr he
  have e : (fun y => z y * normal μ K v y) =
      fun y => -(∫ x, F (y,x) ∂μ) := by
    funext y
    simp only [normal,F,integral_const_mul,mul_neg]
  rw [e]
  refine ⟨hi.integral_prod_left.neg,?_⟩
  rw [L2.inner_def,integral_congr_ae he,integral_prod F hi,integral_neg,neg_neg]

/-- The two energy components are the interior weighted difference
(with the factor 1/√2) and the exterior-interior interaction. -/
structure Energy (I : E →L[ℝ] H) (K : Y → X → ℝ) (ν : Measure Y) (ρ : Measure Q) where
  D : E →L[ℝ] Lp ℝ 2 ρ
  R : E →L[ℝ] Lp ℝ 2 (ν.prod μ)
  rep : ∀ v, ⇑(R v) =ᵐ[ν.prod μ] fun p => √(K p.1 p.2) * I v p.2
  normDef : ∀ v, ‖D v‖^2 + ‖R v‖^2 = ‖v‖^2

namespace Energy

variable {I : E →L[ℝ] Lp ℝ 2 μ} (A : Energy (μ := μ) I K ν ρ)

omit [CompleteSpace E] [SFinite μ] [SFinite ν] in
theorem pairing_eq (v w : E) :
    (∫ p, ⟪A.D v p,A.D w p⟫ ∂ρ) + (∫ p, ⟪A.R v p,A.R w p⟫ ∂ν.prod μ) = ⟪v,w⟫ := by
  rw [← L2.inner_def,← L2.inner_def]
  have a := A.normDef (v+w)
  rw [map_add,map_add,norm_add_sq_real,norm_add_sq_real,norm_add_sq_real] at a
  linarith only [A.normDef v,A.normDef w,a]

omit [CompleteSpace E] [SFinite μ] [SFinite ν] in
theorem norm_le : ‖A.R‖ ≤ 1 := by
  refine A.R.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (A.normDef v))

/-- A test is given together with the L² representative of its
Dirichlet fractional Laplacian, in the sense of the energy form. -/
def Test (q : E) (g : H) := ∀ v : E,
  (∫ p, ⟪A.D q p,A.D v p⟫ ∂ρ) + (∫ p, ⟪A.R q p,A.R v p⟫ ∂ν.prod μ) = ⟪g,I v⟫

def VeryWeak (f : StrongDual ℝ E) (z : Z) (u : H) := ∀ q g, A.Test q g →
  Integrable (fun y => z y * normal μ K (I q) y) ν ∧
  ⟪u,g⟫ = f q - (∫ y, z y * normal μ K (I q) y ∂ν)

omit [SFinite μ] [SFinite ν] in
theorem test_all (g : H) : ∃ q, A.Test q g := by
  let q := (InnerProductSpace.toDual ℝ E).symm ((innerSL ℝ g).comp I)
  refine ⟨q, fun v => ?_⟩
  rw [A.pairing_eq]
  unfold q
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

-- claim: I8-result-2@2
/-- Theorem 3.5 and Definition 3.3, with a weighted data condition.
The exterior part is fixed as z. The estimate uses the actual weighted
cross norm of the datum for the kernel K(y,x)=C(N,s)/|x-y|^(N+2s).
The conclusion includes integrability of every normal pairing. -/
theorem weighted (hk : ∀ y x, 0 ≤ K y x)
    (f : StrongDual ℝ E) (z : Z) (hz : MemLp (lift K z) 2 (ν.prod μ)) :
    (∃! u : H, A.VeryWeak f z u) ∧
    ∀ u : H, A.VeryWeak f z u → ‖u‖ ≤ ‖I‖ * (‖f‖ + ‖hz.toLp _‖) := by
  let F := f + (innerSL ℝ (hz.toLp _)).comp A.R
  let U := (InnerProductSpace.toDual ℝ E).symm F
  have weak : A.VeryWeak f z (I U) := by
    intro q g hg
    obtain ⟨hi,he⟩ := pairing hk z hz (I q) (A.R q) (A.rep q)
    refine ⟨hi,?_⟩
    have e := hg U
    rw [A.pairing_eq] at e
    rw [real_inner_comm,← e,real_inner_comm U q]
    have hr : ⟪U,q⟫ = F q := InnerProductSpace.toDual_symm_apply
    rw [hr]
    change f q + ⟪hz.toLp _, A.R q⟫ = _
    rw [he,sub_eq_add_neg]
  have unique (u : H) (h : A.VeryWeak f z u) : u = I U := by
    apply ext_inner_right ℝ
    intro g
    obtain ⟨q,hq⟩ := A.test_all g
    rw [(h q g hq).2,(weak q g hq).2]
  refine ⟨⟨I U,weak,unique⟩,?_⟩
  intro u hu
  rw [unique u hu]
  refine (I.le_opNorm U).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [show ‖U‖ = ‖F‖ from (InnerProductSpace.toDual ℝ E).symm.norm_map _]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine ((innerSL ℝ (hz.toLp _)).opNorm_comp_le A.R).trans ?_
  rw [innerSL_apply_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) A.norm_le

#print axioms weighted

end Energy
end NonLocalLib.Application.I8.Cross
end
