module

public import NonLocalLib.Application.N20Tails
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use uniform boundedness to derive the strict contraction from
algebraic spanning, without assuming a stable decomposition constant. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

omit [CompleteSpace E] in
lemma squared {A : E →L[ℝ] E} {q : ℝ} (h : 0 ≤ q)
    (bound : ∀ v, ‖v‖ = 1 → ‖A v‖^2 ≤ q) : ‖A‖^2 ≤ q := by
  have hle : ‖A‖ ≤ √q := opNorm_le_of_unit_norm (sqrt_nonneg _) fun x hx =>
    Real.le_sqrt_of_sq_le (bound x hx)
  exact (sq_le_sq' (by linarith [norm_nonneg A,sqrt_nonneg q]) hle).trans_eq
    (Real.sq_sqrt h)

def Window (l : List (Block E)) := {x : E // ‖x‖^2 - ‖sweep l x‖^2 ≤ 1}

lemma bounded (l : List (Block E)) (span : total l = ⊤) :
    ∃ C : ℝ, ∀ x : Window l, ‖x.val‖ ≤ C := by
  let f : Window l → E →L[ℝ] ℝ := fun x => InnerProductSpace.toDual ℝ E x.val
  have pointwise : ∀ v, ∃ C : ℝ, ∀ x, ‖f x v‖ ≤ C := by
    intro v
    obtain ⟨c,h⟩ := attainable (show v ∈ total l by rw [span]; trivial)
    refine ⟨(1+‖v‖^2+c)/2,fun x => ?_⟩
    have lo := lower h x.val
    have hi := lower h (-x.val)
    rw [norm_sub_sq_real] at lo
    rw [map_neg,norm_neg,norm_sub_sq_real,norm_neg,inner_neg_left] at hi
    change ‖⟪x.val,v⟫‖ ≤ _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [lo,hi,x.property]
  obtain ⟨C,hC⟩ := banach_steinhaus pointwise
  refine ⟨C,fun x => ?_⟩
  simpa only [f,LinearIsometryEquiv.norm_map] using hC x

lemma strict (l : List (Block E)) (span : total l = ⊤) : ‖sweep l‖^2 < 1 := by
  obtain ⟨C,hC⟩ := bounded l span
  let t := |C| + 2
  have p : 1 < t := by unfold t; linarith [abs_nonneg C]
  have pt : 0 < t := by linarith
  have ht : 1 < t^2 := by nlinarith
  have hq : 0 < 1 - 1/t^2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr ht)
  apply lt_of_le_of_lt _ (show 1-1/t^2 < 1 from sub_lt_self _ (by positivity))
  apply squared hq.le
  intro v hv
  have h : 1 < ‖t • v‖^2 - ‖sweep l (t • v)‖^2 := by
    by_contra! bad
    have top : ‖t • v‖ ≤ C := hC ⟨_,bad⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pt,hv,mul_one] at top
    unfold t at top
    linarith [le_abs_self C]
  rw [map_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos pt,hv,mul_one,mul_pow] at h
  rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  nlinarith only [h]

theorem solve (l : List (Block E)) (span : total l = ⊤) (v : E) :
    ∃ x, x - adjoint (sweep l) (sweep l x) = v := by
  have h : ‖adjoint (sweep l) ∘L sweep l‖ < 1 := by
    rw [norm_adjoint_comp_self,← sq]
    exact strict l span
  obtain ⟨u,hu⟩ := isUnit_one_sub_of_norm_lt_one h
  refine ⟨(↑u⁻¹ : E →L[ℝ] E) v,?_⟩
  change ((1 - adjoint (sweep l) ∘L sweep l) * (↑u⁻¹ : E →L[ℝ] E)) v = v
  rw [← hu,Units.mul_inv]
  rfl

end NonLocalLib.Application.N20.XZ
