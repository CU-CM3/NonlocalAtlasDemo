module

public import NonLocalLib.Application.I6FifthRaised
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense test loads for arbitrary large Laplacian shifts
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
namespace Form
variable (D : Form T B A)

variable {m : ℝ}

def poisson (f : Lp ℝ 2 (baseVol T)) (v : F) :=
  ∀ w : F, ⟪f,B.inc w⟫ = ⟪D.grad v,D.grad w⟫

def lapLoads (m : ℝ) : Submodule ℝ (Lp ℝ 2 (baseVol T)) where
  carrier := {x | ∃ v ∈ D.strong, D.poisson (x-m • B.inc v) v}
  zero_mem' := ⟨0,D.strong.zero_mem,by intro w; simp⟩
  add_mem' := by
    rintro x y ⟨v,hv,hx⟩ ⟨w,hw,hy⟩
    refine ⟨v+w,D.strong.add_mem hv hw,?_⟩
    intro z
    rw [map_add,map_add,smul_add,add_sub_add_comm,inner_add_left,inner_add_left,hx z,hy z]
  smul_mem' := by
    rintro r x ⟨v,hv,hx⟩
    refine ⟨r • v,D.strong.smul_mem _ hv,?_⟩
    intro z
    rw [map_smul,map_smul,smul_comm m r,← smul_sub,real_inner_smul_left,real_inner_smul_left,hx z]

theorem lap_energy {x : Lp ℝ 2 (baseVol T)} {v : F}
    (hx : D.poisson (x-m • B.inc v) v) :
    ‖x-m • B.inc v‖^2 + 2*m*‖D.grad v‖^2 + m^2*‖B.inc v‖^2 = ‖x‖^2 := by
  have he := hx v
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_right]
  linarith only [congrArg (fun t => 2*m*t) he]

theorem larger (ha : 1 ≤ A) (hm : A ≤ m)
    (dense : Dense (D.shifted : Set (Lp ℝ 2 (baseVol T)))) :
    Dense (D.lapLoads m : Set (Lp ℝ 2 (baseVol T))) := by
  have hp := zero_lt_one.trans_le ha
  have hm' := hp.trans_le hm
  have hq : 0 < m^2-(m-A)^2 := by nlinarith [mul_pos hp hm']
  apply dense_transfer _ _ hq (sq_nonneg (m-A)) dense
  rintro x ⟨v,hv,hx⟩
  let f := x-A • B.inc v
  have hf : D.poisson f v := by
    intro w
    rw [show f = x-A • B.inc v from rfl,inner_sub_left,real_inner_smul_left,hx w,add_sub_cancel_right]
  have hle : ‖f‖^2 ≤ ‖x‖^2 := by
    unfold f
    linarith only [D.lap_energy hf,mul_nonneg (by positivity : 0 ≤ 2*A) (sq_nonneg ‖D.grad v‖),
      mul_nonneg (sq_nonneg A) (sq_nonneg ‖B.inc v‖)]
  have hmem : f + m • B.inc v ∈ D.lapLoads m :=
    ⟨v,hv,by rw [add_sub_cancel_right]; exact hf⟩
  refine ⟨(A/m) • (f + m • B.inc v),(D.lapLoads m).smul_mem _ hmem,?_⟩
  have hw : m • (x - (A/m) • (f + m • B.inc v)) = (m-A) • f := by
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hm'.ne',sub_smul,smul_add]
    unfold f
    rw [smul_sub,smul_sub,smul_comm A m]
    abel
  have hn (u : Lp ℝ 2 (baseVol T)) : m^2*‖u‖^2 = ‖m • u‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rw [sub_add_cancel,hn,hw,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

#print axioms larger

end Form

end NonLocalLib.Application.I6.Graded.Fifth
