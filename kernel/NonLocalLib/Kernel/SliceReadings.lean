module

public import NonLocalLib.Kernel.SliceProjection
public import NonLocalLib.Kernel.SliceRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The antiplane scalar and longitudinal vector readings -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}

def transverse (d : ℕ) : Projection (Body d) ℝ where
  read := Prod.snd
  meas := measurable_snd
  zero _ := rfl
  lipschitz _ _ _ := le_rfl

def readAlong (q : Body d) (p : Body d × Body d) : ℝ := ⟪p.2,direction q p.1⟫

theorem readAlong_meas (q : Body d) : Measurable (readAlong q) := by
  have hj : Continuous (fun p : Body d × Body d => ⟪p.2,p.1⟫) := by fun_prop
  have hk : Continuous (fun p : Body d × Body d => ⟪p.2,q⟫) := by fun_prop
  have hs : MeasurableSet {p : Body d × Body d | p.1 = 0} :=
    (measurableSet_singleton _).preimage measurable_fst
  have he : readAlong q = fun p : Body d × Body d =>
      if p.1 = 0 then ⟪p.2,q⟫ else ‖p.1‖⁻¹ * ⟪p.2,p.1⟫ := by
    ext p
    by_cases h : p.1 = 0 <;> simp [readAlong,direction,h,real_inner_smul_right]
  rw [he]
  exact Measurable.ite hs hk.measurable (measurable_fst.norm.inv.mul hj.measurable)

theorem readAlong_lip {q : Body d} (hq : ‖q‖ = 1) (ξ x y : Body d) :
    ‖readAlong q (ξ,x) - readAlong q (ξ,y)‖ ≤ ‖x-y‖ := by
  unfold readAlong
  rw [← inner_sub_left]
  exact (norm_inner_le_norm (𝕜 := ℝ) (x-y) (direction q ξ)).trans_eq
    (by rw [dir_unit hq,mul_one])

def longitudinal {q : Body d} (hq : ‖q‖ = 1) : Projection (Body d) (Body d) :=
  ⟨readAlong q,readAlong_meas q,fun ξ => inner_zero_left (direction q ξ),readAlong_lip hq⟩

theorem longitudinal_increment {q : Body d} (hq : ‖q‖ = 1) (ξ x y : Body d) :
    (longitudinal hq).read (ξ,x) - (longitudinal hq).read (ξ,y) =
      ⟪x-y,direction q ξ⟫ := (inner_sub_left _ _ _).symm

theorem transverse_increment (ξ : Body d) (x y : ℝ) :
    (transverse d).read (ξ,x) - (transverse d).read (ξ,y) = x-y := rfl

#print axioms readAlong_meas
#print axioms readAlong_lip
#print axioms longitudinal_increment
#print axioms transverse_increment
end NonLocalLib.Kernel.SliceLimit
