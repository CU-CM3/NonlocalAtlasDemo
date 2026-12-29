module
public import NonLocalLib.Kernel.TraceLinear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The covectors with a mean trace form a real subspace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {w : E → E} {p q : E}
def projectable (w : E → E) (x n p : E) :=
  ∃ a : ℝ, capTrace (fun z => ⟪w z,p⟫) x n a

theorem projectable.add (hp : projectable w x n p) (hq : projectable w x n q)
    (hi : Integrable w volume) : projectable w x n (p+q) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  exact ⟨a+b,by simpa only [inner_add_right] using ha.add hb (Integrable.inner_const hi p) (Integrable.inner_const hi q)⟩

theorem projectable.scale (hp : projectable w x n p) (hi : Integrable w volume) (r : ℝ) :
    projectable w x n (r • p) := by
  obtain ⟨a,ha⟩ := hp
  let L := ContinuousLinearMap.mul ℝ ℝ r
  have h := ha.map (Integrable.inner_const hi p) L.lipschitzWith
  refine ⟨r*a,?_⟩
  simp only [real_inner_smul_right]
  exact h

def projections (hi : Integrable w volume) (x n : E) : Submodule ℝ E where
  carrier := {p | projectable w x n p}
  add_mem' hp hq := projectable.add hp hq hi
  zero_mem' := ⟨0,by simpa using capTrace.zero (F:=ℝ) x n⟩
  smul_mem' a _ hp := projectable.scale hp hi a

theorem transverse_span {ι : Type*} (B : Basis ι ℝ E) (hi : Integrable w volume)
    (hn : ‖n‖ = 1)
    (hp : ∀ i j, ⟪n,B i+B j⟫ ≠ 0 → projectable w x n (B i+B j)) :
    ∀ p : E, projectable w x n p := by
  have hg : ∃ j, ⟪n,B j⟫ ≠ 0 := by
    by_contra! he
    have ht : (innerSL ℝ n).toLinearMap = 0 := B.ext fun i => he i
    have h0 : ⟪n,n⟫ = 0 := DFunLike.congr_fun ht n
    rw [real_inner_self_eq_norm_sq,hn] at h0
    norm_num at h0
  have hsingle (i) (he : ⟪n,B i⟫ ≠ 0) : projectable w x n (B i) := by
    have hg := hp i i (by rw [inner_add_right]; rw [← two_mul]; exact mul_ne_zero (by norm_num) he)
    have hh : (1/2:ℝ) • (B i+B i) = B i := by rw [← two_smul ℝ,smul_smul]; norm_num
    rw [← hh]
    exact hg.scale hi _
  obtain ⟨j,hj⟩ := hg
  let V := projections hi x n
  have hV : Submodule.span ℝ (range B) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change B i ∈ V
    by_cases he : ⟪n,B i⟫ = 0
    · have hm : B i + B j ∈ V := hp i j (by rwa [inner_add_right,he,zero_add])
      simpa only [add_sub_cancel_right] using V.sub_mem hm (show B j ∈ V from hsingle j hj)
    exact hsingle i he
  rw [B.span_eq] at hV
  exact fun p => hV (Submodule.mem_top : p ∈ (⊤ : Submodule ℝ E))

#print axioms projectable.add
#print axioms projectable.scale
#print axioms transverse_span

end NonLocalLib.Kernel.Slicing
