module

public import NonLocalLib.Application.C9EscapeNegative
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C9DirectPoincare
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# C9 · The affine constraint for an arbitrary Bessel datum
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.C9.Direct

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional
open NonLocalLib.Application.C10 (grad normalization)
open NonLocalLib.Application.C10.Inversion hiding riesz
open NonLocalLib.Application.C10.Average
open scoped ContDiff
open Dirichlet Rotation Scale

variable {n : ℕ} {s p q : ℝ}
local notation "X" => Space n
variable {f : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)]


def boundary (Ω : Set X) (hs : 0 < s) (φ : LpR n p) : Set (LpR n p) :=
  {u | ∀ᵐ x, x ∉ Ω → smoothOp n p hs u x = smoothOp n p hs φ x}

variable (Ω : Set (Space n)) (hs : 0 < s) (φ : LpR n p)

theorem belongs : φ ∈ boundary Ω hs φ := ae_of_all _ fun _ _ => rfl

theorem boundary_closed : IsClosed (boundary Ω hs φ) := by
  apply IsSeqClosed.isClosed
  intro f u hf hu
  have ht := ((smoothOp n p hs).continuous.tendsto u).comp hu
  obtain ⟨j,_,h⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hx : ∀ᵐ x, ∀ i, x ∉ Ω → smoothOp n p hs (f i) x = smoothOp n p hs φ x :=
    ae_all_iff.mpr hf
  filter_upwards [h,hx] with x h₁ h₂ h₃
  exact tendsto_nhds_unique h₁
    (tendsto_const_nhds.congr' (.of_forall fun i => (h₂ (j i) h₃).symm))

theorem boundary_convex : Convex ℝ (boundary Ω hs φ) := by
  intro u hu v hv a b _ _ h
  let T := smoothOp n p hs
  change ∀ᵐ x, x ∉ Ω → T (a • u + b • v) x = T φ x
  rw [map_add,map_smul,map_smul]
  filter_upwards [hu,hv,Lp.coeFn_add (a • T u) (b • T v),Lp.coeFn_smul a (T u),
    Lp.coeFn_smul b (T v)] with x hx hy he ha hb h₁
  rw [he,Pi.add_apply,ha,hb,Pi.smul_apply,Pi.smul_apply,
    show T u x = T φ x from hx h₁,show T v x = T φ x from hy h₁,
    ← add_smul,h,one_smul]

theorem off {u : LpR n p} (hu : u ∈ boundary Ω hs φ) :
    zeroOff Ω (smoothOp n p hs (u-φ)) := by
  rw [map_sub]
  filter_upwards [hu,Lp.coeFn_sub (smoothOp n p hs u) (smoothOp n p hs φ)] with x hx he h
  rw [he,Pi.sub_apply,hx h,sub_self]

end NonLocalLib.Application.C9.Direct
