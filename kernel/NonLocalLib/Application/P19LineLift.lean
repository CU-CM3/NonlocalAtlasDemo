module
public import NonLocalLib.Application.P19SectionBorel
public import NonLocalLib.Kernel.TransverseMean
public import NonLocalLib.Kernel.LocalTraces
public import NonLocalLib.Kernel.TraceSpanning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Recovering the scalar projections transverse to a differentiable patch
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

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}

variable {v : Body d → Body d}

theorem value_lift (ho : IsOpen U) (he : ‖e‖ = 1) (F : SectionsFor U w e)
    (hv : w =ᵐ[volume.restrict U] v) :
    ∀ᵐ z ∂volume, lineValues U (fun x => ⟪v x,e⟫) e z := by
  have h : (fun x => ⟪w x,e⟫) =ᵐ[volume.restrict U] (fun x => ⟪v x,e⟫) :=
    hv.mono fun _ he => congrArg (fun q => ⟪q,e⟫) he
  apply line_congr he ho h
  filter_upwards [F.law] with z hz t ht
  obtain ⟨l,hl,hr⟩ := hz.1.traces ht
  exact ⟨l,_,hl,hr⟩

theorem recover_covector (J : Set (Body d)) (hd : d = k+1) (ho : IsOpen U)
    (he : ‖e‖ = 1) (F : SectionsFor U w e)
    (hm : Measurable v) (hi : Integrable v volume) (hv : w =ᵐ[volume.restrict U] v) :
    ∀ᵐ x ∂surface k (Body d), x ∈ J → x ∈ U → ∀ n, ‖n‖ = 1 → flatAt J x n →
      ⟪n,e⟫ ≠ 0 → projectable v x n e := by
  have hg : Measurable fun x => ⟪v x,e⟫ :=
    (show Continuous fun y : Body d => ⟪y,e⟫ by fun_prop).measurable.comp hm
  have heq : (fun x => ⟪w x,e⟫) =ᵐ[volume.restrict U] (fun x => ⟪v x,e⟫) :=
    hv.mono fun _ h => congrArg (fun a => ⟪a,e⟫) h
  exact recover_weak_trace J (by simpa [Body] using hd) he ho F hg (Integrable.inner_const hi e) heq
    (value_lift ho he F hv)

#print axioms value_lift
#print axioms recover_covector

end NonLocalLib.Application.P19.BoundedDeformation
