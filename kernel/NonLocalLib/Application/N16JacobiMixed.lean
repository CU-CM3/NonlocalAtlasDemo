module

public import NonLocalLib.Application.N16JacobiRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional derivatives of angular moments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)

omit [Nontrivial E] in
section

theorem sphere_int {f : S → ℝ} (hc : Continuous f) : Integrable f σ := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem sphere_deriv {F D : ℝ → S → ℝ} (hf : ∀ z, Continuous (F z))
    (hd : Continuous (Function.uncurry D))
    (h : ∀ x w, HasDerivAt (fun y => F y w) (D x w) x) (r : ℝ) :
    HasDerivAt (fun y => ∫ w, F y w ∂σ) (∫ w, D r w ∂σ) r := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=r-1) (b:=r+1)).prod
    (isCompact_univ (X:=S))).exists_bound_of_continuousOn hd.continuousOn
  have hd' : Continuous (D r) := hd.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (Icc_mem_nhds (show r-1 < r by linarith) (show r < r+1 by linarith))
    (Eventually.of_forall fun z => (hf z).aestronglyMeasurable)
    (sphere_int (hf r)) hd'.aestronglyMeasurable
    (bound:=fun _ => C) (ae_of_all _ fun w x hx => hC (x,w) ⟨hx,mem_univ _⟩)
    (integrable_const _) (ae_of_all _ fun w x _ => h x w)).2

def mixed (k m : ℕ) (x v : E) := ∫ w : S, ⟪x,w.val⟫^k * ⟪v,w.val⟫^m ∂σ

theorem mixed_deriv (k m : ℕ) (x v : E) (r : ℝ) :
    HasDerivAt (fun t => mixed (k+1) m (x+t • v) v)
      ((k+1:ℝ)*mixed k (m+1) (x+r • v) v) r := by
  unfold mixed
  rw [← integral_const_mul]
  refine sphere_deriv (D:=fun t (w : S) =>
    (k+1:ℝ)*(⟪x+t • v,w.val⟫^k*⟪v,w.val⟫^(m+1)))
    (fun _ => by fun_prop) (by unfold Function.uncurry;fun_prop) ?_ _
  intro t w
  have h : HasDerivAt (fun a : ℝ => ⟪x+a • v,w.val⟫) ⟪v,w.val⟫ t := by
    simp only [inner_add_left,real_inner_smul_left]
    simpa using (((hasDerivAt_id' t).mul_const ⟪v,w.val⟫).const_add ⟪x,w.val⟫)
  convert (h.pow (k+1)).mul_const (⟪v,w.val⟫^m) using 1
  simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
  ring

end

end NonLocalLib.Application.N16.Jacobi
