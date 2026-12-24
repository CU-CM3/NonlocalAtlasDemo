module

public import NonLocalLib.Application.N3EnergyPhysical
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Changing representatives in the mixed weak problem

Zero extensions agree on the whole line almost everywhere
once they agree on the bar. The physical double integral
and the finite-energy condition are invariant under this
change, including for kernels of infinite total mass.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {k v V F : ℝ → ℝ} {M δ : ℝ}

theorem zero_congr (a : ∀ x ∉ L, v x = 0) (b : ∀ x ∉ L, V x = 0)
    (e : v =ᵐ[μ] V) : v =ᵐ[volume] V := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ico] at e
  filter_upwards [(ae_restrict_iff' measurableSet_Ico).mp e] with x hx
  by_cases h : x ∈ L
  · exact hx h
  rw [a x h,b x h]

theorem shift_congr (e : v =ᵐ[volume] V) (δ s : ℝ) :
    shift (body δ) v s = shift (body δ) V s := by
  apply integral_congr_ae
  have h := (measurePreserving_add_right volume s).quasiMeasurePreserving.ae e
  filter_upwards [e,h] with x hx he
  change v (x+s) = V (x+s) at he
  simp only [increment,hx,he]

theorem WeakEquation.congr (sol : WeakEquation δ k v F)
    (m : Measurable V) (out : ∀ x ∉ L, V x = 0) (e : v =ᵐ[μ] V) :
    WeakEquation δ k V F := by
  have h := zero_congr sol.zero out e
  have a : Square V := by
    refine ⟨m,sol.square.finite.congr ?_⟩
    filter_upwards [h] with x hx
    exact congrArg (fun y : ℝ => y^2) hx
  have b : FiniteEnergy (body δ) V k δ := by
    unfold FiniteEnergy
    simp_rw [← shift_congr h]
    exact sol.finite
  refine ⟨⟨⟨a,b⟩,out⟩,fun η he => ?_⟩
  rw [← sol.equation η he]
  have i := h.filter_mono (ae_mono (Measure.restrict_le_self (s := body δ)))
  apply integral_congr_ae
  filter_upwards [i] with x hx
  apply integral_congr_ae
  filter_upwards [i] with y hy
  simp only [hx,hy]

theorem bounded_version (sol : WeakEquation δ k v F) (b : ∀ᵐ x ∂μ, |v x| ≤ M)
    (hm : 0 ≤ M) :
    ∃ V, WeakEquation δ k V F ∧ v =ᵐ[μ] V ∧ ∀ x, |V x| ≤ M := by
  let V (x : ℝ) := if |v x| ≤ M then v x else 0
  have m := sol.square.measurable
  have a : Measurable V := Measurable.ite (measurableSet_le
    (show Measurable (fun x => |v x|) by fun_prop) measurable_const) m measurable_const
  have out (x : ℝ) (hx : x ∉ L) : V x = 0 := by simp [V,sol.zero x hx]
  have e : v =ᵐ[μ] V := by
    filter_upwards [b] with x hx
    simp [V,hx]
  refine ⟨V,sol.congr a out e,e,fun x => ?_⟩
  unfold V
  split
  · assumption
  simpa using hm

#print axioms WeakEquation.congr
#print axioms bounded_version

end NonLocalLib.Application.N3.Mixed
