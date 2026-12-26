module

public import NonLocalLib.Application.F5StationaryLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, complementation and localization inside one phase
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem Regular.opposite (h : Regular Ω V) (b : OrthonormalBasis (Fin n) ℝ X)
    (he : MeasurableSet E) : flux b Eᶜ (-V) = flux b E V := by
  rw [flux_neg,flux,flux]
  have hh := integral_add_compl he (int_div b h.smooth h.compact)
  rw [div_zero b h.smooth h.compact] at hh
  linarith

theorem Regular.interior_flux (h : Regular Ω V) (b : OrthonormalBasis (Fin n) ℝ X)
    (hs : tsupport V ⊆ E) : flux b E V = 0 := by
  have ht : Function.support (div b V) ⊆ E := by
    intro x hx
    by_contra he
    have hh := (notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport V from
      fun h' => he (hs h'))).fderiv_eq (𝕜 := ℝ)
    exact hx (by simp [div,hh])
  rw [flux,setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    not_ne_iff.mp (fun hh => hx (ht hh)))]
  exact div_zero _ h.smooth h.compact

namespace Approx

variable (m : Approx b Ω E)

def reverse (he : MeasurableSet E) : Approx b Ω Eᶜ where
  total := m.total
  seq i := -m.seq i
  bound := m.bound.compl he
  fields i := (m.fields i).neg
  limit := m.limit.congr' (Eventually.of_forall fun i =>
    ((m.fields i).regular.opposite b he).symm)
  compare := by
    rintro F hf ⟨K,hk,hs,hh⟩ Q hq
    refine m.compare Fᶜ hf.compl ⟨K,hk,hs,fun x hx => ?_⟩ Q (hq.compl hf)
    simp [hh x hx]

theorem area_reverse (he : MeasurableSet E) (hf : WeightFn f) :
    (m.reverse he).area f = m.area f := by
  refine tendsto_nhds_unique ((m.reverse he).area_limit hf) ((m.area_limit hf).congr' ?_)
  filter_upwards with i
  change flux b E (f • m.seq i) = flux b Eᶜ (f • (-m.seq i))
  rw [smul_neg]
  exact (((m.fields i).regular.smul hf.smooth).opposite b he).symm

theorem vanishes (hf : WeightFn f) (hs : tsupport f ⊆ E) : m.area f = 0 := by
  refine tendsto_nhds_unique (m.area_limit hf) (tendsto_const_nhds.congr' ?_)
  filter_upwards with i
  exact (((m.fields i).regular.smul hf.smooth).interior_flux b
    ((tsupport_smul_subset_left f _).trans hs)).symm

#print axioms vanishes

end Approx

end NonLocalLib.Application.F5.ClassicalArea
