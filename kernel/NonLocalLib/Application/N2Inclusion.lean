module

public import NonLocalLib.Application.N2Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

open BondGraph
variable {U V : Jet E} {μ : volume Ω ≠ ⊤}

local notation "G" => space univ Ω False μ k δ

omit [Nontrivial E] in
theorem observe_injective : Function.Injective (observe G) := by
  intro x y h
  have eq : field _ x = field _ y := Lp.ext
    ((field_eq x (show ⇑(observe _ x) =ᵐ[volume] ⇑(observe _ y) by rw [h])).trans
      (field_eq y EventuallyEq.rfl).symm)
  have z := graph_norm _ (x-y)
  rw [operator_apply, map_sub, map_sub, h, eq, sub_self, sub_self, norm_zero, inner_zero_right] at z
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using z)))

omit [Nontrivial E] in
theorem smooth_lift (μ : volume Ω ≠ ⊤) (s : MeasurableSet Ω)
    (p : Profile E k) (h : 0 < δ) (hu : Interior Ω u) :
    ∃ x : space univ Ω False μ k δ, observe _ x = (jet hu).1 := by
  obtain ⟨R, b⟩ := Horizon.bounds hu.smooth hu.compact
  have t := smooth_trial s p b h hu.compact hu.inside
  obtain ⟨x, e⟩ := of_admissible MeasurableSet.univ p h μ
    (show Admissible univ Ω False k δ u from
      ⟨hu.square,t.outside,False.elim,smooth_finite p b h hu.compact⟩)
  exact ⟨x, lp_eq hu.square e⟩

theorem smooth_control (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : 0 < δ)
    (x : G) (hu : Interior Ω u) (e : observe _ x = (jet hu).1) :
    operator _ x x ≤ localEnergy (jet hu) (jet hu) := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨R, b⟩ := Horizon.bounds hu.smooth hu.compact
  have t := (trial_iff core o.measurableSet p h).mp
    (smooth_trial o.measurableSet p b h hu.compact hu.inside)
  have eq : ⇑(observe _ x) =ᵐ[volume] u := by rw [e]; exact hu.square.coe_asLp
  rw [form_apply MeasurableSet.univ p h t t eq eq, BondScale.diagonal,
    ← energy_eq_form MeasurableSet.univ hu.square core p.measurable h t.finite]
  exact smooth_full_bound o bounded p mono h hu

omit [Nontrivial E] in
theorem jet_small (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ U : Jet E, ‖U‖ < η →
      ‖U.1‖ ^ 2 + localEnergy U U < ε ^ 2 := by
  have near : Tendsto (fun U : Jet E => ‖U.1‖ ^ 2 + localEnergy U U) (𝓝 0) (𝓝 0) := by
    have t : Tendsto (fun U : Jet E => U) (𝓝 0) (𝓝 0) := tendsto_id
    simpa [localEnergy] using (t.fst_nhds.norm.pow 2).add (energy_cont t t)
  obtain ⟨η, hη, b⟩ := Metric.mem_nhds_iff.mp (near.eventually (gt_mem_nhds (sq_pos_of_pos hε)))
  exact ⟨η, hη, fun U hu => b (by simpa [Metric.mem_ball] using hu)⟩

/-- Uniform, norm-one comparison on the whole of H¹₀. The proof obtains
the graph element by completeness, using the bound on smooth differences. -/
theorem lift_dirichlet (μ : volume Ω ≠ ⊤) (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : 0 < δ)
    (hU : U ∈ dirichlet Ω) :
    ∃ x : space univ Ω False μ k δ, observe _ x = U.1 ∧
      operator _ x x ≤ localEnergy U U := by
  obtain ⟨v, hv, lv⟩ := smooth_density hU
  choose y ey using fun n => smooth_lift μ o.measurableSet p h (hv n)
  have c : CauchySeq y := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨η, hη, small⟩ := jet_small (E := E) ε hε
    obtain ⟨N, close⟩ := Metric.cauchySeq_iff.mp lv.cauchySeq η hη
    refine ⟨N, fun m hm n hn => ?_⟩
    have diff : observe _ (y m - y n) = (jet ((hv m).sub (hv n))).1 := by
      rw [map_sub, ey, ey, jet_sub]
      rfl
    have a := smooth_control o bounded p mono h _ _ diff
    have b := small (jet ((hv m).sub (hv n))) (by
      rw [jet_sub, ← dist_eq_norm]; exact close m hm n hn)
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [graph_norm, diff]
    exact (add_le_add_right a _).trans_lt b
  let : CompleteSpace (space univ Ω False μ k δ) :=
    (space_closed univ o.measurableSet False μ k δ).completeSpace_coe
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨x, tendsto_nhds_unique ((observe _).continuous.continuousAt.tendsto.comp hx)
    (lv.fst_nhds.congr fun n => (ey n).symm), ?_⟩
  have tx := (field _).continuous.continuousAt.tendsto.comp hx
  exact le_of_tendsto_of_tendsto (tx.inner (𝕜 := ℝ) tx) (energy_cont lv lv)
    (Eventually.of_forall fun n => smooth_control o bounded p mono h _ _ (ey n))

theorem source_control (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : 0 < δ)
    (hU : U ∈ dirichlet Ω) {x : G} (e : observe _ x = U.1) :
    ‖sourceField o.measurableSet μ k δ x‖ ^ 2 ≤ localEnergy U U := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨y, ey, b⟩ := lift_dirichlet μ o bounded p mono h hU
  rw [observe_injective (e.trans ey.symm), field_squared]
  exact (source_equivalence core o.measurableSet p h y).1.trans b

#print axioms lift_dirichlet

end NonLocalLib.Application.N2
