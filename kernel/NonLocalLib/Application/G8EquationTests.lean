module

public import NonLocalLib.Application.G8EquationExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Admissible variations supported away from the labels
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem divide_test (h : Test U ψ) (hw : ∀ x ∈ U, ContDiffAt ℝ 1 W x ∧ 0 < W x) :
    ContDiff ℝ 1 (ψ / W) ∧ tsupport (ψ / W) ⊆ U := by
  have ht : tsupport (ψ / W) ⊆ tsupport ψ := by
    simp only [div_eq_mul_inv]
    exact tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,ht.trans h.inside⟩
  by_cases hx : x ∈ U
  · exact (h.smooth.contDiffAt.of_le (by simp)).div
      (hw x hx).1 (hw x hx).2.ne'
  exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp (mt (fun e => h.inside (ht e)) hx))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem off_support (ho : IsOpen Ω) (hp : p ∈ Ω)
    (he : u =ᵐ[m] ψ) (hn : p ∉ tsupport ψ) :
    Balls.trace μ u p = 0 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp
    ((ho.eventually_mem hp).and (notMem_tsupport_iff_eventuallyEq.mp hn))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with r hr
  have hsub := (ball_subset_ball (mem_Iio.mp hr).le).trans hs
  have hj : u =ᵐ[μ.restrict (ball p r)] (fun _ => 0) := by
    filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono
      (show ball p r ⊆ Ω from fun _ hy => (hsub hy).1) le_rfl)),
      ae_restrict_mem measurableSet_ball] with y he' hy
    exact he'.trans (hsub hy).2
  rw [mean,integral_congr_ae hj]
  simp

omit [Fintype ι] in
theorem test_pair (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hc : ContinuousOn γ U)
    (hp : ∀ i, p₀ i ∈ Ω) (hn : ∀ i, p₀ i ∉ U)
    (hd : ContDiff ℝ 1 ψ) (hs : tsupport ψ ⊆ U) :
    ∃ y : 𝓥 × 𝓓, admissible μ Ω γ y ∧ (∀ i, Balls.trace μ y.1 (p₀ i) = 0) ∧
      ⇑y.2 =ᵐ[m] fderiv ℝ ψ := by
  have hv := compact_l2 (μ:=μ) ho hb hd.continuous
  have hd' := hd.continuous_fderiv one_ne_zero
  have hg := compact_l2 (μ:=μ) ho hb hd'
  refine ⟨(hv.toLp ψ,hg.toLp _),⟨subset_closure
    ⟨ψ,hd,hv.coeFn_toLp,hg.coeFn_toLp⟩,?_⟩,
    fun i => off_support ho (hp i) hv.coeFn_toLp (mt (@hs _) (hn i)),hg.coeFn_toLp⟩
  have hk : Continuous (fun x => γ x * ‖fderiv ℝ ψ x‖^2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact (hc.continuousAt (hU.mem_nhds hx)).mul ((hd'.continuousAt.norm).pow 2)
    have hz : x ∉ tsupport (fderiv ℝ ψ) :=
      fun e => hx (hs (tsupport_fderiv_subset ℝ e))
    apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp [hy]
  apply (compact_integral (μ:=μ) hb hk).congr
  filter_upwards [hg.coeFn_toLp] with y hy
  rw [hy]

end NonLocalLib.Application.G8.WeightedEq
