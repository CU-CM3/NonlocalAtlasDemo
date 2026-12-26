module

public import NonLocalLib.Application.P10ContinueDominated
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of phase-dependent inputs after convolution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [MetricSpace Y] [IsTopologicalAddGroup Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ} {k : S → S → ℝ}

variable {Ω : Set X} {K : X → X → ℝ}

def avg (μ : Measure S) (ν : Measure Y) [IsProbabilityMeasure ν] :
    Lp C(Y,ℝ) p μ →L[ℝ] Lp ℝ p μ := (averageMap μ ν).applyLp

omit [AddCommGroup Y] [IsTopologicalAddGroup Y] in
theorem avg_coe (ν : Measure Y) [IsProbabilityMeasure ν] (u : Lp C(Y,ℝ) p μ) :
    ⇑(avg μ ν u) =ᵐ[μ] fun x => ∫ y, u x y ∂ν :=
  (averageMap μ ν).coe _

theorem kernel_congr {v w : S → ℝ} (h : v =ᵐ[μ] w) :
    kernel μ k v = kernel μ k w := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => congrArg (k x y * ·) hy)

theorem filtered_limit (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (hΩ : MeasurableSet Ω) (P : Cell X Y) (hK : Bound (m.restrict Ω) K C)
    [IsFiniteMeasure (m.restrict Ω)] (hp : p ≠ ∞)
    (he : ∀ n, ε n ≠ 0) (hε : Tendsto ε atTop (𝓝 0))
    (u : Lp C(Y,ℝ) p (m.restrict Ω)) :
    Tendsto (fun n => hK.op hp (reconstruct (m.restrict Ω) P (ε n) u))
      atTop (𝓝 (hK.op hp (avg (m.restrict Ω) ν u))) := by
  let A := hK.op hp
  let v := A (avg (m.restrict Ω) ν u)
  let f := fun n => A (reconstruct (m.restrict Ω) P (ε n) u)
  let D := fun x => ‖u x‖
  have hm := Lp.stronglyMeasurable u
  have hi := hK.envelope_lp hp hm.norm (Lp.memLp u).norm (fun x => norm_nonneg (u x))
  have hex (n) : ⇑(f n) =ᵐ[m.restrict Ω] fun x =>
      ∫ t in Ω, K x t * u t (P.phase (ε n) t) ∂m :=
    (hK.op_apply hp _).trans (kernel_congr (k := K)
      (reconstruct_coe (m.restrict Ω) P (ε n) u)).eventuallyEq
  have hv : ⇑v =ᵐ[m.restrict Ω] fun x =>
      ∫ t in Ω, K x t * (∫ y, u t y ∂ν) ∂m :=
    (hK.op_apply hp _).trans (kernel_congr (k := K) (avg_coe ν u)).eventuallyEq
  rw [←tendsto_sub_nhds_zero_iff]
  change Tendsto (fun n => f n - v) atTop (𝓝 0)
  apply dominated hp (hi.2.1.add (Lp.memLp v).norm)
  · intro n
    filter_upwards [Lp.coeFn_sub (f n) v,hex n,hi.1] with x hx heq hx'
    rw [hx,Pi.sub_apply,Pi.add_apply]
    apply (norm_sub_le _ _).trans
    apply add_le_add _ le_rfl
    rw [heq]
    apply (norm_integral_le_integral_norm _).trans
    have hmeas := hK.measurable.comp
      (measurable_const (a := x) |>.prodMk measurable_id)
    have hstrong := hmeas.stronglyMeasurable.mul
      (diagonal_meas hm (P.phase_cont (ε n)).stronglyMeasurable)
    have hb (y : X) : ‖K x y * u y (P.phase (ε n) y)‖ ≤ |K x y| * D y :=
      (norm_mul _ _).le.trans <| mul_le_mul_of_nonneg_left
        ((u y).norm_coe_le_norm _) (abs_nonneg _)
    exact integral_mono (hx'.mono' hstrong.aestronglyMeasurable
      (Eventually.of_forall hb)).norm hx' hb
  · filter_upwards [ae_all_iff.mpr (fun n => Lp.coeFn_sub (f n) v),
      ae_all_iff.mpr hex,hv,hi.1] with x hx heq hvx hix
    have hm' : Measurable (K x) :=
      hK.measurable.comp (measurable_const.prodMk measurable_id)
    have hs := integrate_row ν hΩ P hm' hm hix he hε
    rw [←hvx] at hs
    simpa only [hx,Pi.sub_apply,heq,hvx,sub_self] using hs.sub_const (v x)

end NonLocalLib.Application.P10.Periodic
