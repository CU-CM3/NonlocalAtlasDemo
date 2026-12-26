module

public import NonLocalLib.Application.P10Reconstruction
public import NonLocalLib.Application.P10Rule
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P10 · Periodic averaging via shifts

The cell is a compact quotient of the ambient vector space. The proof
uses equiintegrable translates of one fixed Bochner integrable function.
No Fourier cutoff or smoothness assumption on the cell tests is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic
open MeasureTheory Filter Set Topology
open scoped ENNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] {m : Measure X} [m.IsAddHaarMeasure]
    {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [CompactSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    {ε : ℕ → ℝ}

theorem translate {V : Type*} [NormedAddCommGroup V] {f : X → V}
    (hf : Integrable f m) :
    Tendsto (fun a => ∫ x, ‖f (x+a) - f x‖ ∂m) (𝓝 0) (𝓝 0) := by
  let g : X → C(X,X) := fun a => ⟨fun x => x + a,by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : X × X => x.2 + x.1)
    fun_prop
  have hm (a) : MeasurePreserving (g a) m m := measurePreserving_add_right m a
  let u := (memLp_one_iff_integrable.mpr hf).toLp f
  have hu : ⇑u =ᵐ[m] f := MemLp.coeFn_toLp _
  let v := fun a => Lp.compMeasurePreserving (g a) (hm a) u
  have hv (a : X) : ⇑(v a) =ᵐ[m] fun x => f (x+a) :=
    (Lp.coeFn_compMeasurePreserving u (hm a)).trans ((hm a).quasiMeasurePreserving.ae hu)
  have hcont : Continuous v :=
    continuous_const.compMeasurePreservingLp hg hm (by simp)
  have h0 : v 0 = u := by
    apply Lp.ext
    exact (hv 0).trans (by simpa using hu.symm)
  have h := ((hcont.sub (continuous_const (y := u))).norm.tendsto (0:X))
  simp only [Pi.sub_apply,h0,sub_self,norm_zero] at h
  refine h.congr' (Eventually.of_forall fun a => ?_)
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (v a) u, hv a, hu] with x hx hy hz
  rw [hx,Pi.sub_apply,hy,hz]

omit [T2Space Y] [SecondCountableTopology Y] [IsTopologicalAddGroup Y] [AddCommGroup Y] [BorelSpace Y] [MeasurableSpace Y] in
theorem diagonal_meas {A : Type*} [MeasurableSpace A] {f : A → C(Y,ℝ)} {y : A → Y}
    (hf : StronglyMeasurable f) (hy : StronglyMeasurable y) :
    StronglyMeasurable (fun a => f a (y a)) :=
  continuous_eval.comp_stronglyMeasurable (hf.prodMk hy)

omit [T2Space Y] [SecondCountableTopology Y] [IsTopologicalAddGroup Y] [AddCommGroup Y] [BorelSpace Y] [MeasurableSpace Y] in
theorem integrate {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → C(Y,ℝ)} {y : A → Y}
    (hf : Integrable f μ) (hy : StronglyMeasurable y) :
    Integrable (fun a => f a (y a)) μ := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun x => (f x).norm_coe_le_norm _)
  have he := diagonal_meas hf.aestronglyMeasurable.stronglyMeasurable_mk hy
  refine he.aestronglyMeasurable.congr ?_
  filter_upwards [hf.aestronglyMeasurable.ae_eq_mk] with x hx
  exact congrArg (fun a : C(Y,ℝ) => a (y x)) hx.symm

end NonLocalLib.Application.P10.Periodic
