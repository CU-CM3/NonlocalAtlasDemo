module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import NonLocalLib.Application.H5RoundTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Transport on the graph of the infinitesimal generator

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710–1711.
DOI 10.1214/13-AOP905.
The semigroup acts on a real Banach space. The generator is the
right difference quotient at zero, with its actual domain.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {r s t u h : ℝ} {x y : B}

structure Action (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] where
  T : ℝ → B →L[ℝ] B
  unit : ∀ x, T 0 x = x
  add : ∀ {s t}, 0 ≤ s → 0 ≤ t → ∀ x, T (s+t) x = T s (T t x)
  bound : ∀ {s}, 0 ≤ s → ∀ x, ‖T s x‖ ≤ ‖x‖
  cont : ∀ x, ContinuousOn (fun s => T s x) (Ici 0)

namespace Action
variable (A : Action B) {G : B →L[ℝ] B}

def Graph (x y : B) : Prop :=
  Tendsto (fun h : ℝ => h⁻¹ • (A.T h x - x)) (𝓝[>] 0) (𝓝 y)

def Intertwines (G : B →L[ℝ] B) : Prop :=
  ∀ x y, A.Graph x y → A.Graph (G x) (G y)

theorem transport (hs : 0 ≤ s) (hxy : A.Graph x y) :
    A.Graph (A.T s x) (A.T s y) := by
  refine ((A.T s).continuous.continuousAt.tendsto.comp hxy).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 ≤ r := le_of_lt hr
  simp only [Function.comp_apply,map_smul,map_sub,← A.add hs hr',add_comm s r,A.add hr' hs]

theorem joint {ι : Type*} {l : Filter ι} {f : ι → B} {p : ι → ℝ}
    (hp : Tendsto p l (𝓝[Ici 0] s)) (hs : 0 ≤ s) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => A.T (p i) (f i)) l (𝓝 (A.T s x)) := by
  have hb : Tendsto (fun i => A.T (p i) (f i) - A.T (p i) x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hf)
    filter_upwards [hp.eventually self_mem_nhdsWithin] with i hi
    rw [← map_sub]
    exact A.bound hi _
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    hb.add ((A.cont x s hs).tendsto.comp hp)

theorem commute_domain (hG : A.Intertwines G) (ht : 0 ≤ t) (hxy : A.Graph x y) :
    G (A.T t x) = A.T t (G x) := by
  let F := fun r => A.T (t-r) (G (A.T r x))
  have hc : ContinuousOn F (Icc 0 t) := by
    intro r hr
    refine A.joint (p:=fun u => t-u) (f:=fun u => G (A.T u x)) ?_
      (sub_nonneg.mpr hr.2) ?_
    · exact tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id).continuousWithinAt.tendsto,
          Filter.Eventually.mono self_mem_nhdsWithin fun _ hu => sub_nonneg.mpr hu.2⟩
    exact G.continuous.continuousAt.tendsto.comp
      ((A.cont x).mono Icc_subset_Ici_self r hr)
  have hd : ∀ r ∈ Ico 0 t, HasDerivWithinAt F 0 (Ici r) r := by
    intro r hr
    rw [hasDerivWithinAt_iff_tendsto_slope,show Ici r \ {r} = Ioi r by ext u; simp [lt_iff_le_and_ne]]
    have htr := A.transport hr.1 hxy
    have hm := (G.continuous.continuousAt.tendsto.comp htr).sub (hG _ _ htr)
    rw [sub_self] at hm
    have hk : Tendsto (fun u : ℝ => u-r) (𝓝[>] r) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (show Tendsto id (𝓝[>] r) (𝓝 r) from tendsto_id.mono_left nhdsWithin_le_nhds).sub_const r
      · exact Filter.Eventually.mono self_mem_nhdsWithin fun _ hu => sub_pos.mpr hu
    have hp : Tendsto (fun u => t-u) (𝓝[>] r) (𝓝[Ici 0] (t-r)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.sub continuous_id).continuousWithinAt.tendsto,?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2)] with u hu
      exact sub_nonneg.mpr (le_of_lt hu)
    have hv := A.joint hp (sub_nonneg.mpr hr.2.le) (hm.comp hk)
    rw [map_zero] at hv
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr.2)]
      with u hu hu'
    have h₁ : 0 ≤ u-r := sub_nonneg.mpr (le_of_lt hu)
    have h₂ : 0 ≤ t-u := sub_nonneg.mpr (le_of_lt hu')
    simp only [Function.comp_apply,map_smul,map_sub,← smul_sub,sub_sub_sub_cancel_right,
      ← A.add h₁ hr.1,← A.add h₂ h₁,sub_add_cancel,sub_add_sub_cancel,slope_def_module,F]
  simpa only [F,sub_self,A.unit,sub_zero] using
    constant_of_has_deriv_right_zero hc hd t ⟨ht,le_rfl⟩

end Action

end NonLocalLib.Application.H5Path
