module

public import NonLocalLib.Application.E6Minimize
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · The graph of a trace and its jump

Work with an actual measure on pairs absolutely continuous with respect
to the product of the spatial measures. Representatives can then be
changed on a spatial null set without changing their jumps. The graph
is closed by two almost-everywhere subsequences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6TraceGraph
open MeasureTheory Filter Topology Set E1Best E6Functional E5Tests
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {κ : Measure (X × X)} {q : ℝ≥0∞}

abbrev State (μ : Measure X) (κ : Measure (X × X)) (q : ℝ≥0∞) :=
  Pair μ q (Energy κ)

def graph (μ : Measure X) (κ : Measure (X × X)) (q : ℝ≥0∞) :
    Set (State μ κ q) := {u | Lift κ u.1 u.2}

theorem pairwise (hk : κ ≪ μ.prod μ) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂κ, P z.1 ∧ P z.2 := by
  apply Filter.Eventually.filter_mono hk.ae_le
  exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

theorem reps (hk : κ ≪ μ.prod μ) {w : X → ℝ} {u : State μ κ q}
    (hw : Lift κ w u.2) (he : (u.1 : X → ℝ) =ᵐ[μ] w) : u ∈ graph μ κ q := by
  refine ⟨(Lp.stronglyMeasurable _).measurable,?_⟩
  filter_upwards [hw.rep,pairwise hk he] with z hz hx
  rw [hz,inc,inc,hx.1,hx.2]

theorem zero (hk : κ ≪ μ.prod μ) : (0 : State μ κ q) ∈ graph μ κ q := by
  apply reps hk (w := 0) _ (Lp.coeFn_zero _ _ _)
  refine ⟨measurable_zero,?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 κ] with z hz
  change (0 : Energy κ) z = inc (0 : X → ℝ) z
  rw [hz,inc,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,sub_zero]

theorem midpoint (hk : κ ≪ μ.prod μ) (u : State μ κ q) (hu : u ∈ graph μ κ q)
    (v : State μ κ q) (hv : v ∈ graph μ κ q) : mid u v ∈ graph μ κ q := by
  apply reps hk (w := fun x => (u.1 x+v.1 x)/2) _ (mid_ae u v)
  have hu' : Lift κ u.1 u.2 := hu
  have hv' : Lift κ v.1 v.2 := hv
  refine ⟨(hu'.meas.add hv'.meas).div_const _,?_⟩
  filter_upwards [Lp.coeFn_smul (1/2:ℝ) (u.2+v.2),Lp.coeFn_add u.2 v.2,
    hu'.rep,hv'.rep] with z hz hh hx hy
  change ((1/2:ℝ) • (u.2+v.2)) z = _
  rw [hz,Pi.smul_apply,smul_eq_mul,hh,Pi.add_apply,hx,hy]
  unfold inc
  ring

theorem line (hk : κ ≪ μ.prod μ) {u : State μ κ q} (hu : u ∈ graph μ κ q)
    {w : X → ℝ} {W : Energy κ} (hw : Lift κ w W) {v : Lp ℝ q μ}
    (hv : (v : X → ℝ) =ᵐ[μ] w) (t : ℝ) :
    ((u.1+t • v,u.2+t • W) : State μ κ q) ∈ graph μ κ q := by
  have hu' : Lift κ u.1 u.2 := hu
  apply reps hk (w := fun x => u.1 x+t*w x)
  · refine ⟨hu'.meas.add (measurable_const.mul hw.meas),?_⟩
    filter_upwards [Lp.coeFn_add u.2 (t • W),Lp.coeFn_smul t W,
      hu'.rep,hw.rep] with z hz hs hx hy
    rw [hz,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,hx,hy]
    unfold inc
    ring
  filter_upwards [Lp.coeFn_add u.1 (t • v),Lp.coeFn_smul t v,hv] with x hx hs he
  rw [hx,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,he]

theorem closed [Fact (1 ≤ q)] (hk : κ ≪ μ.prod μ) (g : ℕ → State μ κ q)
    (u : State μ κ q) (hg : ∀ n, g n ∈ graph μ κ q)
    (h : Tendsto g atTop (𝓝 u)) : u ∈ graph μ κ q := by
  obtain ⟨s,hs,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp h.fst_nhds).exists_seq_tendsto_ae
  obtain ⟨t,ht',h₂⟩ := (tendstoInMeasure_of_tendsto_Lp
    (h.snd_nhds.comp hs.tendsto_atTop)).exists_seq_tendsto_ae
  have h₃ : ∀ᵐ z ∂κ, ∀ n, (g n).2 z = inc (g n).1 z :=
    ae_all_iff.mpr fun n => (show Lift κ (g n).1 (g n).2 from hg n).rep
  refine ⟨(Lp.stronglyMeasurable _).measurable,?_⟩
  filter_upwards [pairwise hk h₁,h₂,h₃] with z hz ht hz'
  have hlim := (hz.1.sub hz.2).comp ht'.tendsto_atTop
  exact tendsto_nhds_unique ht
    (hlim.congr' (Eventually.of_forall fun n => (hz' (s (t n))).symm))

#print axioms closed

end NonLocalLib.Application.E6TraceGraph
