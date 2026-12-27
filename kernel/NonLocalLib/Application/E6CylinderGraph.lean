module

public import NonLocalLib.Application.E6TraceVariation
public import NonLocalLib.Application.E6Minimize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mixed trace domain for the cylinder functional
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff

open E1Best E6Functional E6TraceVariation NonLocalLib.Kernel.ImplicitFlow

variable {X H : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {p h : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {T : H →L[ℝ] Lp ℝ 2 ν}

/-- The same trace represents an element of L² and an element of Lᵖ.
In particular, p > 2 does not require an extra Sobolev embedding. -/
def graph (T : H →L[ℝ] Lp ℝ 2 ν) (q : ℝ≥0∞) : Submodule ℝ (Pair ν q H) where
  carrier := {a | ⇑a.1 =ᵐ[ν] ⇑(T a.2)}
  zero_mem' := by
    change ⇑(0 : Lp ℝ q ν) =ᵐ[ν] ⇑(T 0)
    rw [map_zero]
    exact (Lp.coeFn_zero _ _ _).trans (Lp.coeFn_zero _ _ _).symm
  add_mem' := by
    intro a b ha hb
    change ⇑a.1 =ᵐ[ν] ⇑(T a.2) at ha
    change ⇑b.1 =ᵐ[ν] ⇑(T b.2) at hb
    change ⇑(a.1+b.1) =ᵐ[ν] ⇑(T (a.2+b.2))
    rw [map_add]
    filter_upwards [Lp.coeFn_add a.1 b.1,Lp.coeFn_add (T a.2) (T b.2),ha,hb] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.add_apply,Pi.add_apply,h₃,h₄]
  smul_mem' t a ha := by
    change ⇑a.1 =ᵐ[ν] ⇑(T a.2) at ha
    change ⇑(t • a.1) =ᵐ[ν] ⇑(T (t • a.2))
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul t a.1,Lp.coeFn_smul t (T a.2),ha] with x h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,Pi.smul_apply,h₃]

theorem graph_closed (g : ℕ → Pair ν q H) (u : Pair ν q H)
    (hg : ∀ n, g n ∈ graph T q) (h : Tendsto g atTop (𝓝 u)) :
    u ∈ graph T q := by
  obtain ⟨s,hs,h₁⟩ := (tendstoInMeasure_of_tendsto_Lp h.fst_nhds).exists_seq_tendsto_ae
  have hT := ((T.continuous.tendsto _).comp h.snd_nhds).comp hs.tendsto_atTop
  obtain ⟨t,ht,h₂⟩ := (tendstoInMeasure_of_tendsto_Lp hT).exists_seq_tendsto_ae
  have h₃ : ∀ᵐ x ∂ν, ∀ n, (g n).1 x = T (g n).2 x := ae_all_iff.mpr hg
  change ⇑u.1 =ᵐ[ν] ⇑(T u.2)
  filter_upwards [h₁,h₂,h₃] with x hx hy hz
  exact tendsto_nhds_unique (hx.comp ht.tendsto_atTop)
    (hy.congr' (Eventually.of_forall fun n => (hz (s (t n))).symm))

theorem stationary (hp : Power p q) {L : Lp ℝ q ν →L[ℝ] ℝ} {A : Pair ν q H}
    (hA : A ∈ graph T q)
    (hmin : ∀ Z ∈ graph T q, cost p h L A ≤ cost p h L Z)
    {W : H} {v : Lp ℝ q ν} (he : ⇑v =ᵐ[ν] ⇑(T W)) :
    (∫ x, pressure (p-1) (A.1 x) * T W x ∂ν) - L v = -⟪h • A.2,W⟫ := by
  let F := fun t : ℝ => variation ν p A.1 (T W) t - L v + h*⟪A.2,W⟫ + t*(h/2*‖W‖^2)
  have hj : Integrable (fun x => |T W x|^p) ν :=
    (hp.int v).congr (he.fun_comp (fun z => |z|^p))
  have hw := (Lp.stronglyMeasurable (T W)).measurable
  have hc : ContinuousAt F 0 :=
    (((moving hp.strict (Lp.stronglyMeasurable _).measurable hw
      (hp.int A.1) hj).sub continuousAt_const).add continuousAt_const).add
        (continuousAt_id.mul continuousAt_const)
  have hz : F 0 = 0 := by
    apply signs hc
    intro t ht
    have h₁ := hmin _ ((graph T q).add_mem hA ((graph T q).smul_mem t
      (show (v,W) ∈ graph T q from he)))
    have h₂ := power_secant hp A.1 v hw he ht
    simp only [cost,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,
      map_smul,smul_eq_mul,norm_add_sq_real,real_inner_smul_right] at h₁
    have ht' : ‖t • W‖^2 = t^2 * ‖W‖^2 := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [ht'] at h₁
    unfold F
    linarith only [h₁,h₂]
  simp only [F,variation,zero_mul,add_zero] at hz
  rw [real_inner_smul_left]
  exact eq_neg_of_add_eq_zero_left hz

end NonLocalLib.Application.E6Cylinder
