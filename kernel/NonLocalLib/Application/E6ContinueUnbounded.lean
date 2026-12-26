module

public import NonLocalLib.Application.E6ContinueIdentify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Finite-energy restart without any moment or boundedness assumption

Clipping the state amounts to clipping the pressure between the
transformed thresholds. The pressure energy can only decrease.
Pass to the limit in the dissipation estimate by Fatou, retaining
integrability of the squared difference of the two midpoint powers.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a t s : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {f : Lp ℝ 1 μ} {P : Energy κ}

theorem cut_power (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hp : Power κ m f P)
    {u : Lp ℝ 1 μ} {n : ℕ} (hu : ∀ᵐ x ∂μ, u x = clip n (f x)) :
    ∃ Q, Power κ m u Q ∧ ‖Q‖^2 ≤ ‖P‖^2 := by
  let w := pressure m ∘ (u : X → ℝ)
  have hw : Measurable w := (pcontinuous hm).measurable.comp (Lp.stronglyMeasurable _).measurable
  have he : ∀ᵐ z ∂κ, ‖inc w z‖ ≤ ‖P z‖ := by
    filter_upwards [E6TraceGraph.pairwise hκ hu,hp.rep] with z hz he'
    have h := (pressure_strict hm).monotone
    rw [he',Real.norm_eq_abs,Real.norm_eq_abs]
    simp only [inc,w,Function.comp_apply,hz.1,hz.2,clip,h.map_min,h.map_max]
    exact (min_bound _ _ _).trans (abs_max_sub_max_le_abs _ _ _)
  have hi : MemLp (inc w) 2 κ :=
    (Lp.memLp P).of_le ((hw.comp measurable_fst).sub (hw.comp measurable_snd)).aestronglyMeasurable he
  refine ⟨hi.toLp _,⟨hw,hi.coeFn_toLp⟩,pow_le_pow_left₀ (norm_nonneg _) ?_ 2⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hi.coeFn_toLp,he] with z hz h
  rwa [hz]

theorem unbounded_cost (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (hp : Power κ m f P) {r : ℝ≥0} (hr : 0 < r) :
    ∃ G, Power κ m (T.evolve r f) G ∧ ‖G‖^2 ≤ ‖P‖^2 ∧
      Integrable (cost m (T.evolve r f) f) μ ∧
      distance μ m (T.evolve r f) f ≤ (r:ℝ)*constant m*(‖P‖^2-‖G‖^2) := by
  obtain ⟨u,hu,_,he⟩ := truncate_exact f
  choose Q hQ hb using fun n => cut_power hκ hm hp (u := (u n).val) (he n)
  let v := fun n => T.run r (u n)
  choose F hF hle hd using fun n => evolution_cost hκ hm hT (u n) (hQ n) hr
  have hk (n : ℕ) : ‖F n‖^2 ∈ Icc (0:ℝ) (‖P‖^2) := ⟨sq_nonneg _,(hle n).trans (hb n)⟩
  obtain ⟨B,hB,i,hi,hl⟩ := isCompact_Icc.tendsto_subseq (x := fun n => ‖F n‖^2) hk
  have hv : Tendsto (fun n => (v (i n)).val) atTop (𝓝 (T.evolve r f)) := by
    apply (((T.lipschitz r).continuous.tendsto _).comp (hu.comp hi.tendsto_atTop)).congr'
    exact Eventually.of_forall fun n => T.agree _ _
  obtain ⟨G,hG,hg⟩ := power_limit hκ hm hv (P := F ∘ i)
    (fun n => hF (i n)) (fun _ => le_rfl) hl
  obtain ⟨j,hj,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  let p := i ∘ j
  have hp' := hi.tendsto_atTop.comp hj.tendsto_atTop
  have hC : ∀ᵐ x ∂μ, Tendsto (fun n => cost m (v (p n)).val (u (p n)).val x)
      atTop (𝓝 (cost m (T.evolve r f) f x)) := by
    filter_upwards [hlim,ae_all_iff.mpr he] with x hx he'
    have h₀ : Tendsto (fun n => (u (p n)).val x) atTop (𝓝 (f x)) := by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_ge |f x|
      filter_upwards [hp'.eventually (eventually_ge_atTop N)] with n hn
      exact (clip_same _ (hN.trans (Nat.cast_le.mpr hn))).symm.trans (he' _).symm
    have hc := pcontinuous (midpoint_pos hm)
    exact (((hc.tendsto _).comp hx).sub ((hc.tendsto _).comp h₀)).pow _
  have hK (n : ℕ) : distance μ m (v (p n)).val (u (p n)).val ≤
      (r:ℝ)*constant m*(‖P‖^2-‖F (p n)‖^2) :=
    (hd _).trans (mul_le_mul_of_nonneg_left (sub_le_sub (hb _) le_rfl)
      (mul_nonneg r.coe_nonneg (constant_pos m).le))
  have hD : Tendsto (fun n => (r:ℝ)*constant m*(‖P‖^2-‖F (p n)‖^2))
      atTop (𝓝 ((r:ℝ)*constant m*(‖P‖^2-B))) :=
    ((hl.comp hj.tendsto_atTop).const_sub _).const_mul _
  have hM : Measurable (cost m (T.evolve r f) f) :=
    ((zed_meas hm _).sub (zed_meas hm _)).pow_const (2:ℕ)
  have h := bounded_ae (fun n => cost_int hm (v (p n)) (u (p n)))
    (fun _ _ => sq_nonneg _) hK hD hM hC
  exact ⟨G,hG,hg.trans hB.2,h.1,h.2.trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hg _)
      (mul_nonneg r.coe_nonneg (constant_pos m).le))⟩

#print axioms unbounded_cost

end NonLocalLib.Application.E6Continue
