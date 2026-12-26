module

public import NonLocalLib.Application.E6EulerFull
public import NonLocalLib.Application.E6SmoothingEuler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Positive-time regularization for unbounded, signed initial data

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
Theorem 8.3 on PDF p. 27 and the estimate on pp. 24–26.
The Euler limit constructed with the fractional jump measure immediately
belongs to the bounded class. This yields a restart on each positive slab.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}

/-- Approximate in L¹ without increasing the magnitude at any retained point. -/
theorem truncate_exact (f : Lp ℝ 1 μ) :
    ∃ g : ℕ → bounded μ, Tendsto (fun n => (g n).val) atTop (𝓝 f) ∧
      (∀ n, ∀ᵐ x ∂μ, |(g n).val x| ≤ |f x|) ∧
      ∀ n, ∀ᵐ x ∂μ, (g n).val x = clip n (f x) := by
  let v := fun (n : ℕ) (x : X) => clip n (f x)
  have hf := L1.integrable_coeFn f
  have hv (n : ℕ) : Measurable (v n) := by
    have hm := (Lp.stronglyMeasurable f).measurable
    unfold v clip
    fun_prop
  have hb (n : ℕ) (x : X) : |v n x| ≤ |f x| := by
    have hz : clip n 0 = 0 := clip_same n (by simp)
    simpa only [hz,sub_zero] using clip_diff n (f x) 0
  have hi (n : ℕ) : Integrable (v n) μ := hf.abs.mono'
    (hv n).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hb n x)
  let U := fun n => (hi n).toL1 (v n)
  have he (n : ℕ) : (U n : X → ℝ) =ᵐ[μ] v n := (hi n).coeFn_toL1
  have hg (n : ℕ) : U n ∈ bounded μ := by
    apply memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable (n:ℝ)
    filter_upwards [he n] with x hx
    rw [hx,Real.norm_eq_abs,abs_le]
    exact ⟨le_min (le_max_right _ _) (neg_le_self (Nat.cast_nonneg _)),min_le_right _ _⟩
  refine ⟨fun n => ⟨U n,hg n⟩,?_,?_,he⟩
  · change Tendsto U atTop (𝓝 f)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let A := fun n x => ‖v n x - f x‖
    have ht : Tendsto (fun n => ∫ x, A n x ∂μ) atTop (𝓝 (∫ _x : X, (0:ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence _ (fun n => ((hi n).sub hf).norm.aestronglyMeasurable)
        (hf.abs.add hf.abs)
      · intro n
        exact Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Real.norm_eq_abs]
          exact (abs_sub _ _).trans (add_le_add (hb n x) le_rfl)
      exact Eventually.of_forall fun x => by
        apply tendsto_const_nhds.congr'
        obtain ⟨N,hN⟩ := exists_nat_ge |f x|
        filter_upwards [eventually_ge_atTop N] with n hn
        have hw : |f x| ≤ n := hN.trans (Nat.cast_le.mpr hn)
        change (0:ℝ) = ‖clip n (f x) - f x‖
        rw [clip_same n hw,sub_self,norm_zero]
    rw [integral_zero] at ht
    apply ht.congr'
    exact Eventually.of_forall fun n => by
      change (∫ x, A n x ∂μ) = ‖U n - f‖
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [he n,Lp.coeFn_sub (U n) f] with x hx hx'
      unfold A
      rw [hx',Pi.sub_apply,hx]
  intro n
  filter_upwards [he n] with x hx
  exact (congrArg abs hx).trans_le (hb n x)

theorem truncate (f : Lp ℝ 1 μ) :
    ∃ g : ℕ → bounded μ, Tendsto (fun n => (g n).val) atTop (𝓝 f) ∧
      ∀ n, ∀ᵐ x ∂μ, |(g n).val x| ≤ |f x| := by
  obtain ⟨g,hg,hb,_⟩ := truncate_exact f
  exact ⟨g,hg,hb⟩

open E6StepIteration E6StepRows Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {ν : Measure E} [ν.IsAddHaarMeasure] {σ c p : ℝ}
    {R : Resolver ν} {V : Flow (bounded ν)}

/-- Both data ranges in Theorem 8.3 use a finite p-moment with positive
decay exponent. Above the critical power p = 1 suffices. -/
def Admissible (ν : Measure E) (m σ : ℝ) (f : Lp ℝ 1 ν) : Prop :=
  m ≤ max ((finrank ℝ E:ℝ)-σ) 0 / (finrank ℝ E:ℝ) →
    ∃ p > (1-m)*(finrank ℝ E:ℝ)/σ, Integrable (fun x => |f x|^p) ν

omit [ν.IsAddHaarMeasure] [BorelSpace E] in
theorem choose_p (hσ : 0 < σ) (hm : 0 < m) {f : Lp ℝ 1 ν}
    (hf : Admissible ν m σ f) :
    ∃ p : ℝ, 1 ≤ p ∧ 0 < decay E m p σ ∧ Integrable (fun x => |f x|^p) ν := by
  let d := (finrank ℝ E:ℝ)
  have hd : 0 < d := by unfold d; exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  by_cases hcrit : m ≤ max (d-σ) 0 / d
  · obtain ⟨p,hp,hi⟩ := hf hcrit
    have h : m * d ≤ d-σ :=
      (le_max_iff.mp ((le_div_iff₀ hd).mp hcrit)).resolve_right (mul_pos hm hd).not_ge
    have h₀ : 1 ≤ (1-m)*d/σ := (le_div_iff₀ hσ).mpr (by linarith only [h])
    exact ⟨p,h₀.trans hp.le,E6SmoothingEuler.exponent_pos E hσ hp,hi⟩
  have h : d-σ < m*d := (le_max_left _ _).trans_lt
    ((div_lt_iff₀ hd).mp (lt_of_not_ge hcrit))
  have hp : (1-m)*d/σ < 1 := (div_lt_iff₀ hσ).mpr (by linarith only [h])
  refine ⟨1,le_rfl,E6SmoothingEuler.exponent_pos E hσ hp,?_⟩
  simpa only [rpow_one] using (L1.integrable_coeFn f).abs

theorem regularize (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hc : 0 < c)
    (hV : BoundedFlow (jumps ν σ c) m R V)
    {f : Lp ℝ 1 ν} (hp : 1 ≤ p) (hβ : 0 < decay E m p σ)
    (hf : Integrable (fun x => |f x|^p) ν)
    {s : ℝ≥0} (hs : 0 < s) :
    Cap ν (V.evolve s f) (E6StepIteration.scale ν m p σ c * (s:ℝ)^(-(decay E m p σ)⁻¹) *
      normP ν p f ^ (p * ratio E σ * (decay E m p σ)⁻¹)) := by
  obtain ⟨g,hg,hg'⟩ := truncate f
  have he : Tendsto (fun n => (V.run s (g n)).val) atTop (𝓝 (V.evolve s f)) :=
    (V.uniform hg).tendsto_at s
  apply closed he
  refine Eventually.of_forall fun n => ?_
  have h := E6StepIteration.smoothing hm hp hσ.1 hc hβ hV.equation hs (hV.limit (g n) s hs)
  have hp' := zero_lt_one.trans_le hp
  have hm' : mass ν p (g n).val ≤ mass ν p f := by
    apply integral_mono_ae (initial_finite hp (g n)) hf
    filter_upwards [hg' n] with x hx
    exact rpow_le_rpow (abs_nonneg _) hx hp'.le
  have hn : 0 ≤ mass ν p (g n).val := integral_nonneg (fun _ => by positivity)
  have hr : 0 ≤ ratio E σ := div_nonneg hσ.1.le (by positivity)
  have hh := E6StepIteration.scale_pos ν hm hc hβ
  filter_upwards [h] with x hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact rpow_le_rpow (rpow_nonneg hn _) (rpow_le_rpow hn hm' (inv_nonneg.mpr hp'.le))
    (by positivity)

theorem restart (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hc : 0 < c)
    (hV : BoundedFlow (jumps ν σ c) m R V)
    {f : Lp ℝ 1 ν} (hf : Admissible ν m σ f)
    {s : ℝ≥0} (hs : 0 < s) :
    ∃ v : bounded ν, v.val = V.evolve s f ∧
      ∀ t : ℝ≥0, (V.run t v).val = V.evolve (t+s) f := by
  obtain ⟨p,hp,hβ,hi⟩ := choose_p hσ.1 hm hf
  have h := regularize hσ hm hc hV hp hβ hi hs
  have hb : V.evolve s f ∈ bounded ν := by
    apply memLp_top_of_bound (Lp.stronglyMeasurable _).aestronglyMeasurable
      (E6StepIteration.scale ν m p σ c * (s:ℝ)^(-(decay E m p σ)⁻¹) *
        normP ν p f ^ (p * ratio E σ * (decay E m p σ)⁻¹))
    simpa only [Real.norm_eq_abs,Cap] using h
  let v : bounded ν := ⟨_,hb⟩
  refine ⟨v,rfl,fun t => ?_⟩
  rw [← V.agree,V.add]

-- claim: E6-t8-3@1
/-- Construct the mild solution from every datum in the two ranges
of Theorem 8.3. At each positive time the solution is bounded and its
entire future equals the flow for that bounded state. The derivative
and the energy identity are separate assertions. -/
theorem smoothed_flow (ν : Measure E) [ν.IsAddHaarMeasure]
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m) (hc : 0 < c) :
    ∃ R : Resolver ν, ∃ V, BoundedFlow (jumps ν σ c) m R V ∧
      ∀ f : Lp ℝ 1 ν, Admissible ν m σ f →
        Mild R f (fun t => V.evolve t f) ∧ ∀ s > (0:ℝ≥0),
        ∃ v : bounded ν, v.val = V.evolve s f ∧
          ∀ t : ℝ≥0, (V.run t v).val = V.evolve (t+s) f := by
  obtain ⟨R,V,hV⟩ := E6EulerFlow.fractional ν hσ hc hm
  exact ⟨R,V,hV,fun f hf => ⟨hV.mild hm f,fun _ hs => restart hσ hm hc hV hf hs⟩⟩

#print axioms smoothed_flow

end NonLocalLib.Application.E6Continue
