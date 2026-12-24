module

public import NonLocalLib.Application.E6EulerFlow
public import NonLocalLib.Application.E6BoundedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Differentiating scalar observables of a mild solution

If a continuous observable F satisfies an implicit step identity with
a continuous right hand side H, then dF/dt = H at all positive times.
Uniform control over every intermediate mesh point is obtained from
the contraction estimate and density of the range.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerSlope
open MeasureTheory Real Filter Topology E6Mild E6EulerGrid
open E6EulerConvergence NonLocalLib.Kernel ContractiveExtension
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h ε D : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {F H : Lp ℝ 1 μ → ℝ}

def Balance (J : Resolver μ) (F H : Lp ℝ 1 μ → ℝ) : Prop :=
  ∀ h > 0, ∀ f : bounded μ, F (J h f).val - F f.val = h*H (J h f).val

theorem telescope (he : Balance J F H) (hh : 0 < h)
    (f : bounded μ) (i : ℕ)
    (hb : ∀ j : ℕ, j ≤ i → |H ((J h)^[j] f).val-D| ≤ ε) :
    |F ((J h)^[i] f).val - F f.val - i*h*D| ≤ i*h*ε := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha := ih fun j hj => hb j (Nat.le_succ_of_le hj)
    have h₁ := hb (i+1) le_rfl
    let u := (J h)^[i] f
    rw [Function.iterate_succ_apply'] at h₁ ⊢
    have h₂ : |F (J h u).val - F u.val - h*D| ≤ h*ε := by
      rw [he h hh u,← mul_sub,abs_mul,abs_of_pos hh]
      exact mul_le_mul_of_nonneg_left h₁ hh.le
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,add_mul]
    apply le_trans _ (add_le_add ha h₂)
    apply le_trans _ (abs_add_le _ _)
    exact le_of_eq (congrArg abs (by unfold u; ring))

theorem short (hT : BoundedFlow κ m J T) (hm : 0 < m) (hd : Approx J)
    (hF : Continuous F) (hH : Continuous H) (he : Balance J F H)
    (f : bounded μ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ g : bounded μ, dist g.val f.val < δ →
      ∀ t > (0:ℝ≥0), (t:ℝ) < δ →
      |F (T.run t g).val - F g.val - (t:ℝ)*H f.val| ≤ (t:ℝ)*ε := by
  obtain ⟨η,hη,h₀⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := f.val)) ε hε
  obtain ⟨r,hr,hf⟩ := hd f (η/4) (by positivity)
  let C := dist (J r f).val f.val/r
  have hC : 0 ≤ C := div_nonneg dist_nonneg hr.le
  let δ := min (η/4) (η/4/(1+C))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro g hg t ht ht'
  have h₁ : (t:ℝ)*C < η/4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) t.coe_nonneg).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < 1+C)).mp (ht'.trans_le (min_le_right _ _)))
  have hn : dist g.val f.val < η/4 := hg.trans_le (min_le_left _ _)
  have hJ := hT.equation
  have hb (n j : ℕ) (hj : j ≤ n+1) :
      |H ((J (width t n))^[j] g).val - H f.val| ≤ ε := by
    rw [← Real.dist_eq]
    apply le_of_lt
    apply h₀
    have hw := width_pos ht n
    have ha : (j:ℝ)*width t n * C < η/4 :=
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hw.le).trans_eq (exact_time _ _))
        hC).trans_lt h₁
    apply (dist_triangle _ ((J (width t n))^[j] (J r f)).val _).trans_lt
    apply (add_le_add (close hm hJ hw g (J r f) j) (dist_triangle _ (J r f).val _)).trans_lt
    have h₂ := (E6EulerComparison.along hm hJ hw hr f j).trans_lt ha
    linarith only [h₂,hf,hn,dist_triangle g.val f.val (J r f).val,dist_comm f.val (J r f).val]
  have hl := (((hF.continuousAt.tendsto.comp (hT.limit g t ht)).sub_const
    (F g.val)).sub_const ((t:ℝ)*H f.val)).abs
  apply le_of_tendsto hl
  exact Eventually.of_forall fun n => by
    have hi := telescope he (width_pos ht n) g (n+1) (hb n)
    rw [exact_time] at hi
    exact hi

theorem advance (T : Flow (bounded μ)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : bounded μ) :
    T.run (b-a).toNNReal (T.run a.toNNReal f) = T.run b.toNNReal f := by
  rw [← T.compose]
  have he : (b-a).toNNReal + a.toNNReal = b.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_add,Real.coe_toNNReal _ (sub_nonneg.mpr hab),Real.coe_toNNReal _ ha,
      Real.coe_toNNReal _ (ha.trans hab),sub_add_cancel]
  rw [he]

theorem derivative (hT : BoundedFlow κ m J T) (hm : 0 < m) (hd : Approx J)
    (hF : Continuous F) (hH : Continuous H) (he : Balance J F H)
    (f : bounded μ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => F (T.run s.toNNReal f).val) (H (T.run t.toNNReal f).val) t := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hs⟩ := short hT hm hd hF hH he (T.run t.toNNReal f) (half_pos hε)
  have hc : Continuous (fun s : ℝ => (T.run s.toNNReal f).val) :=
    (hT.time f).comp continuous_real_toNNReal
  have h₀ := Metric.tendsto_nhds.mp (hc.tendsto t) _ hδ
  have h₁ : ∀ᶠ s in 𝓝 t, 0 < s ∧ dist s t < δ ∧
      dist (T.run s.toNNReal f).val (T.run t.toNNReal f).val < δ :=
    Eventually.and (lt_mem_nhds ht) (Eventually.and (Metric.ball_mem_nhds t hδ) h₀)
  filter_upwards [self_mem_nhdsWithin,h₁.filter_mono nhdsWithin_le_nhds] with s hn ha
  have hn' : s ≠ t := hn
  simp only [slope_def_field,Real.dist_eq]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_sub' (sub_ne_zero.mpr hn'),abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn'))]
  have hh := ha.2.1
  rw [Real.dist_eq] at hh
  rcases lt_or_gt_of_ne hn' with h|h
  · rw [abs_of_neg (sub_neg.mpr h)] at hh ⊢
    have hs' := hs _ ha.2.2 (t-s).toNNReal (Real.toNNReal_pos.mpr (sub_pos.mpr h))
      (by rw [Real.coe_toNNReal _ (sub_nonneg.mpr h.le)]; linarith only [hh])
    rw [advance T ha.1.le h.le,Real.coe_toNNReal _ (sub_nonneg.mpr h.le)] at hs'
    rw [← abs_neg]
    convert hs' using 1
    · congr 1
      ring
    ring
  rw [abs_of_pos (sub_pos.mpr h)] at hh ⊢
  have hs' := hs (T.run t.toNNReal f) (by rwa [dist_self]) (s-t).toNNReal
    (Real.toNNReal_pos.mpr (sub_pos.mpr h))
    (by rwa [Real.coe_toNNReal _ (sub_nonneg.mpr h.le)])
  rw [advance T ht.le h.le,Real.coe_toNNReal _ (sub_nonneg.mpr h.le)] at hs'
  rw [mul_comm (ε/2)]
  exact hs'

#print axioms derivative

end NonLocalLib.Application.E6EulerSlope
