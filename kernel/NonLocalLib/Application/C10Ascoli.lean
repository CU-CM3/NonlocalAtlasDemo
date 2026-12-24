module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10Translation
public import NonLocalLib.Application.C10RoundTwoCompact
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Inversion NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.Increment Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Compact

variable {n : ℕ} {f : Space n → ℝ} {u : ℕ → Space n → ℝ}
  {s M R : ℝ} {A : Set (Space n)}

def approx (k : ℕ) (f : Space n → ℝ) := mean (movePoint n) (law n k) f

theorem integrableApprox (hf : Integrable f) (k : ℕ) : Integrable (approx k f) :=
  memLp_one_iff_integrable.mp (meanMemLp _ _ le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hf))

theorem weighted (k : ℕ) (f : Space n → ℝ) (x : Space n) :
    approx k f x = ∫ z, (bump n k).normed volume (x-z) * f z := by
  rw [approx,meanEq,convolution_eq_swap]
  rfl

theorem commonBound (hi : ∀ j, Integrable (u j))
    (hM : ∀ j, (∫ x, ‖u j x‖) ≤ M) (k : ℕ) :
    ∃ B L : ℝ, 0 ≤ L ∧
      (∀ j x, ‖approx k (u j) x‖ ≤ B) ∧
      (∀ j x y, dist (approx k (u j) x) (approx k (u j) y) ≤ L * dist x y) := by
  let χ := (bump n k).normed volume
  have hc : Continuous χ := (bump n k).continuous_normed
  have hs : HasCompactSupport χ := (bump n k).hasCompactSupport_normed
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs
    (show ContDiff ℝ ∞ χ from (bump n k).contDiff_normed) (by simp)
  have hg : 0 ≤ M := (integral_nonneg (fun _ => norm_nonneg _)).trans (hM 0)
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h₁ (j x) : Integrable (fun z => χ (x-z) * u j z) := by
    apply ((hi j).norm.const_mul B).mono'
      ((hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul (hi j).1)
    filter_upwards with z
    change ‖χ (x-z) * u j z‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  refine ⟨B*M,(L:ℝ)*M,by positivity,?_,?_⟩
  · intro j x
    rw [weighted]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (h₁ j x).norm ((hi j).norm.const_mul B) ?_).trans ?_
    · intro z
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hM j) hb
  · intro j x y
    rw [dist_eq_norm,weighted,weighted,← integral_sub (h₁ j x) (h₁ j y)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono ((h₁ j x).sub (h₁ j y)).norm
      ((hi j).norm.const_mul ((L:ℝ) * dist x y)) ?_).trans ?_
    · intro z
      change ‖χ (x-z) * u j z - χ (y-z) * u j z‖ ≤ _
      rw [← sub_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (by
        simpa [dist_eq_norm] using hL.norm_sub_le (x-z) (y-z)) (norm_nonneg _)
    · rw [integral_const_mul,mul_right_comm (L:ℝ) M]
      exact mul_le_mul_of_nonneg_left (hM j) (by positivity)

/-- A product of compact closures handles all smoothing scales at once. -/
theorem smoothSubsequence (hi : ∀ j, Integrable (u j))
    (hM : ∀ j, (∫ x, ‖u j x‖) ≤ M) (R : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N, ∀ i ≥ N, ∀ j ≥ N, ∀ x ∈ closedBall (0:Space n) R,
        ‖approx k (u (φ i)) x - approx k (u (φ j)) x‖ < ε := by
  let S := closedBall (0:Space n) R
  have hS : IsCompact S := isCompact_closedBall _ _
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let G := fun (j k : ℕ) => BoundedContinuousFunction.mkOfCompact
    (⟨fun x : S => approx k (u j) x,
      (smooth (hi j).locallyIntegrable k).continuous.comp continuous_subtypeVal⟩ : C(S,ℝ))
  let T := fun k => range (fun j => G j k)
  have hT (k : ℕ) : IsCompact (closure (T k)) := by
    obtain ⟨B,L,hL,hb,hd⟩ := commonBound hi hM k
    apply BoundedContinuousFunction.arzela_ascoli (closedBall (0:ℝ) B)
      (isCompact_closedBall _ _)
    · rintro w x ⟨j,rfl⟩
      exact mem_closedBall_zero_iff.mpr (hb j x)
    · intro x
      apply Metric.equicontinuousAt_iff.mpr
      intro ε hε
      refine ⟨ε/(L+1),by positivity,?_⟩
      rintro y hy ⟨w,⟨j,rfl⟩⟩
      refine (hd j x y).trans_lt ?_
      change L * dist x y < ε
      rw [dist_comm]
      nlinarith [(lt_div_iff₀ (by positivity : 0 < L+1)).mp hy,dist_nonneg (x:=y) (y:=x)]
  have hin (j) : G j ∈ {g | ∀ k, g k ∈ closure (T k)} :=
    fun k => subset_closure (mem_range_self j)
  obtain ⟨g,_,φ,hφ,ht⟩ := (isCompact_pi_infinite hT).tendsto_subseq hin
  refine ⟨φ,hφ,?_⟩
  intro k ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ((tendsto_pi_nhds.mp ht k).cauchySeq) ε hε
  refine ⟨N,?_⟩
  intro i hi' j hj' x hx
  rw [← dist_eq_norm]
  exact (BoundedContinuousFunction.dist_coe_le_dist (f:=G (φ i) k) (g:=G (φ j) k)
    (⟨x,hx⟩ : S)).trans_lt (hN i hi' j hj')

#print axioms smoothSubsequence

/-- Uniform error for the compactly supported mollifier from Section 3. -/
theorem approxError [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {D : VectorMeasure (Space n) (Space n)} (hf : Integrable f)
    (hD : Derivative.Polar s f D) (hM : D.variation.real univ ≤ M) (k : ℕ) :
    (∫ x, ‖approx k f x - f x‖) ≤ gamma n s * (radius k)^s * M := by
  have h := meanError (movePoint n) (law n k) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr hf)
  simp only [ENNReal.toReal_one,Real.rpow_one] at h
  apply h.trans
  let C := gamma n s * (radius k)^s * M
  have hc : (∫ _z, C ∂law n k) = C := by simp
  refine le_trans ?_ hc.le
  refine integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun x => norm_nonneg _)
    (integrable_const C) ?_
  filter_upwards [inRadius n k] with z hz
  have hz' : ‖-z‖ ≤ radius k := by
    rw [norm_neg]
    exact (mem_ball_zero_iff.mp hz).le
  change (∫ x, ‖f (x-z)-f x‖) ≤ _
  have he (x : Space n) : x-z=x+ -z := sub_eq_add_neg _ _
  simp only [he]
  apply (translation hs hs' hf hD (-z)).trans
  have hg := gammaPos (n:=n) hs hs'
  have hM' : 0 ≤ M := ENNReal.toReal_nonneg.trans hM
  exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hz' hs.le)
    hg.le) hM ENNReal.toReal_nonneg (by unfold radius; positivity)

theorem L1complete {μ : Measure (Space n)} (hi : ∀ j, Integrable (u j) μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∫ x, ‖u i x-u j x‖ ∂μ) < ε) :
    ∃ v : Space n → ℝ, L1On μ u v := by
  have hm (i) := memLp_one_iff_integrable.mpr (hi i)
  let w := fun i => (hm i).toLp (u i)
  have he (i) : ⇑(w i) =ᵐ[μ] u i := (hm i).coeFn_toLp
  have hD (i j : ℕ) : dist (w i) (w j) = ∫ x, ‖u i x-u j x‖ ∂μ := by
    rw [Lp.dist_def,eLpNorm_congr_ae ((he i).sub (he j)),
      eLpNorm_one_eq_lintegral_eNorm ((hi i).sub (hi j)).1]
    exact (integral_norm_eq_lintegral_eNorm ((hi i).sub (hi j)).1).symm
  have hw : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    simp only [hD]
    exact h
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hw
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fi:=atTop) w v (Lp.memLp v)).mp
    (by simpa using hv)
  refine ⟨v,ht.congr' ?_⟩
  filter_upwards with i
  exact eLpNorm_congr_ae ((he i).sub (EventuallyEq.refl _ _))

#print axioms L1complete

theorem onDisks [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {D : ℕ → VectorMeasure (Space n) (Space n)}
    (hi : ∀ j, Integrable (u j)) (hD : ∀ j, Derivative.Polar s (u j) (D j))
    (hM : ∀ j, BVnorm (u j) (D j) ≤ M) :
    diskCompact u := by
  have h₁ (j) : (∫ x, ‖u j x‖) ≤ M :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hM j)
  have h₂ (j) : (D j).variation.real univ ≤ M :=
    (le_add_of_nonneg_left (integral_nonneg fun _ => norm_nonneg _)).trans (hM j)
  intro l ρ _
  obtain ⟨φ,hφ,h⟩ := smoothSubsequence (u:=u ∘ ρ) (fun j => hi (ρ j))
    (fun j => h₁ (ρ j)) l
  let v := fun j => u (ρ (φ j))
  let A := disk n l
  have hv (j) : Integrable (v j) := hi _
  refine ⟨φ,hφ,L1complete (u:=v) (fun j => (hv j).integrableOn) ?_⟩
  intro ε hε
  have hpos : 0 < ε/4 := by positivity
  have ht : Tendsto (fun k => gamma n s * (radius k)^s * M) atTop (𝓝 0) := by
    have h₀ : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h' := ((h₀.rpow_const (Or.inr hs.le)).const_mul (gamma n s)).mul_const M
    simpa only [Real.zero_rpow hs.ne',mul_zero,zero_mul] using h'
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  let w := fun j => approx k (v j)
  have hw (j) : Integrable (w j) := integrableApprox (hv j) _
  have hp (j) : (∫ x in A, ‖w j x-v j x‖) ≤ ε/4 := by
    refine (setIntegral_le_integral ((hw j).sub (hv j)).norm
      (ae_of_all _ fun _ => norm_nonneg _)).trans ?_
    exact (approxError hs hs' (hi _) (hD _) (h₂ _) k).trans hk.le
  let δ := ε/4 / (volume.real A + 1)
  have ha : 0 ≤ volume.real A := ENNReal.toReal_nonneg
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨N,hN⟩ := h k δ hd
  refine ⟨N,?_⟩
  intro i hi' j hj'
  have hd' : (∫ x in A, ‖w i x-w j x‖) ≤ ε/4 := by
    have hf : IsFiniteMeasure (volume.restrict A) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    refine (integral_mono_ae ((hw i).sub (hw j)).norm.integrableOn
      (integrable_const (μ:=volume.restrict A) δ) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_ball)] with x hx
      exact (hN i hi' j hj' x (ball_subset_closedBall hx)).le
    · rw [setIntegral_const,smul_eq_mul]
      have he : (volume.real A + 1) * δ = ε/4 := by
        unfold δ
        field_simp
      linarith
  have htri (x) : ‖v i x - v j x‖ ≤
      ‖w i x-v i x‖ + ‖w j x-v j x‖ + ‖w i x-w j x‖ := by
    have he : v i x - v j x = (-(w i x-v i x)+(w j x-v j x))+(w i x-w j x) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    simpa only [norm_neg] using add_le_add_left
      (norm_add_le (-(w i x-v i x)) (w j x-v j x)) ‖w i x-w j x‖
  have h₃ (j) : IntegrableOn (fun x => ‖w j x-v j x‖) A := ((hw j).sub (hv j)).norm.integrableOn
  have h₄ : IntegrableOn (fun x => ‖w i x-w j x‖) A := ((hw i).sub (hw j)).norm.integrableOn
  have h₅ : IntegrableOn (fun x => ‖w i x-v i x‖ + ‖w j x-v j x‖) A := (h₃ i).add (h₃ j)
  refine (integral_mono ((hv i).sub (hv j)).norm.integrableOn
    (g:=fun x => ‖w i x-v i x‖ + ‖w j x-v j x‖ + ‖w i x-w j x‖)
    (h₅.add h₄) htri).trans_lt ?_
  rw [integral_add h₅ h₄,integral_add (h₃ i) (h₃ j)]
  linarith [hp i,hp j]

#print axioms onDisks

theorem diskTransfer {v : ℕ → Space n → ℝ} (he : ∀ i, u i =ᵐ[volume] v i)
    (h : diskCompact u) : diskCompact v := by
  intro k ρ hρ
  obtain ⟨φ,hφ,f,hf⟩ := h k ρ hρ
  refine ⟨φ,hφ,f,?_⟩
  unfold L1On at *
  apply hf.congr'
  filter_upwards with j
  exact eLpNorm_congr_ae (EventuallyEq.sub (ae_restrict_of_ae (he (ρ (φ j)))) (EventuallyEq.refl _ _))

theorem localAt {φ : ℕ → ℕ} (h : ∀ k, L1On (volume.restrict (disk n k)) (u ∘ φ) f)
    (hA : Bornology.IsBounded A) :
    L1On (volume.restrict A) (u ∘ φ) f := by
  obtain ⟨r,hr⟩ := hA.subset_ball 0
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have hsub : A ⊆ disk n k := hr.trans (ball_subset_ball hk.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h k)
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))

-- claim: C10-t3-16@1
/-- Theorem 3.16, p. 22. A uniform bound on the L¹ norm plus the
fractional variation yields a single subsequence converging on all
bounded subsets, with a globally integrable limit. No precompactness
assumption or chosen Borel representative is needed. -/
theorem compactness [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (h : ∀ j, Integrable (u j) ∧ BddAbove (tests s (u j)) ∧
      (∫ x, ‖u j x‖) + sSup (tests s (u j)) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Space n → ℝ, Integrable f ∧
      ∀ A : Set (Space n), Bornology.IsBounded A → L1On (volume.restrict A) (u ∘ φ) f := by
  have hi (j) := (h j).1
  choose D hD using fun j => (Derivative.uniqueDerivative hs hs' (hi j) (h j).2.1).exists
  have hb (j) : BVnorm (u j) (D j) ≤ M := by
    rw [BVnorm,← Derivative.globalMass (hD j)]
    exact (h j).2.2
  let g := fun j => (hi j).1.mk (u j)
  have he (j) : u j =ᵐ[volume] g j := (hi j).1.ae_eq_mk
  have hm (j) : Measurable (g j) := (hi j).1.stronglyMeasurable_mk.measurable
  have ht := diskTransfer he (onDisks hs hs' hi hD hb)
  have hc (j) : (∫⁻ x, ‖g j x‖ₑ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm ((hi j).congr (he j)),
      ← integral_congr_ae (f:=fun x => ‖u j x‖) (g:=fun x => ‖g j x‖)
        ((he j).mono fun _ hx => congrArg norm hx)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (hb j))
  obtain ⟨φ,hφ,f,hf,_,hl⟩ := localCompactness g hm ht ENNReal.ofReal_lt_top hc
  refine ⟨φ,hφ,f,hf,?_⟩
  intro A hA
  apply (show Tendsto _ atTop _ from localAt hl hA).congr'
  filter_upwards with i
  exact eLpNorm_congr_ae (EventuallyEq.sub (ae_restrict_of_ae (he (φ i)).symm) (EventuallyEq.refl _ _))

#print axioms compactness

end Compact

end NonLocalLib.Application.C10
