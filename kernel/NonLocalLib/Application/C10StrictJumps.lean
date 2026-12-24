module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10WeakGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open Derivative NonLocalLib.Kernel.LocalFatou

/-- If every point on the graph had finite jump integral, Baire would
force that integral to be bounded throughout a relative open ball. -/
theorem boundedPatch [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (h : ∀ x ∈ weakGraph s n, energy s x.1 < ⊤) (y : Bundle n) (hy : y ∈ weakGraph s n) :
    ∃ x ∈ weakGraph s n, ∃ r : ℝ, 0 < r ∧ ∃ k : ℕ,
      ∀ z ∈ weakGraph s n, dist z x < r → energy s z.1 ≤ k := by
  let _ : IsClosed (weakGraph s n) := closedGraph hs hs'
  let _ : CompleteSpace (weakGraph s n) := IsClosed.completeSpace_coe
  let _ : Nonempty (weakGraph s n) := ⟨⟨y,hy⟩⟩
  let A := fun k : ℕ => {x : weakGraph s n | energy s x.val.1 ≤ k}
  have hc (k) : IsClosed (A k) :=
    (energyClosed s k).preimage (continuous_fst.comp continuous_subtypeVal)
  have hu : ⋃ k, A k = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (h x x.property).ne
    exact mem_iUnion.mpr ⟨k,hk.le⟩
  obtain ⟨k,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact ⟨x,x.property,r,hr,k,fun z hz hd => hr' (show (⟨z,hz⟩ : weakGraph s n) ∈ ball x r
    from mem_ball.mpr hd)⟩

theorem packProjection {f : VOne n ℝ} (hs : 0 < s) (hs' : s < 1) [NeZero n]
    (he : energy s f < ⊤) : ∃ g, (f,g) ∈ weakGraph s n := by
  obtain ⟨g,hi,h⟩ := weakGradientOfJumps hs hs' (Lp.stronglyMeasurable f)
    (oneInt f) ((finiteEnergy _ _).mp he)
  exact ⟨pack g hi,graphCongr (f:=⇑f) (g:=g) ⟨hi,h⟩ (EventuallyEq.refl _ _) (packCoe hi)⟩

/-- Translate and shrink a bounded sequence into the Baire patch, then
use the closed ambient sublevel set. Only the scalar components need
to converge. Undoing the affine change uses linearity on the graph. -/
theorem projectionStable [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (h : ∀ x ∈ weakGraph s n, energy s x.1 < ⊤)
    {u : ℕ → Bundle n} (hu : ∀ i, u i ∈ weakGraph s n)
    {M : ℝ} (hM : 0 < M) (hb : ∀ᶠ i in atTop, ‖u i‖ ≤ M)
    {v : VOne n ℝ} (ht : Tendsto (fun i => (u i).1) atTop (𝓝 v)) :
    ∃ g, (v,g) ∈ weakGraph s n := by
  obtain ⟨x,hx,r,hr,k,hk⟩ := boundedPatch hs hs' h (u 0) (hu 0)
  let a := r / (2*M)
  have ha : 0 < a := by unfold a; positivity
  let w := fun i => x + a • u i
  have h₁ (i) : w i ∈ weakGraph s n := by
    simpa [w] using graphLinear hs hs' hx (hu i) 1 a
  have h₂ : ∀ᶠ i in atTop, energy s (w i).1 ≤ k := by
    filter_upwards [hb] with i hi
    apply hk _ (h₁ i)
    rw [show w i = _ from rfl,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_left hi ha.le).trans_lt (by unfold a; field_simp; linarith)
  have h₃ : Tendsto (fun i => (w i).1) atTop (𝓝 (x.1 + a • v)) :=
    tendsto_const_nhds.add (ht.const_smul a)
  have h₄ : energy s (x.1 + a • v) ≤ k := (energyClosed s k).mem_of_tendsto h₃ h₂
  obtain ⟨g,hg⟩ := packProjection hs hs' (h₄.trans_lt (by simp))
  have hl := graphLinear hs hs' hx hg (-(a⁻¹)) a⁻¹
  refine ⟨-(a⁻¹) • x.2 + a⁻¹ • g,?_⟩
  have he : -(a⁻¹) • x.1 + a⁻¹ • (x.1 + a • v) = v := by
    rw [neg_smul,smul_add,smul_smul,inv_mul_cancel₀ ha.ne',one_smul,neg_add_cancel_left]
  change (-(a⁻¹) • x.1 + a⁻¹ • (x.1 + a • v),-(a⁻¹) • x.2 + a⁻¹ • g) ∈ weakGraph s n at hl
  rwa [he] at hl

#print axioms projectionStable

theorem jumpWeak [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {f : Space n → ℝ} (hf : Integrable f) (hj : Integrable (jump s f) (pairVolume n)) :
    WeakL1 s f := by
  let v := pack f hf
  have he : ⇑v =ᵐ[volume] f := packCoe hf
  have hj' : Integrable (jump s ⇑v) (pairVolume n) := by
    have h₀ := (Measure.quasiMeasurePreserving_fst (ν:= (volume : Measure (Space n)))).ae he
    have h₁ := (measurePreserving_add_prod volume volume).quasiMeasurePreserving.ae h₀
    apply hj.congr
    filter_upwards [h₀,h₁] with p hx hy
    change v p.1 = f p.1 at hx
    change v (p.1+p.2) = f (p.1+p.2) at hy
    rw [jump,jump,hx,hy]
  obtain ⟨g,hg⟩ := packProjection hs hs' ((finiteEnergy _ _).mpr hj')
  refine ⟨hf,g,oneInt g,?_⟩
  intro φ hd hc
  rw [← hg.2 φ hd hc]
  exact integral_congr_ae (he.symm.mono fun x hx => congrArg (· * div s φ x) hx)

theorem smoothRep [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {u : Space n → ℝ} (hd : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    represents s u volume (grad s u) := by
  have h := variationOfJumps hs hs' u hd.continuous.stronglyMeasurable
    (hd.continuous.integrable_of_hasCompactSupport hc) (jumpBound hs hs' hd hc)
  refine ⟨h.1,?_⟩
  intro φ hd' hc'
  obtain ⟨L,hl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc' hd' (by simp)
  obtain ⟨M,hM⟩ := hc'.exists_bound_of_continuous hd'.continuous
  exact h.2.2.2.2 φ _ _ hl hM

theorem projectionBV [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (h : ∀ x ∈ weakGraph s n, energy s x.1 < ⊤)
    {f : Space n → ℝ} (hf : Integrable f) (hb : BddAbove (tests s f)) : WeakL1 s f := by
  obtain ⟨u,hu,h₁,D,V,_,hV,h₂⟩ := compactBV hs hs' hf hb
  have hi (i) := (hu i).2.2.1
  have hg (i) := smoothRep hs hs' (hu i).1 (hu i).2.1
  let z := fun i => (pack (u i) (hi i),pack (grad s (u i)) (hg i).1)
  have hz (i) : z i ∈ weakGraph s n := graphPack (hi i) (hg i)
  have ht : Tendsto (fun i => (z i).1) atTop (𝓝 (pack f hf)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine h₁.congr' ?_
    filter_upwards with i
    rw [distOne]
    apply integral_congr_ae
    filter_upwards [packCoe (hi i),packCoe hf] with x hx hy
    simp only [z,hx,hy]
  have h₃ : Tendsto (fun i => ‖(z i).2‖) atTop (𝓝 (D.variation.real univ)) := by
    refine h₂.congr' ?_
    filter_upwards with i
    exact ((packNorm (hg i).1).trans (massGradient hs hs' (hu i).1 (hu i).2.1 (hV i))).symm
  let M := max ‖pack f hf‖ (D.variation.real univ) + 1
  have hp : 0 < M := by unfold M; positivity
  have hm : ∀ᶠ i in atTop, ‖z i‖ ≤ M := by
    have ha := (ht.norm.max h₃).eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [ha] with i he
    rw [Prod.norm_def]
    exact le_of_lt he
  obtain ⟨g,hg'⟩ := projectionStable hs hs' h hz hp hm ht
  refine ⟨hf,g,oneInt g,?_⟩
  intro φ hd hc
  rw [← hg'.2 φ hd hc]
  exact integral_congr_ae ((packCoe hf).symm.mono fun x hx => congrArg (· * div s φ x) hx)

-- claim: C10-t3-31@1
/-- Theorem 3.31, p. 29. W^{s,1} is strictly contained in S^{s,1}.
If the weak gradient always gave finite jumps of order s, then the
Baire patch argument and compact strict approximation would place
all of BV^s in S^{s,1}, contradicting the unit ball witness above. -/
theorem strictJumps [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    {f : Space n → ℝ | Integrable f ∧ Integrable (jump s f) (pairVolume n)} ⊂
      {f | WeakL1 s f} := by
  refine ⟨fun f h => jumpWeak hs hs' h.1 h.2,?_⟩
  intro h
  obtain ⟨hi,hb⟩ := witnessBV (n:=n) hs hs'
  apply witnessSingular hs hs' (projectionBV hs hs' _ hi hb)
  intro x hx
  exact (finiteEnergy _ _).mpr (h (show WeakL1 s (⇑x.1) from ⟨oneInt _,x.2,hx⟩)).2

#print axioms strictJumps

end Inversion

end NonLocalLib.Application.C10
