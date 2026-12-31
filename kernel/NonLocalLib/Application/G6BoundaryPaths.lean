module

public import NonLocalLib.Application.G6GraphDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, pairs of interior segments at a Lipschitz boundary
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {d : ℕ} {p x y h : E}

/-- Points from which the entire segment in direction h stays in D. -/
def strip (D : Set E) (h : E) := {x | ∀ t ∈ Icc (0:ℝ) 1, x + t • h ∈ D}

theorem open_strip (hd : IsOpen D) (h : E) : IsOpen (strip D h) := by
  let V := (fun p : E × ℝ => p.1 + p.2 • h) ⁻¹' D
  have ho : IsOpen V := hd.preimage (continuous_fst.add (continuous_snd.smul continuous_const))
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  have hs : {x} ×ˢ Icc (0:ℝ) 1 ⊆ V := by
    rintro ⟨y,t⟩ ⟨(rfl : y = x),ht⟩
    exact hx t ht
  obtain ⟨u,v,hu,_,hx',ht,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hs
  exact ⟨u,fun _ hy _ hz => hsub (show (_,_) ∈ u ×ˢ v from ⟨hy,ht hz⟩),hu,hx' (mem_singleton _)⟩

/-- A direction works for all base points near p. A perturbation of
length at most t is allowed at height t, including in oblique coordinates. -/
def inward (D : Set E) (w : E) (x y : E) : Prop :=
  x ∈ D → ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖v‖ ≤ t → y = x + (t • w + v) → y ∈ D

theorem graph_direction (A : Grid d ≃L[ℝ] E) (j : Fin d) {f : Grid d → ℝ}
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ w : E, ∀ z : Grid d, f (horizontal j z) < z j →
      ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖v‖ ≤ t →
      let z' := z + A.symm (t • w + v)
      f (horizontal j z') < z' j := by
  let B := ‖A.symm.toContinuousLinearMap‖
  let c := ((K:ℝ)+1)*B
  let e : Grid d := fun i => if i = j then c else 0
  refine ⟨A e,fun z hz t ht v hv => ?_⟩
  simp only [map_add,map_smul,A.symm_apply_apply]
  have hn : ‖A.symm v‖ ≤ B * t :=
    (A.symm.toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hn' : -(B*t) ≤ A.symm v j :=
    (abs_le.mp (by simpa only [← Real.norm_eq_abs] using ((norm_le_pi_norm
      (A.symm v) j).trans hn))).1
  have hh : horizontal j (z + (t • e + A.symm v)) = horizontal j (z + A.symm v) := by
    funext i
    by_cases hi : i = j <;> simp [horizontal,hi,e]
  rw [hh]
  have hb := (hf.comp (horizontal_lip j)).dist_le_mul (z + A.symm v) z
  simp only [mul_one,Function.comp_apply,Real.dist_eq,dist_self_add_left] at hb
  have hb' := (le_abs_self _).trans hb
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,show e j = c by simp [e],c]
  linarith only [hz,hb',hn',mul_le_mul_of_nonneg_left hn K.coe_nonneg]

#print axioms open_strip
#print axioms graph_direction

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {d : ℕ} {p x y h : E}

theorem local_inward (hb : graphBoundary D d) (hd : IsOpen D) (hp : p ∈ closure D) :
    ∃ w : E, ∃ r > (0:ℝ), ∀ x ∈ ball p (3*r), ∀ y ∈ ball p (3*r), inward D w x y := by
  suffices ∃ w : E, ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, inward D w x y by
    obtain ⟨w,U,hU,hw⟩ := this
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨w,r/3,by positivity,?_⟩
    rw [show 3 * (r/3) = r by ring]
    exact fun _ hx _ hy => hw _ (hs hx) _ (hs hy)
  by_cases h : p ∈ D
  · exact ⟨0,D,hd.mem_nhds h,fun _ _ _ hy _ _ _ _ _ _ => hy⟩
  have hf : p ∈ frontier D := by rw [frontier,hd.interior_eq]; exact ⟨hp,h⟩
  obtain ⟨A,j,g,W,K,hW,hg,_,hg'⟩ := hb _ hf
  obtain ⟨f,hf,he⟩ := hg.extend_real
  obtain ⟨w,hw⟩ := graph_direction A j hf
  let z := fun x => A.symm (x-p)
  have hz : Tendsto z (𝓝 p) (𝓝 0) := by
    simpa [z] using (A.symm.continuous.comp (continuous_id.sub continuous_const)).tendsto
      (f:=fun x => A.symm (id x - p)) p
  have hz' : Tendsto (horizontal j ∘ z) (𝓝 p) (𝓝 0) := by
    have ht := ((horizontal_lip j).continuous.tendsto 0).comp hz
    rwa [show horizontal j 0 = 0 by ext; simp [horizontal]] at ht
  have hn : ∀ᶠ x in 𝓝 p, x ∈ D ↔ f (horizontal j (z x)) < z x j := by
    filter_upwards [hz.eventually hg',hz'.eventually hW] with x hx hx'
    change horizontal j (z x) ∈ W at hx'
    rw [← he hx']
    rwa [show p + A (z x) = x by simp only [z,A.apply_symm_apply]; abel] at hx
  refine ⟨w,_,hn,fun x hx y hy hD t ht v hv hxy => ?_⟩
  have hy' : y ∈ D ↔ f (horizontal j (z y)) < z y j := hy
  rw [hy',show z y = z x + A.symm (t • w + v) by
    unfold z; rw [hxy,add_sub_right_comm,map_add]]
  exact hw (z x) ((show x ∈ D ↔ _ from hx).mp hD) t ht v hv

theorem two_rays {w : E} {r R : ℝ}
    (hw : ∀ x ∈ ball p (3*r), ∀ y ∈ ball p (3*r), inward D w x y)
    (hx : x ∈ ball p r) (hx' : x ∈ D) (hy : x + h ∈ D) (hr : 0 < R)
    (hm : R ≤ r) (hl : R*‖w‖ ≤ r) (hh : ‖h‖ ≤ R) :
    x ∈ strip D (R • w) ∧ x+h ∈ strip D (R • w - h) := by
  have hb := mem_ball.mp hx
  have hu : x ∈ ball p (3*r) := mem_ball.mpr (by linarith)
  have hv : x+h ∈ ball p (3*r) := by
    apply mem_ball.mpr
    have ht := dist_triangle (x+h) x p
    rw [dist_self_add_left] at ht
    linarith
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v : E) (hv' : ‖v‖ ≤ R) :
      x + t • (R • w) + v ∈ ball p (3*r) := by
    apply mem_ball.mpr
    have h1 := dist_triangle (x + t • R • w) x p
    have h2 := dist_triangle (x + t • R • w + v) (x + t • R • w) p
    rw [dist_self_add_left,norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg hr.le] at h1
    rw [dist_self_add_left] at h2
    linarith only [h1,h2,hv',hb,hl,hm,
      mul_le_of_le_one_left (mul_nonneg hr.le (norm_nonneg w)) ht.2]
  constructor
  · intro t ht
    have hu' := hs t ht 0 (by simpa using hr.le)
    rw [add_zero] at hu'
    exact hw _ hu _ hu' hx' (t*R) (mul_nonneg ht.1 hr.le) 0
      (by simpa using mul_nonneg ht.1 hr.le) (by rw [add_zero,mul_smul])
  intro t ht
  have hw' : ‖(1-t) • h‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg h) (sub_le_self 1 ht.1)).trans hh
  have hv' : x+h+t • (R • w-h) ∈ ball p (3*r) := by
    rw [show x+h+t • (R • w-h) = x + t • R • w + (1-t) • h by
      rw [smul_sub,sub_smul,one_smul]; abel]
    exact hs t ht _ hw'
  refine hw _ hv _ hv' hy (t*R) (mul_nonneg ht.1 hr.le) (-(t • h)) ?_ ?_
  · rw [norm_neg,norm_smul,Real.norm_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left hh ht.1
  · rw [mul_smul,smul_sub,sub_eq_add_neg]

#print axioms local_inward
#print axioms two_rays

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {d : ℕ} {p x y h : E}

/-- A single finite set of two-segment detours works at every sufficiently
small scale, throughout the domain. In particular D need not be convex. -/
structure Detours (D : Set E) (V : Finset E) (δ L : ℝ) : Prop where
  openSet : IsOpen D
  radius : 0 < δ
  speed : 1 ≤ L
  large : ∀ w ∈ V, ‖w‖ + 1 ≤ L
  legs : ∀ R ∈ Ioc (0:ℝ) δ, ∀ h : E, ‖h‖ ≤ R → ∀ x ∈ D, x+h ∈ D →
    ∃ w ∈ V, x ∈ strip D (R • w) ∧ x+h ∈ strip D (R • w - h)

variable [FiniteDimensional ℝ E]

theorem detours (hb : graphBoundary D d) (hd : IsOpen D)
    (hD : Bornology.IsBounded D) : ∃ V δ L, Detours D V δ L := by
  choose w r hr hw using fun p : closure D => local_inward hb hd p.property
  have cover : closure D ⊆ ⋃ p : closure D, ball p.val (r p) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨t,ht⟩ := hD.isCompact_closure.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  let V := t.image w
  have he : ∀ᶠ R : ℝ in 𝓝 0, ∀ p ∈ t, R ≤ r p ∧ R*‖w p‖ ≤ r p := by
    apply (eventually_all_finset t).mpr
    intro p _
    have h0 : Tendsto (fun R : ℝ => R*‖w p‖) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).mul_const ‖w p‖
    filter_upwards [gt_mem_nhds (hr p),h0.eventually (gt_mem_nhds (hr p))] with R h1 h2
    exact ⟨h1.le,h2.le⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨V,δ/2,(∑ w ∈ V, ‖w‖) + 1,hd,by positivity,le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ => norm_nonneg _),?_,?_⟩
  · intro v hv
    exact add_le_add_left (Finset.single_le_sum (f:=fun w => ‖w‖)
      (fun _ _ => norm_nonneg _) hv) _
  intro R hR h hh x hx hy
  obtain ⟨p,hp,hu⟩ := mem_iUnion₂.mp (ht (subset_closure hx))
  have hm : R ∈ ball (0:ℝ) δ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hR.1]
    linarith only [hR.2,hδ]
  have hq : ∀ q ∈ t, R ≤ r q ∧ R*‖w q‖ ≤ r q := hsub hm
  exact ⟨w p,Finset.mem_image_of_mem _ hp,
    two_rays (hw p) hu hx hy hR.1 (hq _ hp).1 (hq _ hp).2 hh⟩

#print axioms detours

end NonLocalLib.Application.G6.Physical
