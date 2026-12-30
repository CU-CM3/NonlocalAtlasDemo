module

public import NonLocalLib.Application.F5ReductionMinimum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, diagonal selection and inheritance of singularity

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1, p. 30,
Theorem 10.3. A half-space tangent of the base lifts to one at the
original point. Minimality and this implication do not require that
the tangent cylinder itself be conical.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

open NonLocalLib.Application.F5Vertical NonLocalLib.Application.F5Marginal
open NonLocalLib.Application.F5Cylinder
local notation "Y" => Space (n+1)
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)
local notation "yv" => (volume : Measure (Space (n+1)))
local notation "port" => Measure.prod pvol (Measure.prod (volume : Measure ℝ) volume)
variable {p q : Space n × ℝ} {H : Set (Space n × ℝ)}
    {C U : Set (Space (n+1))} {w : Space (n+1)}

/-- Iterated tangents are tangents. Select a scale from the inner
sequence for each fixed outer scale, on larger and larger balls. -/
theorem diagonal (hl : Tendsto seq atTop atTop)
    (hz : localL1 (atScale E v seq) D)
    {l : ℕ → ℝ} (ht : Tendsto l atTop atTop)
    (hD : localL1 (fun j => l j • D) F) :
    ∃ q : ℕ → ℝ, Tendsto q atTop atTop ∧ localL1 (atScale E v q) F := by
  let ε := fun j : ℕ => ENNReal.ofReal ((j:ℝ)+1)⁻¹
  have hp (j : ℕ) : 0 < ε j := ENNReal.ofReal_pos.mpr (by positivity)
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hk : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa [ε] using (ENNReal.tendsto_ofReal (hk.inv_tendsto_atTop))
  have hi (j : ℕ) : ∃ k : ℕ, 1 ≤ seq k ∧ (0 < l j →
      vol (ball 0 ((j:ℝ)+1) ∩ symmDiff (l j • atScale E v seq k) (l j • D)) ≤ ε j) := by
    by_cases h : 0 < l j
    · have hv := (local_scale h hz) ((j:ℝ)+1) (by positivity)
      obtain ⟨k,hk,hv'⟩ := ((hl.eventually (eventually_ge_atTop 1)).and
        (hv.eventually (gt_mem_nhds (hp j)))).exists
      exact ⟨k,hk,fun _ => hv'.le⟩
    obtain ⟨k,hk⟩ := (hl.eventually (eventually_ge_atTop 1)).exists
    exact ⟨k,hk,fun h' => (h h').elim⟩
  choose k hk hi' using hi
  let q := fun j => l j * seq (k j)
  have ht' := ht.eventually (eventually_gt_atTop 0)
  refine ⟨q,tendsto_atTop_mono' atTop ?_ ht,?_⟩
  · filter_upwards [ht'] with j hj
    exact le_mul_of_one_le_right hj.le (hk j)
  intro R hR
  have he := hε.add (hD R hR)
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [ht',tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with j hj hJ
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (hi' j hj) le_rfl))
  intro x hx
  have h0 : atScale E v q j = l j • atScale E v seq (k j) := by
    simp only [atScale,q,mul_smul]
  have h1 := hx.2
  rw [h0,mem_symmDiff] at h1
  have h2 := hx.1
  have h3 : x ∈ ball (0:X) ((j:ℝ)+1) := ball_subset_ball (by linarith) h2
  simp only [mem_union,mem_inter_iff,mem_symmDiff]
  tauto

#print axioms diagonal

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

open NonLocalLib.Application.F5Vertical NonLocalLib.Application.F5Marginal
open NonLocalLib.Application.F5Cylinder
local notation "Y" => Space (n+1)
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)
local notation "yv" => (volume : Measure (Space (n+1)))
local notation "port" => Measure.prod pvol (Measure.prod (volume : Measure ℝ) volume)
variable {p q : Space n × ℝ} {H : Set (Space n × ℝ)}
    {C U : Set (Space (n+1))} {w : Space (n+1)}

theorem Frame.rectangular (e : Frame n) (h : e.join ⁻¹' C = column E) (r : ℝ) :
    yv (ball 0 r ∩ C) ≤ vol (ball 0 r ∩ E) * volume (ball (0:ℝ) r) := by
  have hm : MeasurePreserving e.join πx yv := e.measure
  rw [← hm.measure_preimage_emb e.join.toHomeomorph.measurableEmbedding,
    ← Measure.prod_prod,preimage_inter,h]
  apply measure_mono
  rintro z ⟨hz,hz'⟩
  have hv := mem_ball_zero_iff.mp (show e.join z ∈ ball 0 r from hz)
  have hs : ‖z.2‖ ≤ ‖e.join z‖ := by
    rw [e.length,Real.norm_eq_abs]
    exact Real.le_sqrt_of_sq_le (by rw [sq_abs];exact le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨⟨mem_ball_zero_iff.mpr ((e.fst_le z).trans_lt hv),hz'.1⟩,
    mem_ball_zero_iff.mpr (hs.trans_lt hv)⟩

theorem Frame.column_limit (e : Frame n) {Q : ℕ → Set Y}
    (h : e.join ⁻¹' C = column E) (hQ : ∀ᶠ j in atTop, e.join ⁻¹' Q j = column (A j))
    (hl : localL1 A E) : localL1 Q C := by
  intro r hr
  have hv := ENNReal.Tendsto.mul_const (b:=volume (ball (0:ℝ) r)) (hl r hr)
    (Or.inr measure_ball_lt_top.ne)
  rw [zero_mul] at hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hQ] with j hj
  apply e.rectangular (E:=symmDiff (A j) E)
  ext z
  change e.join z ∈ symmDiff (Q j) C ↔ _
  rw [mem_symmDiff]
  have hv : e.join z ∈ Q j ↔ z.1 ∈ A j := by
    change z ∈ e.join ⁻¹' Q j ↔ _
    rw [hj];simp [column]
  have hw : e.join z ∈ C ↔ z.1 ∈ E := by
    change z ∈ e.join ⁻¹' C ↔ _
    rw [h];simp [column]
  simp [hv,hw,column,mem_symmDiff]

theorem Frame.scaled_column (e : Frame n) (h : e.join ⁻¹' C = column E)
    (hr : 0 < r) : e.join ⁻¹' (r • C) = column (r • E) := by
  ext z
  rw [mem_preimage,mem_smul_set_iff_inv_smul_mem₀ hr.ne',← map_smul,← mem_preimage,h]
  simp [column,mem_smul_set_iff_inv_smul_mem₀ hr.ne']

#print axioms Frame.rectangular
#print axioms Frame.column_limit
#print axioms Frame.scaled_column

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

open NonLocalLib.Application.F5Vertical NonLocalLib.Application.F5Marginal
open NonLocalLib.Application.F5Cylinder
local notation "Y" => Space (n+1)
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)
local notation "yv" => (volume : Measure (Space (n+1)))
local notation "port" => Measure.prod pvol (Measure.prod (volume : Measure ℝ) volume)
variable {p q : Space n × ℝ} {H : Set (Space n × ℝ)}
    {C U : Set (Space (n+1))} {w : Space (n+1)}

theorem Frame.squared (e : Frame n) (x : X) (t : ℝ) :
    ‖e.join (x,t)‖^2 = ‖x‖^2+t^2 := by
  rw [e.length]
  exact Real.sq_sqrt (by positivity)

theorem Frame.normal (e : Frame n) (v : X) (x : X) (t : ℝ) :
    ⟪e.join (v,0),e.join (x,t)⟫ = ⟪v,x⟫ := by
  have h := norm_add_sq_real (e.join (v,0)) (e.join (x,t))
  rw [← map_add,Prod.mk_add_mk,zero_add,e.squared,e.squared,e.squared,norm_add_sq_real] at h
  linarith

theorem Frame.halfspace (e : Frame n) (v : X) :
    e.join ⁻¹' side (e.join (v,0)) = column (side v) := by
  ext ⟨x,t⟩
  simp [column,side,e.normal]

/-- Definition 9.5, expressed using half-space tangents through the
point of contact. The boundary condition uses the normalized phases. -/
def singular (E : Set X) (v : X) :=
  v ∈ edge E ∧ ¬ ∃ (e : X) (l : ℕ → ℝ), ‖e‖ = 1 ∧ Tendsto l atTop atTop ∧
    localL1 (atScale E v l) (side e)

theorem Frame.singular_down (e : Frame n) (hw : e.join (0,1) = w)
    (hl : AxialProfile s C w) (ht : Tendsto seq atTop atTop)
    (hc : localL1 (atScale U w seq) C) (h : singular U w) :
    singular (e.sectionAt C) 0 := by
  refine ⟨e.contact hw hl,?_⟩
  rintro ⟨v,l,hv,hL,hA⟩
  have hB : localL1 (fun j => l j • e.sectionAt C) (side v) := by
    have h0 : atScale (e.sectionAt C) 0 l = fun j => l j • e.sectionAt C := by
      funext j
      have hr : recenter 0 (e.sectionAt C) = e.sectionAt C := by ext x; simp [recenter]
      rw [atScale,hr]
    rwa [h0] at hA
  have hC : localL1 (fun j => l j • C) (side (e.join (v,0))) :=
    e.column_limit (e.halfspace v) ((hL.eventually (eventually_gt_atTop 0)).mono fun _ hj =>
      e.scaled_column (e.column_at hw hl) hj) hB
  obtain ⟨q,hq,hq'⟩ := diagonal ht hc hL hC
  apply h.2
  exact ⟨e.join (v,0),q,by rw [e.length];simp [hv],hq,hq'⟩

#print axioms Frame.squared
#print axioms Frame.normal
#print axioms Frame.halfspace
#print axioms Frame.singular_down

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

open NonLocalLib.Application.F5Vertical NonLocalLib.Application.F5Marginal
open NonLocalLib.Application.F5Cylinder
local notation "Y" => Space (n+1)
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)
local notation "yv" => (volume : Measure (Space (n+1)))
local notation "port" => Measure.prod pvol (Measure.prod (volume : Measure ℝ) volume)
variable {p q : Space n × ℝ} {H : Set (Space n × ℝ)}
    {C U : Set (Space (n+1))} {w : Space (n+1)}

theorem Frame.cone_up (e : Frame n) (h : e.join ⁻¹' C = column E)
    (he : cone E) : cone C := by
  intro r hr
  ext y
  obtain ⟨z,rfl⟩ := e.join.surjective y
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',← map_smul,← mem_preimage,← mem_preimage,h]
  have hv : r⁻¹ • z.1 ∈ E ↔ z.1 ∈ E := by
    rw [← mem_smul_set_iff_inv_smul_mem₀ hr.ne',he _ hr]
  have hi : z ∈ e.join ⁻¹' C ↔ z.1 ∈ E := by rw [h];simp [column]
  simpa [column,hv] using hi.symm

/-- The conclusion of dimension reduction before identifying the
radial homogeneity of the base. The equivalence at the end isolates
exactly the conical assertion still needed from Theorem 9.2. -/
structure ReductionAt (s : ℝ) (e : Frame n) (C : Set Y) (w : Y) (seq : ℕ → ℝ)
    (A : Set X) (U : Set Y) : Prop where
  plane : e.join (0,1) = w
  shape : e.join ⁻¹' U = column A
  limit : localL1 (atScale C w seq) U
  full : AxialProfile s U w
  region : IsOpen A
  minimal : minimizes s A
  contact : (0:X) ∈ edge A
  inherited : singular C w → singular A 0
  scale_equiv : cone A ↔ cone U

#print axioms Frame.cone_up

end NonLocalLib.Application.F5.Reduction
