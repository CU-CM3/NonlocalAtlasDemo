module

public import NonLocalLib.Application.F5ReductionJacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, dimension reduction at a unit boundary point

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1 (2009), p. 30,
Theorem 10.3. Start with a minimizing cone. For every sequence of
blow-ups at a unit boundary point, a subsequence converges to a
minimizing cylinder with conical base. Singularity descends to the base.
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

/-- Directional reduction for Borel representatives. The same
subsequence works for every orthogonal frame around the prescribed
axis. No comparison assumption is made at the limit. -/
theorem borel_reduction [NeZero n] (hs : 0 < s) (hs' : s < 1) (hc : MeasurableSet C)
    (hm : minimizes s C) (hh : cone C) (hw : ‖w‖ = 1) (hv : w ∈ edge C)
    (ht : Tendsto seq atTop atTop) :
    ∃ (φ : ℕ → ℕ) (U : Set Y), StrictMono φ ∧
      ∀ e : Frame n, e.join (0,1) = w → ∃ A : Set X,
        ReductionAt s e C w (seq ∘ φ) A U ∧ cone A := by
  have hp := compression_from_boundary hs hs' (recenter_meas w hc) (min_move hs hs' hc hm w)
  obtain ⟨φ,e₀,A,U,hφ,h,hA⟩ := reduction_of_comparison hs hs' hc hm hh hw hv ht hp
  have hu := h.full
  have hcone := h.scale_equiv.mp hA
  refine ⟨φ,U,hφ,?_⟩
  intro e he
  have hz := e.column_at he hu
  have hsng := e.singular_down he hu (ht.comp hφ.tendsto_atTop) h.limit
  exact ⟨e.sectionAt U,⟨he,hz,h.limit,hu,e.section_open hu.region,e.minimum he hs hs' hu,
    e.contact he hu,hsng,e.cone_up hz,e.cone_down⟩,e.cone_down hcone⟩

#print axioms borel_reduction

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

/-- Definition 2.2 on the Lebesgue completion. A competitor agrees
pointwise with the original representative outside the bounded region. -/
def minimalClass (s : ℝ) (E : Set X) : Prop :=
  ∀ B : Set X, NullMeasurableSet B vol → Bornology.IsBounded B →
    ∀ F : Set X, NullMeasurableSet F vol → (∀ x ∉ B, x ∈ F ↔ x ∈ E) →
      perimeter s B E ≤ perimeter s B F

theorem perimeter_ae (s : ℝ) (hb : ∀ᵐ x ∂vol, x ∈ B ↔ x ∈ D)
    (he : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F) : perimeter s B E = perimeter s D F := by
  apply lintegral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hb,
    Measure.quasiMeasurePreserving_snd.ae hb,Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hx hy hu hv
  simp only [pairs,indicator,mem_ofPred_eq,hx,hy,hu,hv]

theorem minimalClass.borel (h : minimalClass s E) (he : NullMeasurableSet E vol)
    (ha : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F) : minimizes s F := by
  intro B hb hd D hu hag
  let W := (D ∩ B) ∪ (E \ B)
  have hw : NullMeasurableSet W vol :=
    (hu.inter hb).nullMeasurableSet.union (he.diff hb.nullMeasurableSet)
  have hm : ∀ x ∉ B, x ∈ W ↔ x ∈ E := fun x hx => by simp [W,hx]
  have hz : ∀ᵐ x ∂vol, x ∈ W ↔ x ∈ D := by
    filter_upwards [ha] with x hx
    by_cases hy : x ∈ B
    · simp [W,hy]
    simp [W,hy,hag x hy,hx]
  have hi := h B hb.nullMeasurableSet hd W hw hm
  have h₀ : ∀ᵐ x ∂vol, x ∈ B ↔ x ∈ B := ae_of_all _ fun _ => Iff.rfl
  rwa [perimeter_ae s h₀ ha,perimeter_ae s h₀ hz] at hi

#print axioms perimeter_ae
#print axioms minimalClass.borel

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem complete_minimum (he : MeasurableSet E) (hm : minimizes s E) :
    minimalClass s E := by
  intro B hb hd F hf hag
  let D := toMeasurable vol B ∩ closure B
  have hi : MeasurableSet D := (measurableSet_toMeasurable _ _).inter
    isClosed_closure.measurableSet
  have hD : ∀ᵐ x ∂vol, x ∈ D ↔ x ∈ B := by
    filter_upwards [hb.toMeasurable_ae_eq] with x hx
    change x ∈ toMeasurable vol B ↔ x ∈ B at hx
    exact ⟨fun hu => hx.mp hu.1,fun hu => ⟨hx.mpr hu,subset_closure hu⟩⟩
  let W := (toMeasurable vol F ∩ D) ∪ (E \ D)
  have hw : MeasurableSet W := ((measurableSet_toMeasurable _ _).inter hi).union (he.diff hi)
  have h₁ : ∀ x ∉ D, x ∈ W ↔ x ∈ E := fun x hx => by simp [W,hx]
  have h₂ : ∀ᵐ x ∂vol, x ∈ W ↔ x ∈ F := by
    filter_upwards [hf.toMeasurable_ae_eq,hD] with x hx hu
    change x ∈ toMeasurable vol F ↔ x ∈ F at hx
    by_cases hy : x ∈ B
    · simp [W,hx,hu,hy]
    simp [W,hx,hu,hy,hag x hy]
  have h := hm D hi (hd.closure.subset inter_subset_right) W hw h₁
  rwa [perimeter_ae s hD (ae_of_all _ fun _ => Iff.rfl),perimeter_ae s hD h₂] at h

theorem signed_ae (ha : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F) : signed E = signed F := by
  have h₁ : phase E = phase F := by
    unfold phase
    rw [Measure.restrict_congr_set (show E =ᵐ[vol] F from ha)]
  have h₂ : phase Eᶜ = phase Fᶜ := by
    unfold phase
    rw [Measure.restrict_congr_set (show Eᶜ =ᵐ[vol] Fᶜ from ha.mono fun _ h => not_congr h)]
  ext x
  rw [signed,signed,h₁,h₂]

#print axioms complete_minimum
#print axioms signed_ae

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem cone.origin (h : cone E) (hw : ‖v‖ = 1) (hv : v ∈ edge E) : (0:X) ∈ edge E := by
  intro r hr
  have hp := half_pos hr
  have hd := on_edge hv
  have h₁ := (phase_dilate hp).mpr hd.1
  have h₂ := (phase_dilate hp).mpr hd.2
  have he : (r/2) • Eᶜ = Eᶜ := by
    ext x
    have hu : (r/2)⁻¹ • x ∈ E ↔ x ∈ E := by
      rw [← mem_smul_set_iff_inv_smul_mem₀ hp.ne',h _ hp]
    simp only [mem_smul_set_iff_inv_smul_mem₀ hp.ne',mem_compl_iff,hu]
  rw [h _ hp] at h₁
  rw [he] at h₂
  have hb : ball ((r/2) • v) (r/2) ⊆ ball (0:X) r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    have he' : dist ((r/2) • v) 0 = r/2 := by
      rw [dist_zero_right,norm_smul_of_nonneg hp.le,hw,mul_one]
    exact (dist_triangle z ((r/2) • v) 0).trans_lt (by linarith)
  exact ⟨((ball_phase.mp h₁) _ hp).trans_le (measure_mono (inter_subset_inter_right _ hb)),
    ((ball_phase.mp h₂) _ hp).trans_le (measure_mono (inter_subset_inter_right _ hb))⟩

theorem cone.open_version (h : cone E) (hv : v ∈ edge E) : cone (positivePhase (signed E)) := by
  intro r hr
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have h₁ := scale_signed hv (inv_pos.mpr hr) x
  rw [h _ (inv_pos.mpr hr)] at h₁
  change 0 < signed E (r⁻¹ • x) ↔ 0 < signed E x
  rw [h₁,mul_pos_iff_of_pos_left (inv_pos.mpr hr)]

#print axioms cone.origin
#print axioms cone.open_version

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem cannot_contact_line {C : Set (Space 1)} {w : Space 1} (h : cone C)
    (hw : ‖w‖ = 1) (hv : w ∈ edge C) : False := by
  have hw' : w 0 ≠ 0 := by
    intro he
    have h₁ : w = 0 := by
      ext i
      rw [Subsingleton.elim i 0,he]
      rfl
    simp [h₁] at hw
  have hh (x : Space 1) (hx : x ∈ ball w 1) : x ∈ C ↔ w ∈ C := by
    let c := x 0 / w 0
    have h₁ : x = c • w := by
      ext i
      rw [Subsingleton.elim i 0]
      exact (div_mul_cancel₀ _ hw').symm
    have hc : 0 < c := by
      rw [mem_ball,dist_eq_norm,h₁,show c • w - w = (c-1) • w by rw [sub_smul,one_smul],
        norm_smul,hw,mul_one,
        Real.norm_eq_abs,abs_lt] at hx
      linarith
    rw [h₁]
    simpa only [h c hc] using (smul_mem_smul_set_iff₀ hc.ne' C w)
  obtain ⟨h₁,h₂⟩ := hv 1 zero_lt_one
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero h₁.ne'
  obtain ⟨y,hy⟩ := nonempty_of_measure_ne_zero h₂.ne'
  exact hy.1 ((hh y hy.2).mpr ((hh x hx.2).mp hx.1))

#print axioms cannot_contact_line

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem open_representative [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (he : NullMeasurableSet E vol) (hm : minimalClass s E)
    (hh : cone E) (hw : ‖v‖ = 1) (hv : v ∈ edge E) :
    ∃ F : Set X, MeasurableSet F ∧ minimizes s F ∧ cone F ∧ v ∈ edge F ∧
      (∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F) := by
  let D := toMeasurable vol E
  have hD : MeasurableSet D := measurableSet_toMeasurable _ _
  have ha : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ D := he.toMeasurable_ae_eq.symm
  have hd := hm.borel he ha
  have ho : (0:X) ∈ edge D := edge_common ha ▸ hh.origin hw hv
  have hu : LocalLimit (fun _ : ℕ => signed D) (signed D) := by
    intro R _ ε hε
    exact Eventually.of_forall fun _ _ _ => by simpa using hε
  have hn := null_edge (A:=fun _ => D) hs hs' (fun _ => hD) (fun _ => hd) (fun _ => ho) hu
  have hp := phase_limit (A:=fun _ => D) (fun _ => hD) hu hn
  have hz : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ positivePhase (signed E) := by
    rw [signed_ae ha]
    filter_upwards [ha,hp] with x hx hx'
    exact hx.trans hx'.exists.choose_spec
  have hF : IsOpen (positivePhase (signed E)) := isOpen_lt continuous_const (signed_cont E)
  exact ⟨_,hF.measurableSet,hm.borel he hz,hh.open_version hv,edge_common hz ▸ hv,hz⟩

#print axioms open_representative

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

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

theorem scale_ae (ha : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F) (v : X) (hr : 0 < r) :
    r • recenter v E =ᵐ[vol] r • recenter v F := by
  have hv : ∀ᵐ x ∂vol, x ∈ recenter v E ↔ x ∈ recenter v F := by
    rw [ae_iff] at ha ⊢
    exact (measure_preimage_add vol v {x | ¬(x ∈ E ↔ x ∈ F)}).trans ha
  change ∀ᵐ x ∂vol, x ∈ r • recenter v E ↔ x ∈ r • recenter v F
  filter_upwards [(Measure.quasiMeasurePreserving_smul vol (inv_pos.mpr hr).ne').ae hv]
    with x hx
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  exact hx

theorem transfer_local (ha : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F) (ht : Tendsto seq atTop atTop)
    (hl : localL1 (atScale F v seq) D) : localL1 (atScale E v seq) D := by
  intro r hr
  apply (hl r hr).congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with j hj
  exact measure_congr (ae_eq_set_inter (ae_of_all _ fun _ => Iff.rfl)
    (ae_eq_set_symmDiff (scale_ae ha v hj).symm (ae_of_all _ fun _ => Iff.rfl)))

theorem transfer_singular (ha : ∀ᵐ x ∂vol, x ∈ E ↔ x ∈ F)
    (h : singular E v) : singular F v := by
  refine ⟨edge_common ha ▸ h.1,?_⟩
  rintro ⟨w,l,hw,hl,hc⟩
  exact h.2 ⟨w,l,hw,hl,transfer_local ha hl hc⟩

#print axioms scale_ae
#print axioms transfer_local
#print axioms transfer_singular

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

-- claim: F5-t10-3@1
/-- Caffarelli, Roquejoffre and Savin (2009), Theorem 10.3, p. 30.
For any prescribed sequence of scales at a unit boundary point of a
minimal cone, a subsequence converges locally in L¹ to a product with
a minimal cone of one lower dimension. A singular contact forces a
singular vertex in the base. The same subsequence works in every
orthogonal frame with last axis w, in particular the paper's last
coordinate direction. Both minimizations use Lebesgue measurable sets. -/
theorem theorem103 (hs : 0 < s) (hs' : s < 1)
    (hc : NullMeasurableSet C yv) (hm : minimalClass s C) (hh : cone C)
    (hw : ‖w‖ = 1) (hv : w ∈ edge C) (ht : Tendsto seq atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (seq ∘ φ) atTop atTop ∧
      (∃ e : Frame n, e.join (0,1) = w) ∧
      ∀ e : Frame n, e.join (0,1) = w → ∃ A : Set X,
        IsOpen A ∧ minimalClass s A ∧ cone A ∧ (0:X) ∈ edge A ∧
        localL1 (atScale C w (seq ∘ φ)) (e.join '' column A) ∧
        (singular C w → singular A 0) := by
  by_cases hn : n = 0
  · subst n
    exact (cannot_contact_line hh hw hv).elim
  have : NeZero n := ⟨hn⟩
  obtain ⟨G,hg,hmin,hcone,hpoint,ha⟩ := open_representative hs hs' hc hm hh hw hv
  obtain ⟨φ,U,hφ,hl⟩ := borel_reduction hs hs' hg hmin hcone hw hpoint ht
  have hd := ht.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,hd,frame_exists hw,?_⟩
  intro e he
  obtain ⟨A,h,hA⟩ := hl e he
  refine ⟨A,h.region,complete_minimum h.region.measurableSet h.minimal,hA,h.contact,?_,
    fun hu => h.inherited (transfer_singular ha hu)⟩
  rw [← h.shape,image_preimage_eq _ e.join.surjective]
  exact transfer_local ha hd h.limit

#print axioms theorem103

end NonLocalLib.Application.F5.Reduction
