module

public import NonLocalLib.Application.F5Cylinder
public import NonLocalLib.Application.F5ReductionLines
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, a preserving coordinate frame and the minimal base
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

/-- A Euclidean orthogonal splitting into the chosen axis and its
orthogonal complement. The coordinates carry the product measure. -/
structure Frame (n : ℕ) where
  join : (Space n × ℝ) ≃L[ℝ] Space (n+1)
  measure : MeasurePreserving join volume volume
  length : ∀ z, ‖join z‖ = Real.sqrt (‖z.1‖^2 + z.2^2)

theorem frame_exists (hw : ‖w‖ = 1) :
    ∃ e : Frame n, e.join (0,1) = w := by
  let W := WithLp 2 (X × ℝ)
  let A := WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ
  have hr : Module.finrank ℝ W = Module.finrank ℝ Y := by
    rw [A.toLinearEquiv.finrank_eq,Module.finrank_prod]
    simp [Space]
  let B : W ≃ₗᵢ[ℝ] Y := (stdOrthonormalBasis ℝ W).equiv
    (stdOrthonormalBasis ℝ Y) (finCongr hr)
  let u := B (A.symm (0,1))
  have hu : ‖u‖ = ‖w‖ := by
    rw [hw,show u = _ from rfl,B.norm_map,WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(0:X)‖^2 + ‖(1:ℝ)‖^2) = _
    simp
  let G := B.trans (Submodule.reflection (Submodule.span ℝ {u-w})ᗮ)
  let T := A.symm.trans G.toContinuousLinearEquiv
  have hm : MeasurePreserving T volume volume :=
    G.measurePreserving.comp (WithLp.volume_preserving_toLp X ℝ)
  have hT (z : X × ℝ) : ‖T z‖ = Real.sqrt (‖z.1‖^2 + z.2^2) := by
    change ‖G (A.symm z)‖ = _
    rw [G.norm_map,WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖z.1‖^2+‖z.2‖^2) = _
    rw [Real.norm_eq_abs,sq_abs]
  exact ⟨⟨T,hm,hT⟩,Submodule.reflection_sub hu⟩

#print axioms frame_exists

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

theorem swap_inner {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (a : Measure A) (b : Measure B)
    (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : (A × B) × C × D => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (measurePreserving_prodAssoc b c d).symm
  have h₃ := (Measure.measurePreserving_swap (μ:=b) (ν:=c)).prod (MeasurePreserving.id d)
  have h₄ := measurePreserving_prodAssoc c b d
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm
  exact h₅.comp (((MeasurePreserving.id a).prod (h₄.comp (h₃.comp h₂))).comp h₁)

theorem preserved_ends : MeasurePreserving (endsAt (n:=n)) port ((πx).prod πx) := by
  let a := (volume : Measure ℝ)
  have hz : MeasurePreserving (fun z : ℝ × ℝ => (z.2,z.2+z.1)) (a.prod a) (a.prod a) :=
    measurePreserving_prod_add_swap a a
  exact (swap_inner vol vol a a).comp ((MeasurePreserving.id pvol).prod hz)

def Frame.endpoints (e : Frame n) (z : (X × X) × ℝ × ℝ) :=
  Prod.map e.join e.join (endsAt z)

theorem Frame.preserved (e : Frame n) :
    MeasurePreserving e.endpoints port ((yv).prod yv) := by
  have h : MeasurePreserving e.join πx yv := e.measure
  exact (h.prod h).comp (preserved_ends (n:=n))

theorem Frame.difference (e : Frame n) (z : (X × X) × ℝ × ℝ) :
    ‖(e.endpoints z).1 - (e.endpoints z).2‖ =
    Real.sqrt (‖z.1.1-z.1.2‖^2 + z.2.1^2) := by
  change ‖e.join (z.1.1,z.2.2) - e.join (z.1.2,z.2.2+z.2.1)‖ = _
  rw [← map_sub,e.length]
  simp

#print axioms swap_inner
#print axioms preserved_ends
#print axioms Frame.preserved
#print axioms Frame.difference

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

theorem Frame.kernel (e : Frame n) (s : ℝ) (z : (X × X) × ℝ × ℝ) :
    ENNReal.ofReal (‖(e.endpoints z).1-(e.endpoints z).2‖ ^ (-((n+1:ℕ):ℝ)-s)) =
      vert n s ‖z.1.1-z.1.2‖ z.2.1 := by
  rw [e.difference,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),vert]
  push_cast
  ring_nf

theorem mapped_jump (e : Frame n) (U C : Set Y) (p q : X × ℝ) :
    jump (e.join ⁻¹' U) (e.join ⁻¹' C) (p,q) =
      if e.join p ∈ C ∧ e.join q ∉ C ∧ (e.join p ∈ U ∨ e.join q ∈ U)
      then 1 else 0 := by
  by_cases h₁ : e.join p ∈ C <;> by_cases h₂ : e.join q ∈ C <;>
    simp [jump,bit,touches,h₁,h₂,indicator]

theorem Frame.pair (e : Frame n) (s : ℝ) (U C : Set Y) (z : (X × X) × ℝ × ℝ) :
    pairs s U C (e.endpoints z) =
      NonLocalLib.Application.F5Cylinder.directed s (e.join ⁻¹' U) (e.join ⁻¹' C) z := by
  unfold pairs NonLocalLib.Application.F5Cylinder.directed
  rw [show endsAt z = ((endsAt z).1,(endsAt z).2) from rfl,mapped_jump]
  rw [indicator,← e.kernel]
  simp only [mem_ofPred_eq,Frame.endpoints,Prod.map_fst,Prod.map_snd]
  split <;> rename_i h <;> simp_all

theorem Frame.exact_perimeter (e : Frame n) (s : ℝ)
    (hu : MeasurableSet U) (hc : MeasurableSet C) :
    perimeter s U C =
      productPerimeter s (e.join ⁻¹' U) (e.join ⁻¹' C) := by
  rw [perimeter,← e.preserved.lintegral_comp (pairMeasurable s hu hc)]
  exact lintegral_congr (e.pair s U C)

#print axioms Frame.kernel
#print axioms mapped_jump
#print axioms Frame.pair
#print axioms Frame.exact_perimeter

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

theorem Frame.min_product (e : Frame n) (hc : MeasurableSet C) (hm : minimizes s C) :
    productMinimum s (e.join ⁻¹' C) := by
  intro A ha hb D hd hd'
  let U := e.join.symm ⁻¹' A
  let V := e.join.symm ⁻¹' D
  have hu : MeasurableSet U := ha.preimage e.join.symm.continuous.measurable
  have hv : MeasurableSet V := hd.preimage e.join.symm.continuous.measurable
  have hb' : Bornology.IsBounded U := by
    apply (e.join.toContinuousLinearMap.lipschitzWith.isBounded_image hb).subset
    intro x hx
    exact ⟨e.join.symm x,hx,e.join.apply_symm_apply x⟩
  have he : ∀ x ∉ U, x ∈ V ↔ x ∈ C := by
    intro x hx
    simpa [V] using hd' (e.join.symm x) hx
  have h := hm U hu hb' V hv he
  rw [e.exact_perimeter s hu hc,e.exact_perimeter s hu hv] at h
  have hi (S : Set (X × ℝ)) : e.join ⁻¹' (e.join.symm ⁻¹' S) = S := by ext z;simp
  unfold U V at h
  rwa [hi,hi] at h

def Frame.sectionAt (e : Frame n) (C : Set Y) := {x : X | e.join (x,0) ∈ C}

theorem Frame.section_open (e : Frame n) (ho : IsOpen C) : IsOpen (e.sectionAt C) :=
  ho.preimage (e.join.continuous.comp (continuous_id.prodMk continuous_const))

theorem Frame.axis_add (e : Frame n) (x : X) (t : ℝ) :
    e.join (x,t) = e.join (x,0) + t • e.join (0,1) := by
  rw [← map_smul,← map_add]
  congr 1
  ext <;> simp

theorem Frame.column_at (e : Frame n) (hw : e.join (0,1) = w)
    (hl : AxialProfile s C w) : e.join ⁻¹' C = column (e.sectionAt C) := by
  ext p
  obtain ⟨x,t⟩ := p
  change e.join (x,t) ∈ C ↔ e.join (x,0) ∈ C ∧ t ∈ (univ : Set ℝ)
  rw [e.axis_add,hw,hl.lines]
  simp

theorem Frame.minimum [NeZero n] (e : Frame n) (hw : e.join (0,1) = w)
    (hs : 0 < s) (hs' : s < 1) (hl : AxialProfile s C w) :
    minimizes s (e.sectionAt C) := by
  have hm := e.min_product hl.region.measurableSet hl.minimal
  rw [e.column_at hw hl] at hm
  exact (cylinder hs hs' (e.section_open hl.region).measurableSet).mpr hm

#print axioms Frame.min_product
#print axioms Frame.section_open
#print axioms Frame.axis_add
#print axioms Frame.column_at
#print axioms Frame.minimum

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

theorem Frame.fst_le (e : Frame n) (z : X × ℝ) : ‖z.1‖ ≤ ‖e.join z‖ := by
  rw [e.length]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem Frame.phase_down (e : Frame n) (hc : MeasurableSet C)
    (h : e.join ⁻¹' C = column E) (hx : (0:Y) ∈ phase C) :
    (0:X) ∈ phase E := by
  rw [ball_phase] at hx ⊢
  intro r hr
  have hm : MeasurePreserving e.join πx yv := e.measure
  have hp := hx r hr
  rw [← hm.measure_preimage (hc.inter measurableSet_ball).nullMeasurableSet] at hp
  have hi : e.join ⁻¹' (C ∩ ball 0 r) ⊆ (E ∩ ball 0 r) ×ˢ (univ : Set ℝ) := by
    rintro z ⟨hz,hz'⟩
    have hz₀ : z ∈ e.join ⁻¹' C := hz
    rw [h] at hz₀
    exact ⟨⟨hz₀.1,mem_ball_zero_iff.mpr ((e.fst_le z).trans_lt
      (mem_ball_zero_iff.mp hz'))⟩,mem_univ _⟩
  have hp' := hp.trans_le (measure_mono hi)
  rw [Measure.prod_prod] at hp'
  by_contra! he
  rw [nonpos_iff_eq_zero.mp he,zero_mul] at hp'
  exact lt_irrefl _ hp'

theorem Frame.contact (e : Frame n) (hw : e.join (0,1) = w) (hl : AxialProfile s C w) :
    (0:X) ∈ edge (e.sectionAt C) := by
  have h := e.column_at hw hl
  have hm := hl.region.measurableSet
  obtain ⟨h₀,h₁⟩ := on_edge hl.contact
  have h' : e.join ⁻¹' Cᶜ = column (e.sectionAt C)ᶜ := by
    rw [preimage_compl,h];ext z;simp [column]
  exact phase_edge _ ⟨e.phase_down hm h h₀,e.phase_down hm.compl h' h₁⟩

theorem Frame.cone_down (e : Frame n) (h : cone C) : cone (e.sectionAt C) := by
  intro r hr
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  change e.join (r⁻¹ • x,0) ∈ C ↔ e.join (x,0) ∈ C
  rw [← smul_mem_smul_set_iff₀ hr.ne' C (e.join (r⁻¹ • x,0)),← map_smul,h r hr]
  simp [Prod.smul_mk,smul_inv_smul₀ hr.ne']

#print axioms Frame.fst_le
#print axioms Frame.phase_down
#print axioms Frame.contact
#print axioms Frame.cone_down

end NonLocalLib.Application.F5.Reduction
