module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set CompactlySupportedContinuousMap
open scoped ContDiff CompactlySupported

noncomputable section

namespace NonLocalLib.Application.C10

namespace SignedRiesz

variable {X : Type*} [NormedAddCommGroup X]

/-- Use two copies of the test space so that domination by the
positive supremum gives two positive extensions simultaneously. -/
abbrev Pair (X : Type*) [TopologicalSpace X] := C_c(X,ℝ) × C_c(X,ℝ)

def values (p : Pair X) := insert (0:ℝ) (range p.1 ∪ range p.2)

def height (p : Pair X) := sSup (values p)

theorem valuesBounded (p : Pair X) : BddAbove (values p) := by
  have h (f : C_c(X,ℝ)) := (f.hasCompactSupport.isCompact_range
    (map_continuous f)).bddAbove
  exact ((h p.1).union (h p.2)).insert _

theorem nonneg (p : Pair X) : 0 ≤ height p :=
  le_csSup (valuesBounded p) (mem_insert _ _)

theorem left (p : Pair X) (x : X) : p.1 x ≤ height p :=
  le_csSup (valuesBounded p) (Or.inr (Or.inl ⟨x,rfl⟩))

theorem right (p : Pair X) (x : X) : p.2 x ≤ height p :=
  le_csSup (valuesBounded p) (Or.inr (Or.inr ⟨x,rfl⟩))

theorem heightLe (p : Pair X) {a : ℝ} (h : 0 ≤ a)
    (hf : ∀ x, p.1 x ≤ a) (hg : ∀ x, p.2 x ≤ a) : height p ≤ a := by
  unfold height values
  apply csSup_le ⟨0,mem_insert _ _⟩
  rintro y (rfl|⟨x,rfl⟩|⟨x,rfl⟩)
  · exact h
  · exact hf x
  · exact hg x

theorem subadditive (p q : Pair X) : height (p+q) ≤ height p + height q := by
  apply heightLe _ (add_nonneg (nonneg _) (nonneg _))
  · exact fun x => add_le_add (left p x) (left q x)
  · exact fun x => add_le_add (right p x) (right q x)

theorem scale (p : Pair X) (c : ℝ) (hc : 0 < c) : height (c • p) = c * height p := by
  apply le_antisymm
  · apply heightLe _ (mul_nonneg hc.le (nonneg p))
    · exact fun x => mul_le_mul_of_nonneg_left (left p x) hc.le
    · exact fun x => mul_le_mul_of_nonneg_left (right p x) hc.le
  · rw [mul_comm,← le_div_iff₀ hc]
    apply heightLe _ (div_nonneg (nonneg _) hc.le)
    · intro x
      rw [le_div_iff₀ hc,mul_comm]
      exact left (c • p) x
    · intro x
      rw [le_div_iff₀ hc,mul_comm]
      exact right (c • p) x

/-- Encode opposite smooth data in the domain of the extension. -/
def domain (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Submodule ℝ (Pair X) where
  carrier := {p | ContDiff ℝ ∞ p.1 ∧ p.2 = -p.1}
  zero_mem' := ⟨contDiff_const, by simp⟩
  add_mem' := by
    rintro p q ⟨hp,ep⟩ ⟨hq,eq⟩
    exact ⟨hp.add hq,by simp [ep,eq,add_comm]⟩
  smul_mem' := by
    rintro c p ⟨hp,ep⟩
    exact ⟨hp.const_smul c,by ext x; simp [ep]⟩

variable [NormedSpace ℝ X]

theorem extend (L : C_c(X,ℝ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ f g : C_c(X,ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → L (f+g) = L f + L g)
    (hs : ∀ (c : ℝ) (f : C_c(X,ℝ)), ContDiff ℝ ∞ f → L (c • f) = c * L f)
    (hb : ∀ (f : C_c(X,ℝ)) (B : ℝ), ContDiff ℝ ∞ f → 0 ≤ B →
      (∀ x, |f x| ≤ B) → L f ≤ M * B) :
    ∃ G : Pair X →ₗ[ℝ] ℝ, (∀ f : C_c(X,ℝ), ContDiff ℝ ∞ f → G (f,-f) = L f) ∧
      (∀ p : Pair X, G p ≤ M * height p) ∧ (∀ p : Pair X, 0 ≤ p → 0 ≤ G p) := by
  let F : (domain X) →ₗ[ℝ] ℝ :=
    { toFun := fun p => L p.val.1
      map_add' := fun p q => ha _ _ p.property.1 q.property.1
      map_smul' := fun c p => hs c _ p.property.1 }
  have h (p : domain X) : F p ≤ M * height p.val := by
    apply hb _ _ p.property.1 (nonneg _)
    intro x
    have hr := right p.val x
    rw [p.property.2,CompactlySupportedContinuousMap.neg_apply] at hr
    exact abs_le.mpr ⟨neg_le.mpr hr,left _ _⟩
  obtain ⟨G,hG,hG'⟩ := exists_extension_of_le_sublinear ⟨domain X,F⟩
    (fun p => M * height p) (fun c hc p => by rw [scale _ _ hc]; ring)
    (fun p q => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (subadditive p q) hM) h
  refine ⟨G,fun f hf => hG ⟨(f,-f),hf,rfl⟩,hG',?_⟩
  intro p hp
  have h₀ : height (-p) ≤ 0 := heightLe _ le_rfl
    (fun x => neg_nonpos.mpr (hp.1 x)) (fun x => neg_nonpos.mpr (hp.2 x))
  have h₁ := (hG' (-p)).trans (mul_nonpos_of_nonneg_of_nonpos hM h₀)
  simpa only [map_neg,neg_nonpos] using h₁

#print axioms extend

variable [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]

omit [NormedSpace ℝ X] in
/-- Bounded mass follows by testing continuous cutoffs on arbitrary
compact sets and using inner regularity on the whole space. -/
theorem finite (Λ : C_c(X,ℝ) →ₚ[ℝ] ℝ) (M : ℝ)
    (h : ∀ f : C_c(X,ℝ), (∀ x, f x ≤ 1) → Λ f ≤ M) :
    IsFiniteMeasure (RealRMK.rieszMeasure Λ) := by
  constructor
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r:=M))
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨g,hg,_,hc,hg'⟩ := exists_continuous_one_zero_of_isCompact hK
    isClosed_empty (disjoint_empty K)
  let f : C_c(X,ℝ) := ⟨g,hc⟩
  exact (RealRMK.rieszMeasure_le_of_eq_one Λ (f:=f) (fun x => (hg' x).1)
    hK (fun x hx => hg hx)).trans (ENNReal.ofReal_le_ofReal (h f fun x => (hg' x).2))

/-- Signed representation of a uniformly bounded linear functional
on smooth compactly supported scalar functions. Positivity of the
extension on pairs supplies two finite measures. -/
theorem signed (L : C_c(X,ℝ) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (ha : ∀ f g : C_c(X,ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → L (f+g) = L f + L g)
    (hs : ∀ (c : ℝ) (f : C_c(X,ℝ)), ContDiff ℝ ∞ f → L (c • f) = c * L f)
    (hb : ∀ (f : C_c(X,ℝ)) (B : ℝ), ContDiff ℝ ∞ f → 0 ≤ B →
      (∀ x, |f x| ≤ B) → L f ≤ M * B) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : C_c(X,ℝ), ContDiff ℝ ∞ f → L f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  obtain ⟨G,he,hg,hp⟩ := extend L M hM ha hs hb
  let P : C_c(X,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (G.comp (LinearMap.inl _ _ _)) (fun f hf => hp (f,0) ⟨hf,le_rfl⟩)
  let N : C_c(X,ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    (G.comp (LinearMap.inr _ _ _)) (fun f hf => hp (0,f) ⟨le_rfl,hf⟩)
  refine ⟨RealRMK.rieszMeasure P,RealRMK.rieszMeasure N,finite P M ?_,finite N M ?_,?_⟩
  · intro f hf
    exact (hg (f,0)).trans (mul_le_of_le_one_right hM
      (heightLe _ zero_le_one hf (fun _ => zero_le_one)))
  · intro f hf
    exact (hg (0,f)).trans (mul_le_of_le_one_right hM
      (heightLe _ zero_le_one (fun _ => zero_le_one) hf))
  · intro f hf
    rw [RealRMK.integral_rieszMeasure,RealRMK.integral_rieszMeasure,← he f hf]
    change G (f,-f) = G (f,0) - G (0,f)
    rw [← map_sub]
    simp

#print axioms signed

end SignedRiesz

end NonLocalLib.Application.C10
