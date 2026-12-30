module

public import NonLocalLib.Application.H5ClockMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Correcting the spatial drift for two truncation conventions

The difference between a driving cutoff and the spatial truncation in
(2.5) can change both components of the drift. Separate the clock
correction from the net spatial offset and inspect each one.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

/-- Restore the printed clock drift while retaining the entire spatial
correction from the two different truncation conventions. -/
def horizontal (F : Coefficients X d) (ν : Measure V) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (x : X × ℝ) : X × ℝ :=
  adjusted F ν q J a x - timeMoment ν q x • ((0,1) : X × ℝ)

/-- The small and exterior driving marks need not match the spatial
box. Regularity here concerns the spatially corrected drift and the
printed clock coefficient, as seen in horizontal_time. -/
structure SpatialData (F : Coefficients X d) (ν : Measure V)
    (π : X × ℝ →L[ℝ] H) (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (C : ℝ) : Prop where
  box : BoxCut F.box
  law : ∀ z, IsProbabilityMeasure (J z)
  images : ∀ z, Away (F.K z.1) (ν.map (q z)) (J z) a
  covariance : ∀ z ξ, ((varForm (σ z) ξ/2:ℝ):ℂ) = F.diffusion z.1 ξ
  raw : LipschitzNoise ν π (horizontal F ν q J a) σ q C

omit [ProperSpace X] [BorelSpace X] in
theorem horizontal_add (F : Coefficients X d) (ν : Measure V) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (z : X × ℝ) :
    adjusted F ν q J a z = horizontal F ν q J a z + timeMoment ν q z • ((0,1) : X × ℝ) :=
  (sub_add_cancel ..).symm

omit [CompleteSpace H] in
theorem MarkData.spatial (h : MarkData F ν π σ q J a C) : SpatialData F ν π σ q J a C := by
  refine ⟨h.agreement.cut,h.law,h.images,h.covariance,?_⟩
  have he : horizontal F ν q J a = fun z => F.velocity z.1 := by
    funext z
    rw [horizontal,h.agreement.form,add_sub_cancel_right]
  rw [he]
  exact h.raw

omit [BorelSpace X] [ProperSpace X] in
theorem box_time (F : Coefficients X d) (u : X × ℝ) : (F.box u).2 = 0 := by
  let snd := ContinuousLinearMap.snd ℝ X ℝ
  change snd (F.box u) = _
  rw [Coefficients.box,map_sum]
  simp [snd]

omit [BorelSpace X] [ProperSpace X] in
theorem velocity_time (F : Coefficients X d) (x : X) : (F.velocity x).2 = F.γ x := by
  let snd := ContinuousLinearMap.snd ℝ X ℝ
  change snd (F.velocity x) = _
  rw [Coefficients.velocity,map_add,map_sum]
  simp [snd]

#print axioms horizontal_add
#print axioms MarkData.spatial
#print axioms box_time
#print axioms velocity_time

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

omit [CompleteSpace H] in
theorem SpatialData.shift_int (hd : SpatialData F ν π σ q J a C) (hi : mixedFinite F)
    (x : X × ℝ) :
    Integrable (fun u => u-F.box u) (ν.map (q x)) := by
  have h2 : Integrable (fun u => ‖u‖^2) (ν.map (q x)) :=
    (integrable_map_measure (by fun_prop) (hd.raw.measurable x).aemeasurable).mpr
      (hd.raw.square x)
  exact hd.box.offset_int (hd.images x) (hi _) h2

omit [CompleteSpace H] in
theorem SpatialData.first (hd : SpatialData F ν π σ q J a C) (hi : mixedFinite F)
    (x : X × ℝ) : Integrable (fun u => (q x u).2) ν := by
  have hj := hd.shift_int hi x
  have h := (integrable_map_measure hj.aestronglyMeasurable
    (hd.raw.measurable x).aemeasurable).mp hj
  simpa only [Function.comp_def,Prod.snd_sub,box_time,sub_zero] using h.snd

omit [CompleteSpace H] in
theorem SpatialData.horizontal_time (hd : SpatialData F ν π σ q J a C) (hi : mixedFinite F)
    (x : X × ℝ) : (horizontal F ν q J a x).2 = F.γ x.1 := by
  let snd := ContinuousLinearMap.snd ℝ X ℝ
  have hJ := hd.law x
  have hs : (∫ u, u-F.box u ∂ν.map (q x)).2 = timeMoment ν q x := by
    change snd (∫ u, u-F.box u ∂ν.map (q x)) = _
    rw [← snd.integral_comp_comm (hd.shift_int hi x)]
    have he (u : X × ℝ) : snd (u-F.box u) = u.2 := by simp [snd,box_time]
    simp only [he]
    rw [integral_map (hd.raw.measurable x).aemeasurable measurable_snd.aestronglyMeasurable]
    rfl
  have hl : (∫ u, F.box u ∂J x).2 = 0 := by
    change snd (∫ u, F.box u ∂J x) = 0
    rw [← snd.integral_comp_comm (hd.box.large_int (J:=J x))]
    simp [snd,box_time]
  simp [horizontal,adjusted,correctedDrift,hs,hl,velocity_time]

#print axioms SpatialData.shift_int
#print axioms SpatialData.first
#print axioms SpatialData.horizontal_time

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

def mismatch (F : Coefficients X d) (ν : Measure V) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (x : X × ℝ) : X :=
  (∫ u, (q x u).1-(F.box (q x u)).1 ∂ν) - (a:ℝ) • (∫ w, (F.box w).1 ∂J x)

structure RawMarks (F : Coefficients X d) (ν : Measure V)
    (π : X × ℝ →L[ℝ] H) (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) (C : ℝ) : Prop where
  box : BoxCut F.box
  law : ∀ z, IsProbabilityMeasure (J z)
  images : ∀ z, Away (F.K z.1) (ν.map (q z)) (J z) a
  covariance : ∀ z ξ, ((varForm (σ z) ξ/2:ℝ):ℂ) = F.diffusion z.1 ξ
  raw : LipschitzNoise ν π (fun z => F.velocity z.1) σ q C

omit [CompleteSpace H] in
theorem RawMarks.offset (hd : RawMarks F ν π σ q J a C) (hi : mixedFinite F)
    (x : X × ℝ) :
    horizontal F ν q J a x = F.velocity x.1 + (mismatch F ν q J a x,0) := by
  have h2 : Integrable (fun u => ‖u‖^2) (ν.map (q x)) :=
    (integrable_map_measure (by fun_prop) (hd.raw.measurable x).aemeasurable).mpr
      (hd.raw.square x)
  have ht := hd.box.offset_int (hd.images x) (hi _) h2
  have hm := (integrable_map_measure ht.aestronglyMeasurable
    (hd.raw.measurable x).aemeasurable).mp ht
  have := hd.law x
  have hj := hd.box.large_int (J:=J x)
  let p := ContinuousLinearMap.fst ℝ X ℝ
  let s := ContinuousLinearMap.snd ℝ X ℝ
  let f := fun u => q x u-F.box (q x u)
  have hf : Integrable f ν := hm
  rw [horizontal,adjusted,correctedDrift,integral_map (hd.raw.measurable x).aemeasurable
    ht.aestronglyMeasurable]
  apply Prod.ext
  · change p (F.velocity x.1+(∫ u, f u ∂ν)-(a:ℝ) • (∫ u, F.box u ∂J x) -
      timeMoment ν q x • (0,1)) = p (F.velocity x.1 + (mismatch F ν q J a x,0))
    rw [map_sub,map_sub,map_add,map_add,map_smul,map_smul,
      ← p.integral_comp_comm hf,← p.integral_comp_comm hj]
    simp [p,f,mismatch,add_sub_assoc]
  · change s (F.velocity x.1+(∫ u, f u ∂ν)-(a:ℝ) • (∫ u, F.box u ∂J x) -
      timeMoment ν q x • (0,1)) = s (F.velocity x.1 + (mismatch F ν q J a x,0))
    rw [map_sub,map_sub,map_add,map_add,map_smul,map_smul,
      ← s.integral_comp_comm hf,← s.integral_comp_comm hj]
    simp [s,f,box_time,timeMoment]

#print axioms RawMarks.offset

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

def OffsetBound (F : Coefficients X d) (ν : Measure V) (q : X × ℝ → V → X × ℝ)
    (J : X × ℝ → Measure (X × ℝ)) (a : ℝ≥0) : Prop :=
  ∃ B ≥ (0:ℝ), ∀ x y, ‖mismatch F ν q J a x-mismatch F ν q J a y‖ ≤ B * ‖x-y‖

omit [CompleteSpace H] in
theorem RawMarks.criterion (hd : RawMarks F ν π σ q J a C) (hi : mixedFinite F)
    (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) :
    (∃ K, SpatialData F ν π σ q J a K) ↔ OffsetBound F ν q J a := by
  have hh (x y) : π (horizontal F ν q J a x - horizontal F ν q J a y) =
      π (F.velocity x.1 - F.velocity y.1) +
        π (mismatch F ν q J a x - mismatch F ν q J a y,0) := by
    rw [hd.offset hi x,hd.offset hi y,add_sub_add_comm,map_add]
    simp
  have he (x y) :
      ‖(mismatch F ν q J a x - mismatch F ν q J a y,(0:ℝ))‖ =
        ‖mismatch F ν q J a x - mismatch F ν q J a y‖ := by simp [Prod.norm_def]
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K+C,add_nonneg hK.raw.positive hd.raw.positive,?_⟩
    intro x y
    rw [← he,add_mul]
    refine (hπ _).trans ?_
    have h := norm_sub_le (π (horizontal F ν q J a x - horizontal F ν q J a y))
      (π (F.velocity x.1-F.velocity y.1))
    have hu := h.trans (add_le_add (hK.raw.drift x y) (hd.raw.drift x y))
    rwa [hh,add_sub_cancel_left] at hu
  rintro ⟨B,hB,h⟩
  let K := C+‖π‖*B
  have hC : C ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨K,hd.box,hd.law,hd.images,hd.covariance,
    hd.raw.positive.trans hC,?_,hd.raw.measurable,hd.raw.square,?_⟩
  · intro x y
    unfold K
    rw [hh,add_mul,mul_assoc ‖π‖]
    refine (norm_add_le _ _).trans (add_le_add (hd.raw.drift _ _) ?_)
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((he _ _).le.trans (h _ _)) (norm_nonneg _))
  intro x y
  exact (hd.raw.energy _ _).trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))

omit [BorelSpace X] [ProperSpace X] in
theorem OffsetBound.of_constant {b : X}
    (h : ∀ z, mismatch F ν q J a z = b) : OffsetBound F ν q J a :=
  ⟨0,le_rfl,fun x y => by simp [h]⟩

#print axioms RawMarks.criterion
#print axioms OffsetBound.of_constant

end NonLocalLib.Application.H5Path
