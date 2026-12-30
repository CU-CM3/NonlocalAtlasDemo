module

public import NonLocalLib.Application.H5NoiseJointFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, additivity and consistency on overlapping grids
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω U V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {v b : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {C : ℝ} {s t u : ℝ≥0}

/-- Primitive interval data of Brownian motion and an independent point
measure. Freshness is relative to the given filtration. Only finite
collections of consecutive intervals are used. -/
structure IntervalNoise (μ : Measure Ω) (U : Type*) [MeasurableSpace U]
    (ν : Measure V) (p : ℕ) where
  history : Filtration ℝ≥0 mΩ
  w : ℝ≥0 → ℝ≥0 → Ω → U
  G : U → Fin p → ℝ
  N : Set V → U → ℕ
  marks : U → Measure V
  adapted : ∀ s t, s ≤ t → Measurable[history t] (w s t)
  block : ∀ s t, s ≤ t → MixedBlock (μ.map (w s t)) ν (t-s) G N marks
  future : ∀ s t u, s ≤ t → t ≤ u →
    FutureBlock μ (history s) (fun ω => (w s u ω,w s t ω,w t u ω))
  combine : ∀ s t u, s ≤ t → t ≤ u →
    ∀ᵐ ω ∂μ, G (w s u ω) = G (w s t ω) + G (w t u ω)
  joins : ∀ s t u, s ≤ t → t ≤ u → JoinsCounts μ ν N (w s u) (w s t) (w t u)

variable (W : IntervalNoise μ U ν p)

omit [IsProbabilityMeasure μ] in
theorem IntervalNoise.fresh (h : s ≤ t) : FutureBlock μ (W.history s) (W.w s t) :=
  (W.future s t t h le_rfl).after measurable_fst

omit [IsProbabilityMeasure μ] in
theorem IntervalNoise.measurable (h : s ≤ t) : Measurable (W.w s t) :=
  (W.adapted _ _ h).mono (W.history.le t) le_rfl

theorem IntervalNoise.probability (h : s ≤ t) : IsProbabilityMeasure (μ.map (W.w s t)) :=
  (Measure.isProbabilityMeasure_map_iff (W.measurable h).aemeasurable).mpr inferInstance

/-- A jointly measurable version of each interval integral. No a.s.
consistency or isometry condition occurs in the definition. -/
structure PointField (W : IntervalNoise μ U ν p) (q : E → V → E) where
  value : ℝ≥0 → ℝ≥0 → E → U → E
  measurable : ∀ s t, s ≤ t → Measurable (Function.uncurry (value s t))
  integral : ∀ s t, s ≤ t → ∀ x, PointIntegral (μ.map (W.w s t)) ν (t-s)
    W.N (q x) (value s t x)

def IntervalNoise.integrals [CompleteSpace E] (hl : LipschitzNoise ν π b σ q C)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) : PointField W q := by
  have h (s t : ℝ≥0) : ∃ Z : E → U → E, s ≤ t →
      Measurable (Function.uncurry Z) ∧
      ∀ x, PointIntegral (μ.map (W.w s t)) ν (t-s) W.N (q x) (Z x) := by
    by_cases hst : s ≤ t
    · have := W.probability hst
      obtain ⟨Z,hZ⟩ := (W.block s t hst).field hl hπ e
      exact ⟨Z, fun _ => hZ⟩
    · exact ⟨0,fun h => (hst h).elim⟩
  exact ⟨fun s t => (h s t).choose,fun s t hst => ((h s t).choose_spec hst).1,
    fun s t hst => ((h s t).choose_spec hst).2⟩

#print axioms IntervalNoise.fresh
#print axioms IntervalNoise.measurable
#print axioms IntervalNoise.probability

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω U V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {v b : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {C : ℝ} {s t u : ℝ≥0}

variable {W : IntervalNoise μ U ν p} (D : PointField W q)
    {x : Ω → E}

def PointField.randomPart (σ : E → Fin p → E) (s t : ℝ≥0) (z : E × U) : E :=
  gaussianMove (σ z.1) (W.G z.2) + D.value s t z.1 z.2

omit [IsProbabilityMeasure μ] in
theorem PointField.borel (hs : Continuous σ) (hst : s ≤ t) :
    Measurable (D.randomPart σ s t) := by
  have hh := stateStep_measurable (b₀:=fun _ => 0) measurable_const hs
    (W.block s t hst).normal.measured (D.measurable s t hst) (t-s)
  unfold PointField.randomPart
  simpa [Function.uncurry_def,stateStep,levyStep] using hh

omit [IsProbabilityMeasure μ] in
theorem PointField.fixed (σ : E → Fin p → E) (hst : s ≤ t) (htu : t ≤ u)
    (z : E) : ∀ᵐ ω ∂μ, D.randomPart σ s u (z,W.w s u ω) =
      D.randomPart σ s t (z,W.w s t ω) + D.randomPart σ t u (z,W.w t u ω) := by
  have hsu := hst.trans htu
  have he := (D.integral s u hsu z).append (D.integral s t hst z) (D.integral t u htu z)
    (W.measurable hsu) (W.measurable hst) (W.measurable htu) (W.joins _ _ _ hst htu)
    (by rw [add_comm,tsub_add_tsub_cancel htu hst])
  filter_upwards [he,W.combine _ _ _ hst htu] with ω hj hg
  simp only [randomPart,hj,hg,gaussianMove, Pi.add_apply,add_smul,Finset.sum_add_distrib]
  abel

theorem PointField.past (hs : Continuous σ) (hst : s ≤ t) (htu : t ≤ u)
    (hx : Measurable[W.history s] x) : ∀ᵐ ω ∂μ,
    D.randomPart σ s u (x ω,W.w s u ω) =
      D.randomPart σ s t (x ω,W.w s t ω) + D.randomPart σ t u (x ω,W.w t u ω) := by
  let f := fun z : E × U × U × U => D.randomPart σ s u (z.1,z.2.1)
  let g := fun z : E × U × U × U =>
    D.randomPart σ s t (z.1,z.2.2.1) + D.randomPart σ t u (z.1,z.2.2.2)
  have hf : Measurable f := (D.borel hs (hst.trans htu)).comp
    (measurable_fst.prodMk measurable_snd.fst)
  have hg : Measurable g := ((D.borel hs hst).comp
    (measurable_fst.prodMk measurable_snd.snd.fst)).add
    ((D.borel hs htu).comp (measurable_fst.prodMk measurable_snd.snd.snd))
  exact (W.future _ _ _ hst htu).substitute (W.history.le s) hx
    ((W.measurable (hst.trans htu)).prodMk ((W.measurable hst).prodMk (W.measurable htu)))
    hf hg (D.fixed σ hst htu)

#print axioms PointField.borel
#print axioms PointField.fixed
#print axioms PointField.past

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω U V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {v b : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {C : ℝ} {s t u : ℝ≥0}

variable {W : IntervalNoise μ U ν p} (D : PointField W q)
    {x : Ω → E}

/-- An exactly zero diagonal; off this diagonal the field uses the
constructed compensated integral without any changes. -/
def PointField.center (π : E →L[ℝ] H) (σ : E → Fin p → E) (s t : ℝ≥0) (x : E)
    (ω : Ω) : H :=
  if s = t then 0 else π (D.randomPart σ s t (x,W.w s t ω))

omit [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem PointField.refl (π : E →L[ℝ] H) (σ : E → Fin p → E) (s : ℝ≥0) (x : E)
    (ω : Ω) : D.center π σ s s x ω = 0 := by simp [center]

omit [CompleteSpace H] in
theorem PointField.eval (π : E →L[ℝ] H) (hs : Continuous σ)
    (hst : s ≤ t) (hx : Measurable[W.history s] x) :
    ∀ᵐ ω ∂μ, D.center π σ s t (x ω) ω = π (D.randomPart σ s t (x ω,W.w s t ω)) := by
  by_cases he : s = t
  · subst t
    filter_upwards [D.past hs le_rfl le_rfl hx] with ω h
    have h0 := (add_left_cancel (h.symm.trans (add_zero _).symm))
    rw [D.refl,h0,map_zero]
  · simp [center,he]

omit [CompleteSpace H] in
theorem PointField.add (π : E →L[ℝ] H) (hs : Continuous σ)
    (hst : s ≤ t) (htu : t ≤ u) (hx : Measurable[W.history s] x) :
    ∀ᵐ ω ∂μ, D.center π σ s u (x ω) ω =
      D.center π σ s t (x ω) ω + D.center π σ t u (x ω) ω := by
  filter_upwards [D.eval π hs (hst.trans htu) hx,D.eval π hs hst hx,
    D.eval π hs htu (hx.mono (W.history.mono hst) le_rfl), D.past hs hst htu hx]
    with ω h h₁ h₂ h₃
  rw [h,h₁,h₂,h₃,map_add]

#print axioms PointField.refl
#print axioms PointField.eval
#print axioms PointField.add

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
variable {b : X × ℝ → X × ℝ} {D : ItoPartition μ U ν v σ q a P r m}

omit [CompleteSpace H] mΩ [MeasurableSpace X] [ProperSpace X] [BorelSpace X] in
theorem step_pair_integral (hm : 0 < m) (x y : ℕ → Ω → X × ℝ) (ω : Ω) :
    (r:ℝ) * (∫ s, noiseCost π ν σ q (x (leftIndex m s) ω) (y (leftIndex m s) ω) ∂unitSpan) =
      ∑ j ∈ Finset.range m, ((r:ℝ)/m) * noiseCost π ν σ q (x j ω) (y j ω) := by
  let G := fun j => noiseCost π ν σ q (x j ω) (y j ω)
  have h := step_average hm G m
  rw [prefixCell, div_self (by positivity : (m:ℝ) ≠ 0)] at h
  change (r:ℝ) * (∫ s in Ioc (0:ℝ) 1, G (leftIndex m s)) = _
  rw [h, Finset.mul_sum]
  simp only [smul_eq_mul, G, ← mul_assoc, mul_one_div]

variable (D) (A B : LocalSteps D.ℱ R m X)

theorem terminal_integral [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q))) (hm : 0 < m) :
    (∫ ω, ‖stepIntegral D π A m ω - stepIntegral D π B m ω‖^2 ∂μ) =
      (r:ℝ) * ∫ ω, ∫ s, noiseCost π ν σ q (A.x (leftIndex m s) ω)
        (B.x (leftIndex m s) ω) ∂unitSpan ∂μ := by
  rw [step_pair_energy D A B hl e hv hc le_rfl, ← integral_const_mul]
  simp_rw [step_pair_integral hm A.x B.x]
  refine (integral_finsetSum _ ?_).symm
  intro j hj
  have hi := Finset.mem_range.mp hj
  exact (integrated_pair ((A.past j hi).mono (D.ℱ.le _) le_rfl)
    ((B.past j hi).mono (D.ℱ.le _) le_rfl)
    (A.bounded j hi) (B.bounded j hi) hl hc).const_mul _

#print axioms step_pair_integral
#print axioms terminal_integral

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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

/-- At a fixed horizon, observe one filtered solution on all uniform
grids. Two adjoining future blocks add at a predictable argument. This
avoids selecting a modification that is additive for all states at once. -/
structure SharedGrids (μ : Measure Ω) (U : Type*) [MeasurableSpace U] (ν : Measure V)
    (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ) (a : ℝ≥0)
    (P : Measure (Path X)) (r : ℝ≥0) (Y : Ω → Path X) where
  grid : ∀ m, 0 < m → ItoPartition μ U ν v σ q a P r m
  history : Filtration ℝ≥0 mΩ
  driver : ℝ≥0 → ℝ≥0 → (X × ℝ) → Ω → H
  diagonal : ∀ t x ω, driver t t x ω = 0
  add : ∀ s t u, s ≤ t → t ≤ u → ∀ x : Ω → X × ℝ, Measurable[history s] x →
    ∀ᵐ ω ∂μ, driver s u (x ω) ω = driver s t (x ω) ω + driver t u (x ω) ω
  times : ∀ m hm, ∀ i ≤ m, (grid m hm).ℱ i = history (knot r m i)
  nodes : ∀ m hm, ∀ᵐ ω ∂μ, ∀ j ≤ m, (grid m hm).u j ω = Y ω (knot r m j)
  same : ∀ m hm, ∀ i < m, ∀ x : Ω → X × ℝ, Measurable[(grid m hm).ℱ i] x →
    ∀ᵐ ω ∂μ, centeredBlock π v ((grid m hm).k i) ((r:ℝ)/m)
      (x ω,(grid m hm).w i ω) =
      driver (knot r m i) (knot r m (i+1)) (x ω) ω

theorem knot_mono (r : ℝ≥0) (m : ℕ) : Monotone (knot r m) := by
  intro i j h
  unfold knot
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    {hm : 0 < m} {hN : 0 < N}
include G

omit [CompleteSpace H] [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem SharedGrids.nested (he : N = m*k) (hk : 0 < k) (hi : i < N) :
    (G.grid m hm).ℱ (i/k) ≤ (G.grid N hN).ℱ i := by
  have hl := (Nat.div_lt_iff_lt_mul hk).mpr (hi.trans_eq he)
  rw [G.times m hm _ hl.le, G.times N hN _ hi.le, ← same_knot r he hk]
  apply G.history.mono
  unfold knot
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.toNNReal_mono (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.div_mul_le_self i k)) (by positivity))

omit [CompleteSpace H] [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
def SharedGrids.repeatValues (hm : 0 < m) (hN : 0 < N)
    (he : N = m*k) (hk : 0 < k) (A : LocalSteps (G.grid m hm).ℱ R m X) :
    LocalSteps (G.grid N hN).ℱ R N X where
  x j := A.x (j/k)
  past _ hj := (A.past _ ((Nat.div_lt_iff_lt_mul hk).mpr (hj.trans_eq he))).mono
    (G.nested he hk hj) le_rfl
  bounded _ hj := A.bounded _ ((Nat.div_lt_iff_lt_mul hk).mpr (hj.trans_eq he))

omit [CompleteSpace H] [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem SharedGrids.field_sum (A : LocalSteps (G.grid m hm).ℱ R m X) (hi : i ≤ m) :
    ∀ᵐ ω ∂μ, stepIntegral (G.grid m hm) π A i ω =
      ∑ j ∈ Finset.range i, (G.driver (knot r m j) (knot r m (j+1)) (A.x j ω) ω) := by
  have hh : ∀ᵐ ω ∂μ, ∀ j, ∀ _hj : j < m,
      centeredBlock π v ((G.grid m hm).k j) ((r:ℝ)/m)
        (A.x j ω,(G.grid m hm).w j ω) =
      G.driver (knot r m j) (knot r m (j+1)) (A.x j ω) ω :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => G.same m hm j hj _ (A.past j hj)
  filter_upwards [hh] with ω hω
  rw [stepIntegral, cellSum, min_eq_left hi]
  exact Finset.sum_congr rfl fun j hj => hω j ((Finset.mem_range.mp hj).trans_le hi)

#print axioms knot_mono
#print axioms SharedGrids.nested
#print axioms SharedGrids.field_sum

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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    {hm : 0 < m} {hN : 0 < N}
include G

omit [CompleteSpace H] [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
theorem SharedGrids.repeat_integral (he : N = m*k) (hk : 0 < k)
    (A : LocalSteps (G.grid m hm).ℱ R m X) (hi : i ≤ m) :
    stepIntegral (G.grid N hN) π (G.repeatValues hm hN he hk A) (i*k) =ᵐ[μ]
      stepIntegral (G.grid m hm) π A i := by
  have hle : i*k ≤ N := (Nat.mul_le_mul_right k hi).trans_eq he.symm
  have hadd : ∀ᵐ ω ∂μ, ∀ j, j < i*k →
      G.driver (knot r m (j/k)) (knot r N (j+1)) (A.x (j/k) ω) ω =
        G.driver (knot r m (j/k)) (knot r N j) (A.x (j/k) ω) ω +
          G.driver (knot r N j) (knot r N (j+1)) (A.x (j/k) ω) ω := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun hj => ?_
    have hji := (Nat.div_lt_iff_lt_mul hk).mpr hj
    have hjm := hji.trans_le hi
    apply G.add
    · rw [← same_knot r he hk]
      exact knot_mono r N (Nat.div_mul_le_self j k)
    · exact knot_mono r N (Nat.le_succ _)
    · rw [← G.times m hm (j/k) hjm.le]
      exact A.past _ hjm
  filter_upwards [hadd,G.field_sum (G.repeatValues hm hN he hk A) hle,G.field_sum A hi] with ω hω hf hc
  rw [hf,hc]
  have eq := refine_sum (fun j l => G.driver (knot r m l) (knot r N j) (A.x l ω) ω)
    (fun j => j) hk i
  simp only [same_knot r he hk, G.diagonal, sub_zero] at eq
  refine (Finset.sum_congr rfl ?_).trans eq
  intro j hj
  have h' := hω _ (Finset.mem_range.mp hj)
  rw [h',add_sub_cancel_left]
  rfl

omit [CompleteSpace H] [ProperSpace X] [IsProbabilityMeasure μ] in
theorem SharedGrids.repeat_samples (he : N = m*k) (hk : 0 < k)
    (hm : 0 < m) (hN : 0 < N) (hR : 0 < R) :
    ∀ᵐ ω ∂μ, ∀ s ∈ Ioc (0:ℝ) 1,
      (G.repeatValues hm hN he hk ((G.grid m hm).frozenSteps hR)).x
        (leftIndex N s) ω = radial R (startStep r m (Y ω) s) := by
  filter_upwards [G.nodes m hm] with ω hω
  intro s hs
  change radial R ((G.grid m hm).u (leftIndex N s / k) ω) = _
  rw [index_refined he hm hk hs.1,hω _ (index_below hm hs).le]
  rfl

#print axioms SharedGrids.repeat_integral
#print axioms SharedGrids.repeat_samples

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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable (G : SharedGrids μ U ν π v σ q a P r Y)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q)))
    (h₁ : Continuous (singleCost π ν σ q))

def gridGap (π : X × ℝ →L[ℝ] H) (ν : Measure V)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (R : ℝ) (r : ℝ≥0) (m N : ℕ) (Y : Path X) :=
  ∫ s, noiseCost π ν σ q (radial R (startStep r m Y s))
    (radial R (startStep r N Y s)) ∂unitSpan

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
include hl e hv hc

/-- The two uniform grids need not divide each other. Regroup the
frozen integrands, never independently resampling the driver. -/
theorem SharedGrids.gap_eq (hm : 0 < m) (hN : 0 < N) (hR : 0 < R) :
    (∫ ω, ‖centeredStep (G.grid m hm) π R m ω - centeredStep (G.grid N hN) π R N ω‖^2 ∂μ) =
      (r:ℝ) * ∫ ω, gridGap π ν σ q R r m N (Y ω) ∂μ := by
  have hp := Nat.mul_pos hm hN
  let D := G.grid (m*N) hp
  let A := G.repeatValues hm hp rfl hN ((G.grid m hm).frozenSteps hR)
  let B := G.repeatValues hN hp (Nat.mul_comm m N) hm ((G.grid N hN).frozenSteps hR)
  have u : stepIntegral D π A (m*N) =ᵐ[μ] centeredStep (G.grid m hm) π R m := by
    rw [← stepIntegral_left (G.grid m hm) hR]
    exact G.repeat_integral (hN:=hp) rfl hN _ le_rfl
  have w : stepIntegral D π B (m*N) =ᵐ[μ] centeredStep (G.grid N hN) π R N := by
    rw [← stepIntegral_left (G.grid N hN) hR]
    have hu := G.repeat_integral (hN:=hp) (Nat.mul_comm m N) hm
      ((G.grid N hN).frozenSteps hR) le_rfl
    rw [show N*m=m*N from Nat.mul_comm ..] at hu
    exact hu
  refine Eq.trans ?_ ((terminal_integral D A B hl e hv hc hp).trans ?_)
  · apply integral_congr_ae
    filter_upwards [u,w] with ω ha hb
    rw [ha,hb]
  · apply congrArg ((r:ℝ) * ·)
    apply integral_congr_ae
    filter_upwards [G.repeat_samples rfl hN hm hp hR,
      G.repeat_samples (Nat.mul_comm m N) hm hN hp hR] with ω ha hb
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    change noiseCost π ν σ q (A.x (leftIndex (m*N) s) ω) (B.x (leftIndex (m*N) s) ω) = _
    exact congrArg₂ (noiseCost π ν σ q) (ha s hs) (hb s hs)

#print axioms SharedGrids.gap_eq

end NonLocalLib.Application.H5Path
