module

public import NonLocalLib.Application.G6ContinuumRecovery
public import NonLocalLib.Application.G6EnergyTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, normalization and the two discrete energy formulas
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
open Module Metric
open NonLocalLib.Kernel.BondScale
variable {u v : E → ℝ} {g : E → E} {r κ B : ℝ}
open NonLocalLib.Kernel.CellAverage
local notation "vol" => (volume : Measure E)
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy
variable {c : ℝ}
open scoped RealInnerProductSpace ContDiff
variable {z : E} {d f : E → ℝ}
variable {s : ℝ}

theorem Gradient.scale (hg : Gradient D u g) (c : ℝ) :
    Gradient D (fun x => c*u x) (c • g) := by
  have hm := hg.mem.const_smul c
  refine ⟨hm,fun z => ⟨hm.const_inner z,fun f hf => ?_⟩⟩
  simp only [Pi.smul_apply,real_inner_smul_right,mul_left_comm (f _) c,
    mul_left_comm (diff _ _ _) c]
  rw [integral_const_mul,integral_const_mul,(hg.deriv z).parts f hf,mul_neg]

theorem bulk_scale (D : Set E) (ρ : E → ℝ) (g : E → E) (c : ℝ) :
    bulk D ρ (c • g) = c^2 * bulk D ρ g := by
  rw [bulk,bulk,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem scale_energy (hd : IsOpen D) (ρ u : E → ℝ) (s : ℝ) (hc : c ≠ 0) :
    limitEnergy D ρ s (fun x => c*u x) = limitEnergy D ρ (s*c^2) u := by
  by_cases hg : ∃ g, Gradient D u g
  · obtain ⟨g,hg⟩ := hg
    rw [(hg.scale c).eval hd,hg.eval hd,bulk_scale,mul_assoc]
  have hn : ¬ ∃ g, Gradient D (fun x => c*u x) g := by
    rintro ⟨v,hv⟩
    apply hg
    exact ⟨c⁻¹ • v,by simpa only [inv_mul_cancel_left₀ hc] using hv.scale c⁻¹⟩
  rw [limitEnergy,limitEnergy,dite_eq_right hn,dite_eq_right hg]

/-- The factor 1/β in (1.23) comes from scaling the *argument* of
the Dirichlet functional. In particular the domain is u/√ρ ∈ H¹(D). -/
theorem normalized_energy (hd : IsOpen D) (ρ : E → ℝ) (hc : 0 < c) (s : ℝ) :
    (fun u => limitEnergy D ρ s (down (fun x => c * D.indicator ρ x) u)) =
    fun u => limitEnergy D ρ (s/c) (fun x => u x / Real.sqrt (ρ x)) := by
  funext u
  let v := fun x => u x / Real.sqrt (ρ x)
  let w := down (fun x => c * D.indicator ρ x) u
  have hq : ∀ᵐ x ∂volume, x ∈ D → w x = (Real.sqrt c)⁻¹ * v x := by
    filter_upwards with x hx
    simp only [w,v,down,indicator_of_mem hx,Real.sqrt_mul hc.le,mul_inv,
      div_eq_inv_mul,mul_assoc]
  have he : limitEnergy D ρ s w = limitEnergy D ρ s (fun x => (Real.sqrt c)⁻¹*v x) := by
    by_cases hg : ∃ g, Gradient D w g
    · obtain ⟨g,hg⟩ := hg
      rw [hg.eval hd,(hg.change hq).eval hd]
    have hh : ¬ ∃ g, Gradient D (fun x => (Real.sqrt c)⁻¹*v x) g := by
      rintro ⟨g,hg'⟩
      exact hg ⟨g,hg'.change (hq.mono fun _ hx hD => (hx hD).symm)⟩
    rw [limitEnergy,limitEnergy,dite_eq_right hg,dite_eq_right hh]
  refine he.trans ?_
  rw [scale_energy hd ρ v s (inv_ne_zero (Real.sqrt_pos.mpr hc).ne'),inv_pow,Real.sq_sqrt hc.le,
    ← div_eq_mul_inv]

#print axioms Gradient.scale
#print axioms bulk_scale
#print axioms scale_energy
#print axioms normalized_energy

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

structure RadialData (η : ℝ → ℝ) (d : ℕ) : Prop where
  nonnegative : ∀ r ≥ 0, 0 ≤ η r
  positive : 0 < η 0
  continuous : ContinuousWithinAt η (Ici 0) 0
  decreasing : AntitoneOn η (Ici 0)
  finite : moment η d

theorem RadialData.extend {d : ℕ} (h : RadialData η d) :
    Profile (extendProfile η) ∧ moment (extendProfile η) d := by
  refine ⟨from_radii h.nonnegative h.decreasing h.positive h.continuous,?_⟩
  refine Integrable.congr h.finite ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [extendProfile,max_eq_left (show 0 < t from ht).le]

/-- Formula (1.18), all positive sizes n = k + 1. -/
def graph14 (η : ℝ → ℝ) (z : ℕ → E) (ε : ℕ → ℝ) (k : ℕ) (u : E → ℝ) :=
  let x := fun i : Fin (k+1) => z i.val
  let W := NonLocalLib.Kernel.RadialGraph.weight η (finrank ℝ E) (ε (k+1)) x
  (∑ i, ∑ j, W i j * (u (x i)-u (x j))^2) / ((k+1:ℝ)^2 * ε (k+1)^2)

/-- Formula (1.22). The degree D i is the full row sum. -/
def graph16 (η : ℝ → ℝ) (z : ℕ → E) (ε : ℕ → ℝ) (k : ℕ) (u : E → ℝ) :=
  let x := fun i : Fin (k+1) => z i.val
  let W := NonLocalLib.Kernel.RadialGraph.weight η (finrank ℝ E) (ε (k+1)) x
  let D := fun i => ∑ j, W i j
  (∑ i, ∑ j, W i j * (u (x i)/√(D i)-u (x j)/√(D j))^2) /
    ((k+1:ℝ) * ε (k+1)^2)

omit [IsProbabilityMeasure μ] in
theorem formulas (hη : RadialData η (finrank ℝ E)) (hε : Bandwidth (finrank ℝ E) ε)
    (S : Sampling μ (pointsLaw z) (stepSize ε)) :
    (fun n => energy (extendProfile η) (pointsLaw z n) (finrank ℝ E) 2 (stepSize ε n)) =
      graph14 η z ε ∧ normalized (extendProfile η) (pointsLaw z) (stepSize ε) =
      graph16 η z ε := by
  have eq (k : ℕ) : NonLocalLib.Kernel.RadialGraph.weight (extendProfile η)
          (finrank ℝ E) (ε (k+1)) (fun i : Fin (k+1) => z i.val) =
      NonLocalLib.Kernel.RadialGraph.weight η
          (finrank ℝ E) (ε (k+1)) (fun i : Fin (k+1) => z i.val) := by
    funext i j
    simp only [NonLocalLib.Kernel.RadialGraph.weight,extendProfile,
      max_eq_left (div_nonneg dist_nonneg (hε.positive _ (Nat.succ_pos k)).le)]
  constructor
  · funext k u
    exact (graph_sums hη.extend.1 hε S k u).1.trans (by rw [eq k]; rfl)
  · funext k u
    exact (graph_sums hη.extend.1 hε S k u).2.trans (by rw [eq k]; rfl)

theorem extend_constants (η : ℝ → ℝ) (e : E) :
    sigma (extendProfile η) e = sigma η e ∧
    mass (extendProfile η) (volume : Measure E) = mass η (volume : Measure E) := by
  simp [sigma,mass,extendProfile]

#print axioms RadialData.extend
#print axioms formulas
#print axioms extend_constants

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {η : ℝ → ℝ} {ε : ℕ → ℝ} {z : ℕ → E}

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem RadialData.weights {I : Type*} {d : ℕ} (h : RadialData η d)
    (x : I → E) {r : ℝ} (hr : 0 < r) (i j : I) :
    0 ≤ NonLocalLib.Kernel.RadialGraph.weight η d r x i j :=
  div_nonneg (h.nonnegative _ (div_nonneg dist_nonneg hr.le)) (pow_nonneg hr.le _)

omit [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- In (1.22) every row contains its strictly positive diagonal weight,
even for a sample of size one. -/
theorem RadialData.row_positive {I : Type*} [Fintype I] {d : ℕ} (h : RadialData η d)
    (x : I → E) {r : ℝ} (hr : 0 < r) (i : I) :
    0 < ∑ j, NonLocalLib.Kernel.RadialGraph.weight η d r x i j := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun j _ => h.weights x hr i j)
    (Finset.mem_univ i))
  rw [NonLocalLib.Kernel.RadialGraph.weight,dist_self,zero_div]
  exact div_pos h.positive (pow_pos hr _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem graph_nonnegative (hη : RadialData η (finrank ℝ E))
    (hε : Bandwidth (finrank ℝ E) ε) (k : ℕ) (u : E → ℝ) :
    0 ≤ graph14 η z ε k u ∧ 0 ≤ graph16 η z ε k u := by
  have hr := hε.positive (k+1) (Nat.succ_pos k)
  unfold graph14 graph16
  dsimp only
  constructor <;> apply div_nonneg _ (by positivity) <;>
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hη.weights _ hr i j) (sq_nonneg _)

theorem coefficients [Nontrivial E] (hη : RadialData η (finrank ℝ E)) {e : E}
    (he : ‖e‖ = 1) :
    0 < mass η (volume : Measure E) ∧ 0 < sigma η e := by
  have c := coefficients_pos hη.extend.1 hη.extend.2 he
  rw [(extend_constants η e).1,(extend_constants η e).2] at c
  exact c

#print axioms RadialData.weights
#print axioms RadialData.row_positive
#print axioms graph_nonnegative
#print axioms coefficients

end NonLocalLib.Application.G6.Physical
