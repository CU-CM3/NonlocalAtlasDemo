module

public import NonLocalLib.Application.G6BoundaryRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, the fixed function recovery sequence and its dominator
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
variable {w : ℕ → E → ℝ} {φ : ℕ → ℕ} {M : ℝ}

/-- The affine remainder is measured on the actual overlap. -/
def defect (D : Set E) (u : E → ℝ) (g : E → E) (r : ℝ) (z : E) :=
  (both D (r • z)).indicator (fun x => quotient D u r z x - ⟪z,g x⟫)

theorem defect_mem (hd : IsOpen D) (hu : Square u) (hg : MemLp g 2 volume) (r : ℝ) (z : E) :
    MemLp (defect D u g r z) 2 volume :=
  ((quotient_mem hu hd.measurableSet _ _).sub (hg.const_inner (𝕜:=ℝ) z)).indicator
    (open_both hd _).measurableSet.nullMeasurableSet

theorem defect_sq (hd : IsOpen D) (hr : 0 < r) (u : E → ℝ) (g : E → E) (z : E) :
    (∫ x, defect D u g r z x ^ 2) = mismatch D u g (r • z) / r^2 := by
  rw [mismatch,← integral_div,← integral_indicator (open_both hd _).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ both D (r • z)
  · unfold defect
    rw [indicator_of_mem hx,indicator_of_mem hx,quotient,increment,
      ite_eq_left (show x ∈ D ∧ x+r • z ∈ D from hx),remSq,real_inner_smul_left]
    field_simp
  simp [defect,hx]

omit [IsProbabilityMeasure μ] in
theorem Region.quotient_bound (h : Region D μ ρ a b) (hu : Square u)
    (hc : ∀ k, shift D u k ≤ c * ‖k‖^2) (hr : 0 < r) (z : E) :
    slice D ρ u r z ≤ b^2 * c * ‖z‖^2 := by
  have hi := (quotient_mem hu h.domain.measurableSet r z).integrable_sq
  refine le_trans (b:=b^2*(∫ x, quotient D u r z x^2)) ?_ ?_
  · rw [← integral_const_mul]
    exact integral_mono (h.lens_int hi _) (hi.const_mul _)
      (fun x => mul_le_mul_of_nonneg_right (h.lens_bounds _ _).2 (sq_nonneg _))
  simp only [quotient,div_pow,integral_div]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (sq_pos_of_pos hr)).mpr ?_) (sq_nonneg _)
  refine (hc _).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  ring

omit [IsProbabilityMeasure μ] in
theorem Region.expand_square (h : Region D μ ρ a b)
    (hu : Square u) (hg : MemLp g 2 volume) (r : ℝ) (z : E) :
    let A := lens D ρ (r • z)
    let p := defect D u g r z
    let d := fun x => ⟪z,g x⟫
    slice D ρ u r z = (∫ x, A x * p x ^ 2) +
      2*(∫ x, (A x*d x)*p x) + ∫ x, d x * (A x*d x) := by
  intro A p d
  have hd : MemLp d 2 volume := hg.const_inner z
  have hm := h.lens_mem hd (r • z)
  have hi : MemLp p 2 volume := defect_mem h.domain hu hg r z
  rw [← integral_const_mul,← integral_add (h.lens_int hi.integrable_sq (r • z))
    ((mul_int hm hi).const_mul 2)]
  have hj : Integrable (fun x => A x * p x ^ 2 + 2 * ((A x*d x)*p x)) volume :=
    (h.lens_int hi.integrable_sq _).add ((mul_int hm hi).const_mul _)
  rw [← integral_add hj (mul_int hd hm)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · by_cases hy : x+r • z ∈ D
    · have hz : x ∈ both D (r • z) := ⟨hx,hy⟩
      simp only [A,p,d,defect,indicator_of_mem hz]
      ring
    simp [A,lens,hy]
  simp [A,lens,hx]

#print axioms defect_mem
#print axioms defect_sq
#print axioms Region.quotient_bound
#print axioms Region.expand_square

end NonLocalLib.Application.G6.Physical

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
variable {w : ℕ → E → ℝ} {φ : ℕ → ℕ} {M : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Region.slice_limit (h : Region D μ ρ a b) (hu : Square u)
    (hg : Gradient D u g) (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) (z : E) :
    Tendsto (fun n => slice D ρ u (ε n) z) atTop (𝓝 (directed D ρ g z)) := by
  let p := fun n => defect D u g (ε n) z
  let d := fun x => ⟪z,g x⟫
  let k := fun n => ε n • z
  let A := fun n => lens D ρ (k n)
  have hd : MemLp d 2 volume := (hg.deriv z).mem
  have hm (n : ℕ) : MemLp (fun x => A n x * d x) 2 volume := h.lens_mem hd _
  have hi (n : ℕ) : MemLp (p n) 2 volume := defect_mem h.domain hu hg.mem _ _
  have hk : Tendsto k atTop (𝓝 0) := by simpa [k] using he.smul_const z
  obtain ⟨V,δ,L,J⟩ := detours h.boundary h.domain h.bounded
  have ht : Tendsto (fun n => ∫ x, p n x ^ 2) atTop (𝓝 0) :=
    (J.quotient_remainder hu hg hp he z).congr fun n => (defect_sq h.domain (hp n) u g z).symm
  have h1 : Tendsto (fun n => ∫ x, A n x * p n x ^ 2) atTop (𝓝 0) := by
    have hw := ht.const_mul (b^2)
    rw [mul_zero] at hw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
      (fun n => integral_nonneg fun _ => mul_nonneg (h.lens_bounds _ _).1 (sq_nonneg _)) ?_
    intro n
    dsimp only
    rw [← integral_const_mul]
    exact integral_mono (h.lens_int (hi n).integrable_sq _) ((hi n).integrable_sq.const_mul _)
      fun _ => mul_le_mul_of_nonneg_right (h.lens_bounds _ _).2 (sq_nonneg _)
  have hb (n : ℕ) : (∫ x, (A n x * d x)^2) ≤ (b^2)^2 * ∫ x, d x^2 := by
    rw [← integral_const_mul]
    refine integral_mono (hm n).integrable_sq (hd.integrable_sq.const_mul _) (fun x => ?_)
    dsimp only
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h.lens_bounds _ _).1 (h.lens_bounds _ _).2 2) (sq_nonneg _)
  have h2 := vanishing_pair (w:=fun n x => A n x * d x) hm hi hb ht
  have h3 := h.lens_test (w:=fun _ => d) hd hk (fun _ => hd)
    (B:=∫ x, d x^2) (fun _ => le_rfl) (fun _ _ => tendsto_const_nhds)
  have hx := (h1.add (h2.const_mul 2)).add h3
  rw [mul_zero,add_zero,zero_add] at hx
  exact hx.congr fun n => (h.expand_square hu hg.mem (ε n) z).symm

omit [IsProbabilityMeasure μ] in
theorem Region.dominating (h : Region D μ ρ a b) (hu : Square u) (hg : Gradient D u g) :
    ∃ C > (0:ℝ), ∀ r > (0:ℝ), ∀ z : E, slice D ρ u r z ≤ C * ‖z‖^2 := by
  obtain ⟨_,_,_,J⟩ := detours h.boundary h.domain h.bounded
  obtain ⟨c,hc,hs⟩ := J.uniform hu hg
  exact ⟨b^2*c,mul_pos (sq_pos_of_pos h.pos) hc,fun _ hr => h.quotient_bound hu hs hr⟩

#print axioms Region.slice_limit
#print axioms Region.dominating

end NonLocalLib.Application.G6.Physical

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
variable {w : ℕ → E → ℝ} {φ : ℕ → ℕ} {M : ℝ}
variable {e : E}

/-- The constant continuum sequence recovers every finite energy.
Dominating the radial integral only uses the stated second moment. -/
theorem Region.recovery (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E)) (he : ‖e‖ = 1)
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hu : MemLp u 2 μ) (hg : Gradient D u g) :
    Tendsto (fun n => eng η μ (finrank ℝ E) 2 (ε n) u) atTop
      (𝓝 (sigma η e * bulk D ρ g)) := by
  let := h.nontrivial
  let v := rep D μ u
  have hv : Square v := h.square hu
  have hw : Gradient D v g := hg.change (h.inside_ae (h.rep_eq hu).symm)
  obtain ⟨C,_,hC⟩ := h.dominating hv hw
  have hs (n : ℕ) := h.slices hp (hε n) (h.from_volume hv).1
  rw [← (h.angular hp hm he hg.mem).2]
  have H : Tendsto (fun n => ∫ z, η ‖z‖ * slice D ρ v (ε n) z) atTop
      (𝓝 (∫ z, η ‖z‖ * directed D ρ g z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => C*(‖z‖^2 * η ‖z‖))
      (fun n => (hs n).1.aestronglyMeasurable) ((kernel_data hp hm).2.const_mul C)
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _) (h.slice_nn _ _ _))]
      exact (mul_le_mul_of_nonneg_left (hC _ (hε n) z) (hp.nonneg _)).trans_eq (by ring)
    exact (h.slice_limit hv hw hε ht z).const_mul _
  exact H.congr fun n => (hs n).2.symm.trans
    (energy_respects _ _ _ _ _ _ (h.rep_eq hu))

theorem Region.continuum (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E)) (he : ‖e‖ = 1) :
    LocalLimit μ η (finrank ℝ E) 2 (limitEnergy D ρ (sigma η e)) := by
  constructor
  · intro ε hε ht u w hu hw hc
    exact h.lower_bound hp hm he hε ht (by simpa using hu)
      (fun n => by simpa using hw n) hc
  intro ε hε ht u hu
  refine ⟨fun _ => u,fun _ => hu,?_,?_⟩
  · simp [error]
  by_cases hg : ∃ g, Gradient D u g
  · obtain ⟨g,hg⟩ := hg
    rw [hg.eval h.domain]
    exact (ENNReal.tendsto_ofReal (h.recovery hp hm he hε ht (by simpa using hu) hg)).limsup_eq.le
  · rw [limitEnergy,dite_eq_right hg]
    exact le_top

#print axioms Region.recovery
#print axioms Region.continuum

end NonLocalLib.Application.G6.Physical
