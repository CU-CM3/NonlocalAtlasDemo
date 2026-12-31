module

public import NonLocalLib.Application.G6WeakTesting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, the lower bound in a fixed direction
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

omit [IsProbabilityMeasure μ] in
theorem Region.lens_mem (h : Region D μ ρ a b) (hd : MemLp d 2 volume) (k : E) :
    MemLp (fun x => lens D ρ k x * d x) 2 volume := by
  refine (hd.norm.const_mul (b^2)).mono'
    ((h.lens_meas _).aestronglyMeasurable.mul hd.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul,Real.norm_of_nonneg (h.lens_bounds k x).1]
  exact mul_le_mul_of_nonneg_right (h.lens_bounds k x).2 (norm_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem Region.lens_test (h : Region D μ ρ a b) (hd : MemLp d 2 volume)
    {k : ℕ → E} (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ n, MemLp (w n) 2 volume) (hb : ∀ n, (∫ x, w n x^2) ≤ B)
    (he : ∀ f : E → ℝ, MemLp f 2 volume →
        Tendsto (fun n => ∫ x, w n x * f x) atTop (𝓝 (∫ x, d x * f x))) :
    Tendsto (fun n => ∫ x, w n x * (lens D ρ (k n) x * d x)) atTop
      (𝓝 (∫ x, D.indicator ρ x ^ 2 * d x ^ 2)) := by
  let A := fun k x => lens D ρ k x * d x
  have hm (y : E) : MemLp (A y) 2 volume := h.lens_mem hd _
  have ht : Tendsto (fun n => ∫ x, (A (k n) x - A 0 x)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun n => ∫ x, (A (k n) x - A 0 x)^2) atTop (𝓝 (∫ _x : E, (0:ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (b^2)^2 * d x^2)
        (fun n => ((hm (k n)).sub (hm 0)).integrable_sq.aestronglyMeasurable)
        (hd.integrable_sq.const_mul _) (fun n => ?_) ?_
      · filter_upwards with x
        unfold A
        rw [Real.norm_of_nonneg (sq_nonneg _),← sub_mul,mul_pow]
        have h1 := h.lens_bounds (k n) x
        have h2 := h.lens_bounds 0 x
        have hw' : |lens D ρ (k n) x - lens D ρ 0 x| ≤ b^2 :=
          abs_le.mpr ⟨by linarith,by linarith⟩
        exact mul_le_mul_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw' 2) (sq_nonneg _)
      · filter_upwards with x
        have hx : Tendsto (fun n => A (k n) x) atTop (𝓝 (A 0 x)) := by
          simpa only [A,Function.comp_def,lens,add_zero,sq] using
            (((h.lens_limit x).comp hk).mul_const (d x))
        simpa using (hx.sub_const (A 0 x)).pow 2
    simpa using hh
  have hx := vanishing_pair (p:=fun n x => A (k n) x - A 0 x) hw
    (fun n => (hm _).sub (hm _)) hb ht
  have hy := hx.add (he (A 0) (hm _))
  rw [zero_add] at hy
  have ez : (∫ x, d x * A 0 x) = ∫ x, D.indicator ρ x ^ 2 * d x ^ 2 := by
    apply integral_congr_ae
    filter_upwards with x
    simp only [A,lens,add_zero]
    ring
  rw [ez] at hy
  refine hy.congr fun n => ?_
  simp only [mul_sub]
  rw [integral_sub (mul_int (hw n) (hm _)) (mul_int (hw n) (hm 0)),sub_add_cancel]

#print axioms Region.lens_mem
#print axioms Region.lens_test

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
theorem Region.lower_product (h : Region D μ ρ a b) (hd : MemLp d 2 volume)
    {k : ℕ → E} (hk : Tendsto k atTop (𝓝 0))
    (hw : ∀ n, MemLp (w n) 2 volume) (hb : ∀ n, (∫ x, w n x^2) ≤ B)
    (he : ∀ f : E → ℝ, MemLp f 2 volume →
        Tendsto (fun n => ∫ x, w n x * f x) atTop (𝓝 (∫ x, d x * f x)))
    (ht : Tendsto (fun n => ∫ x, lens D ρ (k n) x * w n x ^ 2) atTop (𝓝 M)) :
    (∫ x, D.indicator ρ x ^ 2 * d x ^ 2) ≤ M := by
  have h1 := h.lens_test hd hk hw hb he
  have h2 := h.lens_test (w:=fun _ => d) hd hk (fun _ => hd)
    (B:=∫ x, d x^2) (fun _ => le_rfl) (fun _ _ => tendsto_const_nhds)
  have hl := (h1.const_mul 2).sub h2
  rw [two_mul,add_sub_cancel_right] at hl
  refine le_of_tendsto_of_tendsto hl ht (Eventually.of_forall fun n => ?_)
  have hi := h.lens_mem hd (k n)
  dsimp only
  rw [← integral_const_mul,← integral_sub ((mul_int (hw n) hi).const_mul 2)
    (mul_int hd hi)]
  refine integral_mono (((mul_int (hw n) hi).const_mul 2).sub (mul_int hd hi))
    (h.lens_int (hw n).integrable_sq _) (fun x => ?_)
  have hx := mul_nonneg (h.lens_bounds (k n) x).1 (sq_nonneg (w n x-d x))
  change 2*(w n x * (lens D ρ (k n) x*d x)) - d x*(lens D ρ (k n) x*d x) ≤
    lens D ρ (k n) x * w n x ^ 2
  linarith only [hx]

#print axioms Region.lower_product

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

/-- Strong convergence after selecting zero-extended representatives. -/
structure SequenceOn (D : Set E) (u : E → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ) : Prop where
  target : Square u
  off : ∀ x ∉ D, u x = 0
  finite : ∀ n, Square (w n)
  zero : ∀ n x, x ∉ D → w n x = 0
  strong : Tendsto (fun n => ∫ x, (w n x-u x)^2) atTop (𝓝 0)
  pos : ∀ n, 0 < ε n
  small : Tendsto ε atTop (𝓝 0)

theorem SequenceOn.pick (S : SequenceOn D u w ε) (hφ : Tendsto φ atTop atTop) :
    SequenceOn D u (w ∘ φ) (ε ∘ φ) :=
  ⟨S.target,S.off,fun n => S.finite (φ n),fun n => S.zero (φ n),
    S.strong.comp hφ,fun n => S.pos (φ n),S.small.comp hφ⟩

omit [IsProbabilityMeasure μ] in
theorem Region.sequence (h : Region D μ ρ a b)
    (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hu : MemLp u 2 μ) (hw : ∀ n, MemLp (w n) 2 μ)
    (ht : Tendsto (fun n => error μ 2 (w n) u) atTop (𝓝 0)) :
    SequenceOn D (rep D μ u) (fun n => rep D μ (w n)) ε := by
  refine ⟨h.square hu,fun _ hx => rep_off _ _ hx,fun n => h.square (hw n),
    fun _ _ hx => rep_off _ _ hx,?_,hp,he⟩
  have hs := ht.const_mul a⁻¹
  rw [mul_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => h.error_back (hw n) hu)

omit [IsProbabilityMeasure μ] in
theorem Region.direction_limit (h : Region D μ ρ a b)
    (S : SequenceOn D u w ε) (z : E)
    (hc : Tendsto (fun n => slice D ρ (w n) (ε n) z) atTop (𝓝 M)) :
    ∃ d, DerivIn D u z d ∧ (∫ x, D.indicator ρ x ^ 2 * d x ^ 2) ≤ M := by
  obtain ⟨B,hB⟩ := hc.bddAbove_range
  let q := fun n => quotient D (w n) (ε n) z
  have hm (n : ℕ) : MemLp (q n) 2 volume :=
    quotient_mem (S.finite n) h.domain.measurableSet _ _
  have hb (n : ℕ) : (∫ x, q n x^2) ≤ B / a^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h.lower),mul_comm]
    exact (h.below_slice (S.finite n) (ε n) z).trans (hB (mem_range_self _))
  obtain ⟨φ,d,hφ,hd,ht⟩ := weak_extract hm hb
  have T := S.pick hφ.tendsto_atTop
  refine ⟨d,⟨hd,fun f hf => ?_⟩,?_⟩
  · have hi := hf.pair_limit h.domain h.bounded T.pos T.small T.target T.off
      T.finite T.zero T.strong z
    simp_rw [mul_comm (f _) (d _)]
    exact tendsto_nhds_unique (ht f hf.mem) hi
  · have hk : Tendsto (fun n => ε (φ n) • z) atTop (𝓝 0) := by
      simpa using (S.small.comp hφ.tendsto_atTop).smul_const z
    exact h.lower_product (w:=fun n => q (φ n)) hd hk
      (fun n => hm _) (fun n => hb _) ht (hc.comp hφ.tendsto_atTop)

#print axioms SequenceOn.pick
#print axioms Region.sequence
#print axioms Region.direction_limit

end NonLocalLib.Application.G6.Physical
