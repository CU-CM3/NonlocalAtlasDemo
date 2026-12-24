module

public import NonLocalLib.Kernel.SecondOrder
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# P10 · Bounded families of abstract evolutions

The abstract problems in §2 are considered on spaces of vector-valued
Lp functions. The operator norm, initial values and forcing functions
have common bounds. The index need not be discrete.
-/

@[expose] public section

open NonLocalLib.Kernel NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace NonLocalLib.Application.P10

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Field {d : ℕ} (k : ℕ) (p : ℝ≥0∞) (Ω : Set (V d)) := Lp (V k) p (volume.restrict Ω)

variable {ι : Type*} {d k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set (V d)}
    {A : ι → Field k p Ω →L[ℝ] Field k p Ω} {x y : ι → Field k p Ω}
    {b : ι → ℝ → Field k p Ω} {T L B M : ℝ}

-- claim: P10-t2-1@1
/-- Theorem 2.1, (2.4), p. 1428. For a uniformly bounded family of
operators on vector Lp and continuous loads, construct the unique
solution on the time interval, prove Duhamel's formula and bound both
the state and derivative uniformly. Includes the Banach endpoints.
The operators and load bounds are data. No homogenization claim is made. -/
theorem firstOrder (ha : ∀ i, ‖A i‖ ≤ L) (hx : ∀ i, ‖x i‖ ≤ M)
    (hb : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hf : ∀ i, ∀ t ∈ Icc 0 T, ‖b i t‖ ≤ B) :
    ∃ C : ℝ, ∀ i, ∃ u : ℝ → Field k p Ω,
      Solves (A i) (b i) (x i) T u ∧
      (∀ w, Solves (A i) (b i) (x i) T w → EqOn w u (Icc 0 T)) ∧
      ContinuousOn (fun t => A i (u t) + b i t) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u t = prop (A i) t (x i) +
          (∫ s in (0 : ℝ)..t, prop (A i) (t-s) (b i s)) ∧
        ‖u t‖ + ‖A i (u t) + b i t‖ ≤ C := by
  let Q := Real.exp (L * T) * (M + T * B)
  refine ⟨Q + (L * Q + B), fun i => ?_⟩
  let u := response (A i) (b i) (x i)
  have hu : Solves (A i) (b i) (x i) T u := response_solves _ (hb i) _
  have hc : ContinuousOn u (Icc 0 T) := fun t ht => (hu.2 t ht).continuousWithinAt
  refine ⟨u, hu, fun _ hw => hw.eq_response (hb i),
    ((A i).continuous.comp_continuousOn hc).add (hb i), fun t ht => ⟨duhamel _ (hb i) _ ht, ?_⟩⟩
  have hq : ‖u t‖ ≤ Q := response_bound (ha i) (hb i) (hx i) (hf i) ht
  exact add_le_add hq ((norm_add_le _ _).trans (add_le_add
    (((A i).le_of_opNorm_le (ha i) _).trans
      (mul_le_mul_of_nonneg_left hq ((norm_nonneg _).trans (ha i)))) (hf i t ht)))

#print axioms firstOrder

-- claim: P10-t2-2@1
/-- Theorem 2.2, (2.3) and (2.5), pp. 1428–1429. Construct the unique
second-order trajectory, bound the block operator and all derivatives
through order two uniformly, and give the displacement formula with
the two position blocks of the exponential. Identifying these blocks
termwise with the printed series and treating the multiscale limit
are outside this result. -/
theorem secondOrder (ha : ∀ i, ‖A i‖ ≤ L) (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M)
    (hb : ∀ i, ContinuousOn (b i) (Icc 0 T))
    (hf : ∀ i, ∀ t ∈ Icc 0 T, ‖b i t‖ ≤ B) :
    ∃ C : ℝ, ∀ i, ‖block (A i)‖ ≤ max 1 L ∧
      ∃ u v : ℝ → Field k p Ω, System (A i) 0 (b i) (x i) (y i) T u v ∧
      (∀ z w, System (A i) 0 (b i) (x i) (y i) T z w →
        EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
      ContinuousOn (fun t => A i (u t) + b i t) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T,
        u t = cosine (A i) t (x i) + sine (A i) t (y i) +
          (∫ s in (0 : ℝ)..t, sine (A i) (t-s) (b i s)) ∧
        ‖u t‖ + ‖v t‖ + ‖A i (u t) + b i t‖ ≤ C := by
  let Q := Real.exp (max 1 L * T) * (M + T * B)
  refine ⟨Q + Q + (L * Q + B), fun i => ⟨block_norm (ha i), ?_⟩⟩
  have hz : ContinuousOn (0 : ℝ → Field k p Ω) (Icc 0 T) := continuousOn_const
  have h := trajectory_system (A i) hz (hb i) (x i) (y i)
  refine ⟨_, _, h, fun _ _ h' => h'.unique h hz (hb i),
    ((A i).continuous.comp_continuousOn h.continuous_position).add (hb i),
    fun t ht => ⟨h.displacement (hb i) ht, ?_⟩⟩
  have h0 (s : ℝ) (hs : s ∈ Icc 0 T) : ‖(0 : ℝ → Field k p Ω) s‖ ≤ B := by
    simpa using (norm_nonneg _).trans (hf i s hs)
  have hq := h.bound hz (hb i) (ha i) (hx i) (hy i) h0 (hf i) ht
  obtain ⟨hu, hv⟩ := max_le_iff.mp hq
  exact add_le_add (add_le_add hu hv) ((norm_add_le _ _).trans (add_le_add
    (((A i).le_of_opNorm_le (ha i) _).trans
      (mul_le_mul_of_nonneg_left hu ((norm_nonneg _).trans (ha i)))) (hf i t ht)))

#print axioms secondOrder

end NonLocalLib.Application.P10
