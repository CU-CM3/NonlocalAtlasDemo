module

public import NonLocalLib.Application.E6Strong
public import NonLocalLib.Kernel.ContractiveExtension
import Mathlib.Tactic.Linarith

/-!
# E6 · Taking limits of bounded-data problems

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1, pp. 4–7,
17, 27 and 31. The two appearances of L¹ are the normed space and
its concrete integral on representatives.
-/

public section
namespace NonLocalLib.Application.E6Approx
open MeasureTheory Filter Set Topology NonLocalLib.Kernel.OrderGap NonLocalLib.Application.E6

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- claim: E6-t2-1@1
/-- Construct the unique uniform-in-time L¹ limit of approximate
trajectories from convergence of initial approximations and the
pairwise contraction estimates. This construction requires no prior
limiting path. The weak equation and uniqueness outside this
approximation class remain to be proved. -/
theorem uniform_path {F : ℕ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (hf : Tendsto F atTop (𝓝 f)) (U : ℕ → ℝ → Lp ℝ 1 μ)
    (hc : ∀ n, ContinuousOn (U n) (Ici 0))
    (start : ∀ n, U n 0 = F n)
    (contraction : ∀ n k, ∀ t ≥ 0, dist (U n t) (U k t) ≤ dist (F n) (F k)) :
    ∃ u : ℝ → Lp ℝ 1 μ, u 0 = f ∧ ContinuousOn u (Ici 0) ∧
      TendstoUniformlyOn U u atTop (Ici 0) ∧
      (∀ n, ∀ t ≥ 0, dist (U n t) (u t) ≤ dist (F n) f) ∧
      ∀ v, TendstoUniformlyOn U v atTop (Ici 0) → EqOn u v (Ici 0) := by
  have ex (t : ℝ) : ∃ y, 0 ≤ t → Tendsto (fun n => U n t) atTop (𝓝 y) := by
    by_cases ht : 0 ≤ t
    · have h : CauchySeq (fun n => U n t) := by
        refine Metric.cauchySeq_iff.mpr ?_
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hf.cauchySeq ε hε
        exact ⟨N, fun n hn k hk => lt_of_le_of_lt (contraction n k t ht) (hN n hn k hk)⟩
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h
      exact ⟨y, fun _ => hy⟩
    exact ⟨0, fun h => (ht h).elim⟩
  choose u hu using ex
  have bound (n : ℕ) (t : ℝ) (ht : 0 ≤ t) : dist (U n t) (u t) ≤ dist (F n) f :=
    le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hu t ht))
      (tendsto_const_nhds.dist hf) (Eventually.of_forall fun k => contraction n k t ht)
  have unif : TendstoUniformlyOn U u atTop (Ici 0) := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn
    intro t ht
    rw [dist_comm]
    exact lt_of_le_of_lt (bound n t ht) hn
  refine ⟨u, ?_, unif.continuousOn (Eventually.of_forall hc).frequently, unif, bound, ?_⟩
  · exact tendsto_nhds_unique (hu 0 le_rfl) (by simpa only [start] using hf)
  · intro v hv t ht
    exact tendsto_nhds_unique (hu _ ht) (hv.tendsto_at ht)

#print axioms uniform_path

theorem mass_limit {U : ℕ → X → ℝ} {u : X → ℝ} (h : Approximates μ U u) :
    Tendsto (fun n => ∫ x, U n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tends
    (fun _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [← integral_sub (h.sequence n) h.finite]
  simpa only [distance, Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := μ) (fun x => U n x - u x)

-- claim: E6-t2-2@1
/-- Part (ii), approximation in the mass argument on p. 31.
Transfer conservation for bounded approximants to a limit at any
fixed time, without requiring finite volume or a common integrable
majorant. Strong L¹ convergence of the data and profiles and the
cutoff calculation for the approximants remain inputs. -/
theorem transfer_mass {U F : ℕ → X → ℝ} {u f : X → ℝ}
    (hu : Approximates μ U u) (hf : Approximates μ F f)
    (mass : ∀ n, (∫ x, U n x ∂μ) = ∫ x, F n x ∂μ) :
    (∫ x, u x ∂μ) = ∫ x, f x ∂μ :=
  tendsto_nhds_unique (mass_limit hu) ((mass_limit hf).congr (fun n => (mass n).symm))

#print axioms transfer_mass

-- claim: E6-t2-3@1
/-- Uniqueness in the strong class from sign tests on positive slabs
with left endpoints approaching the initial datum in L¹. The
construction, smoothing and justification of the sign tests for a
strong solution are separate. -/
theorem strong_unique [SFinite μ] {T m : ℝ} (hm : 0 < m)
    {s : ℕ → ℝ} (hs : ∀ n, 0 < s n ∧ s n ≤ T)
    {u v : ℝ → X → ℝ} {f : X → ℝ}
    (hu : Approximates μ (fun n => u (s n)) f)
    (hv : Approximates μ (fun n => v (s n)) f)
    (iu : Integrable (u T) μ) (iv : Integrable (v T) μ)
    (h : ∀ n, Tested μ m (s n) T u v)
    (k : ∀ n, Tested μ m (s n) T v u) : u T =ᵐ[μ] v T := by
  apply NonLocalLib.Kernel.OrderGap.unique iu iv hu.finite
  · exact ge_of_tendsto (limit hu hv) (Eventually.of_forall
      fun n => (h n).decrease hm (hs n).2)
  · exact ge_of_tendsto (limit hv hu) (Eventually.of_forall
      fun n => (k n).decrease hm (hs n).2)

#print axioms strong_unique

-- claim: E6-t8-3@1
/-- Initial trace step on p. 27. Once a positive-time limit u is
obtained, bound it against each continuous bounded-data path using
only pairwise contraction, then let time approach zero. No uniform
modulus of continuity for the approximations is required. This does
not establish positive-time energy regularity or the strong derivative. -/
theorem initial_trace {U : ℕ → ℝ → Lp ℝ 1 μ} {u : ℝ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (hf : Tendsto (fun n => U n 0) atTop (𝓝 f))
    (hc : ∀ n, ContinuousWithinAt (U n) (Ioi 0) 0)
    (hl : ∀ t > 0, Tendsto (fun n => U n t) atTop (𝓝 (u t)))
    (h : ∀ n k, ∀ t > 0, dist (U n t) (U k t) ≤ dist (U n 0) (U k 0)) :
    Tendsto u (𝓝[>] 0) (𝓝 f) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 3 := by linarith
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hf _ hp).exists
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (hc k) _ hp] with t ht ht'
  have bound : dist (u t) (U k t) ≤ dist f (U k 0) :=
    le_of_tendsto_of_tendsto ((hl t ht).dist tendsto_const_nhds)
      (hf.dist tendsto_const_nhds) (Eventually.of_forall fun n => h n k t ht)
  rw [dist_comm f] at bound
  linarith [dist_triangle (u t) (U k t) f, dist_triangle (U k t) (U k 0) f]

#print axioms initial_trace

end NonLocalLib.Application.E6Approx
