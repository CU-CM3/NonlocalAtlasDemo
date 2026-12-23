module

public import Applications.N5Repair
public import NonlocalKernel.DirichletSolve
import Mathlib.Tactic.Ring

/-!
# N5 · A conditional scalar refinement theorem

Independent model of the mechanism in the indexed Remark 2, CMAME
343 (2019), p. 156, DOI 10.1016/j.cma.2018.08.016. The journal text
was not rehashed. Separate comparison with arXiv:1801.04488v1 (2018),
PDF p. 9, Remarks 1 and 2, provides the scaling δ^(-(d+1)).

Quantitative moment stability controls consistency. A different
assumption, a bounded strict barrier for a monotone scalar operator,
transfers consistency to a solution error. Neither assumption is
inferred from the point count or from unisolvency.
-/

@[expose] public section
noncomputable section
namespace Applications.N5Compatibility
open MeasureTheory Metric Filter Topology NonlocalKernel.Quadrature
  NonlocalKernel.DiscreteComparison Applications.N5Repair

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ] [DecidableEq E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {δ α A L W C R : ℝ} {n : ℕ} {u f : E → ℝ}

def rates (δ : ℝ) (K : E → E → ℝ) (z : E → κ → E)
    (w : E → κ → ℝ) (x : E) (j : κ) : ℝ :=
  δ ^ (-(Module.finrank ℝ E : ℝ)-1) * (w x j * K x (z x j))

def continuum (μ : Measure E) (δ : ℝ) (K : E → E → ℝ) (u : E → ℝ) (x : E) : ℝ :=
  δ ^ (-(Module.finrank ℝ E : ℝ)-1) *
    ∫ y in ball x δ, K x y * (u x - u y) ∂μ

def budget (μ : Measure E) (δ α A L W : ℝ) (n : ℕ) : ℝ :=
  (μ.real (ball 0 1) + W) * (A * L) * δ ^ ((n:ℝ)-α)

/-- Data and additional hypotheses for a single mesh. The unknown
region and the positions of the quadrature nodes may vary with δ. -/
structure Mesh (ι κ : Type*) [Fintype ι] [Fintype κ] (μ : Measure E)
    (δ α A L W C R : ℝ) (n : ℕ) (u f : E → ℝ) where
  free : Finset E
  active : free.Nonempty
  z : E → κ → E
  w : E → κ → ℝ
  K : E → E → ℝ
  fits : ∀ x ∈ free, Fit ι μ x δ α A L n (K x) (fun y => u x - u y) (z x) (w x)
  stable : ∀ x hx, (fits x hx).Stable W
  consistency : ∀ x ∈ free, |continuum μ δ K u x - f x| ≤ R
  positive : ∀ x ∈ free, ∀ j, 0 ≤ rates δ K z w x j
  barrier : E → ℝ
  strict : ∀ x ∈ free, 0 < barrier x
  bounded : ∀ x ∈ free, barrier x ≤ C
  barrierRow : ∀ x ∈ free, 1 ≤ restricted free (rates δ K z w) z 0 barrier x

variable (S : Mesh ι κ μ δ α A L W C R n u f)

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The discrete solution is constructed by the finite-dimensional
comparison argument. Existence is not an input to the limit theorem. -/
theorem Mesh.solvable :
    ∃! v, Solves S.free (rates δ S.K S.z S.w) S.z 0 f u v :=
  dirichlet (fun _ _ => (hasSum_fintype _).summable) S.positive S.strict
    (fun x hx => zero_lt_one.trans_le (S.barrierRow x hx))
    f u (fun _ _ => (hasSum_fintype _).summable)

def Mesh.solution : E → ℝ := S.solvable.exists.choose

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Mesh.equation (x : E) (hx : x ∈ S.free) :
    op (rates δ S.K S.z S.w) S.z 0 S.solution x = f x :=
  (S.solvable.exists.choose_spec.1 x hx).2

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Mesh.exterior (x : E) (hx : x ∉ S.free) : S.solution x = u x :=
  S.solvable.exists.choose_spec.2 x hx

def Mesh.discrete (v : E → ℝ) (x : E) : ℝ :=
  op (rates δ S.K S.z S.w) S.z 0 v x

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Mesh.discrete_eq (v : E → ℝ) (x : E) :
    S.discrete v x = δ ^ (-(Module.finrank ℝ E : ℝ)-1) *
      eval Finset.univ (S.w x) (fun j => S.K x (S.z x j) * (v x - v (S.z x j))) := by
  simp only [discrete, op, Pi.zero_apply, zero_mul, zero_add, tsum_fintype,
    eval, Finset.mul_sum, jump, rates, mul_assoc]

theorem Mesh.operator_error (x : E) (hx : x ∈ S.free) :
    |S.discrete u x - continuum μ δ S.K u x| ≤ budget μ δ α A L W n := by
  rw [S.discrete_eq, abs_sub_comm]
  exact (S.fits x hx).scaled (S.stable x hx)

theorem Mesh.solution_error (x : E) (hx : x ∈ S.free) :
    |S.solution x - u x| ≤ C * (budget μ δ α A L W n + R) := by
  have hr (y) (hy : y ∈ S.free) :
      |op (rates δ S.K S.z S.w) S.z 0 (fun q => S.solution q - u q) y| ≤
        budget μ δ α A L W n + R := by
    rw [op_sub ((hasSum_fintype _).summable) ((hasSum_fintype _).summable), S.equation y hy, abs_sub_comm]
    exact (abs_sub_le _ (continuum μ δ S.K u y) _).trans
      (add_le_add (S.operator_error y hy) (S.consistency y hy))
  have hn := (abs_nonneg _).trans (hr x hx)
  exact errorBound (fun _ _ => (hasSum_fintype _).summable) S.positive hn
    S.strict S.bounded S.barrierRow (fun y hy => sub_eq_zero.mpr (S.exterior y hy)) hr x hx

def Mesh.peak (e : E → ℝ) : ℝ := S.free.sup' S.active (fun x => |e x|)

omit [μ.IsAddHaarMeasure] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Mesh.peak_nonneg (e : E → ℝ) : 0 ≤ S.peak e := by
  obtain ⟨x, hx⟩ := S.active
  exact (abs_nonneg (e x)).trans (Finset.le_sup' (fun y => |e y|) hx)

-- claim: N5-R2@1
/-- Conditional scalar model of the indexed refinement argument. For a
fixed finite node count, δ = Mh and n > α, the maximum sampled operator
error and maximum solution error both tend to zero. The discrete solution
exists uniquely by comparison. Besides a converging
continuum residual, this requires the explicit Taylor and kernel bounds,
scaled moment stability, nonnegative jump rates, matching exterior values
and a uniformly bounded strict barrier. Quasi-uniformity alone is not
shown to supply these conditions. The vector peridynamic system remains
open. The journal extraction was used without a new file hash. -/
theorem compatible {M : ℝ} (hM : 0 < M) {h r : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (hr : Tendsto r atTop (𝓝 0))
    (hn : α < n)
    (T : ∀ k, Mesh ι κ μ (M * h k) α A L W C (r k) n u f) :
    Tendsto (fun k => (T k).peak (fun x => (T k).discrete u x -
      continuum μ (M*h k) (T k).K u x)) atTop (𝓝 0) ∧
    Tendsto (fun k => (T k).peak (fun x => (T k).solution x - u x)) atTop (𝓝 0) := by
  have hb : Tendsto (fun k => budget μ (M*h k) α A L W n) atTop (𝓝 0) := by
    have he := hh.rpow_const (Or.inr (sub_nonneg.mpr hn.le))
    rw [Real.zero_rpow (sub_pos.mpr hn).ne'] at he
    have hhpos (k) : 0 < h k := by
      obtain ⟨x, hx⟩ := (T k).active
      exact pos_of_mul_pos_right ((T k).fits x hx).remainder.radius hM.le
    simpa [budget, Real.mul_rpow hM.le (hhpos _).le, mul_assoc] using
      he.const_mul (((μ.real (ball 0 1) + W) * (A * L)) * M ^ ((n:ℝ)-α))
  have hs : Tendsto (fun k => C * (budget μ (M*h k) α A L W n + r k)) atTop (𝓝 0) := by
    simpa using (hb.add hr).const_mul C
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun k => (T k).peak_nonneg _) (fun k => Finset.sup'_le _ _ ((T k).operator_error)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun k => (T k).peak_nonneg _) (fun k => Finset.sup'_le _ _ ((T k).solution_error))⟩

#print axioms Mesh.solvable
#print axioms Mesh.operator_error
#print axioms Mesh.solution_error
#print axioms compatible

end Applications.N5Compatibility
