module

public import NonLocalLib.Kernel.Boundary
public import NonLocalLib.Kernel.Convergence
public import NonLocalLib.Kernel.Variational
public import NonLocalLib.Kernel.BondForm
public import NonLocalLib.Kernel.BondLimit
public import NonLocalLib.Kernel.ReflectedLoad
public import NonLocalLib.Kernel.NeumannLimit
public import NonLocalLib.Kernel.NeumannInverse
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# N3 · Tao, Tian and Du (2017), variational and mixed-boundary proof steps

The energy space and its embedding are parameters. The comparison results
use the positive sign of the integral operator on the combined domain.
-/

public section

namespace NonLocalLib.Application.N3

open Filter Topology MeasureTheory NonLocalLib.Kernel
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H]

-- claim: N3-p2-2@1
/-- Proposition 2.2, p. 285. In a complete energy space whose inner product
is the form, construct the unique weak solution and prove equality of its
energy norm and the dual load norm. For the paper one still needs to construct
the zero-mean space, prove completeness and represent the compatible load. -/
theorem energySolution [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (energy : ∀ u v, B u v = ⟪u, v⟫)
    (ℓ : StrongDual ℝ H) :
    IsCoercive B ∧ ∃! u, (∀ v, B u v = ℓ v) ∧ ‖u‖ = ‖ℓ‖ := by
  exact Variational.energy_solution B energy ℓ

#print axioms energySolution

-- claim: N3-t3-3@1
/-- Test the weak equation with the solution. A common Poincaré constant c gives
    the same operator bound for each solution map S on the zero-mean Hilbert space.
    Identification with the concrete Neumann inverse and uniformity of c remain open. -/
theorem inverseBound [InnerProductSpace ℝ H] (S : H →L[ℝ] H) (B : H → H → ℝ)
    {c : ℝ} (hc : 0 < c)
    (coercive : ∀ f, c * ‖S f‖ ^ 2 ≤ B (S f) (S f))
    (weak : ∀ f, B (S f) (S f) = inner ℝ f (S f)) :
    ‖S‖ ≤ 1 / c := by
  exact Variational.inverse_bound S B hc coercive weak

#print axioms inverseBound

-- claim: N3-t3-5@1
/-- For every sequence of horizons, compactness and identification of all cluster
    points by the Neumann weak equation imply convergence, by uniqueness.
    Compactness, the zero-mean constraint and passage to the weak equation are inputs. -/
theorem localLimit (u : ℕ → H) (u₀ : H) (B : H → H → ℝ) (F : H → ℝ)
    (compactness : ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∃ v, Tendsto (u ∘ n ∘ m) atTop (𝓝 v))
    (identify : ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ v, Tendsto (u ∘ n) atTop (𝓝 v) →
      ∀ w, B v w = F w)
    (localWeak : ∀ w, B u₀ w = F w)
    (sub : ∀ v w z, B (v - w) z = B v z - B w z)
    (definite : ∀ w, B w w = 0 → w = 0) :
    Tendsto u atTop (𝓝 u₀) := by
  have hc : CompactAlong u Set.univ := by
    intro n hn
    obtain ⟨m, hm, v, hv⟩ := compactness n hn
    exact ⟨m, v, hm, Set.mem_univ _, hv⟩
  refine hc.tendsto_of_unique u₀ (fun v => ∀ w, B v w = F w)
    (fun n hn v _ hv => identify n hn v hv) ?_
  intro v _ hweak
  exact sub_eq_zero.mp (definite _ (by rw [sub, hweak, localWeak, sub_self]))

#print axioms localLimit

-- claim: N3-c3-6@1
/-- Corollary 3.6, pp. 288–289. The energy spaces may vary with the horizon.
Construct each solution operator and transfer fixed-load convergence to
converging corrected loads by one common Poincaré bound. Convergence of
the specific correction in (15), compactness and the bound remain inputs. -/
theorem correctedLoad [InnerProductSpace ℝ H] {E : ℕ → Type*}
    [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, CompleteSpace (E n)] (J : ∀ n, E n →L[ℝ] H)
    (B : ∀ n, E n →L[ℝ] E n →L[ℝ] ℝ) (hB : ∀ n, IsCoercive (B n))
    {C : ℝ} (hC : 0 ≤ C)
    (poincare : ∀ᶠ n in atTop, ∀ v, ‖J n v‖ ^ 2 ≤ C * B n v v)
    (f : ℕ → H) (f₀ u₀ : H)
    (fixed : Tendsto (fun n => Variational.pivotSolution (J n) (B n) (hB n) f₀) atTop (𝓝 u₀))
    (loads : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n => Variational.pivotSolution (J n) (B n) (hB n) (f n)) atTop (𝓝 u₀) := by
  exact tendsto_of_varying_loads (fun n => Variational.pivotSolution (J n) (B n) (hB n))
    (poincare.mono fun n h => Variational.pivotSolution_norm_le (J n) (B n) (hB n) hC h)
    fixed loads

#print axioms correctedLoad

section Reflections

open ReflectedLoad Isotropic Set

local notation "J" => Ioo (0 : ℝ) 1
local notation "L" => Lp ℝ 2 (volume.restrict J)

variable {k f : ℝ → ℝ} {δ : ℕ → ℝ}

-- claim: N3-c3-6@1
/-- Formula (15), p. 286 and Corollary 3.6, pp. 288–289. For a measurable
L² representative, prove that both endpoint corrections preserve the
mean and that the corrected loads converge strongly in L². A symmetric
row bound follows from the normalized second moment, even without a
finite first moment. This step concerns the loads before inversion. -/
theorem reflectedLoads (p : Profile ℝ k) (m : Measurable f)
    (i : MemLp f 2 (volume.restrict J)) (zero : (∫ x in J, f x) = 0)
    (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0)) :
    (∀ n, (∫ x in J, corrected k (δ n) f x) = 0) ∧
    Tendsto (fun n => (ReflectedLoad.mem p (pos n) m i).toLp _) atTop (𝓝 (i.toLp f)) :=
  ⟨fun n => (preserves p (pos n) m i).trans zero, strong p m i pos lim⟩

#print axioms reflectedLoads

-- claim: N3-c3-6@1
/-- Corollary 3.6, pp. 288–289. Apply the abstract varying-space result
to the actual corrected loads (15). The fixed-load limit, realization
of the interval energy in the complete spaces, and a common Poincaré
estimate for those embeddings remain hypotheses of this step. -/
theorem reflectedSolutions (p : Profile ℝ k) (m : Measurable f)
    (i : MemLp f 2 (volume.restrict J)) (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
    [∀ n, CompleteSpace (E n)] (j : ∀ n, E n →L[ℝ] L)
    (B : ∀ n, E n →L[ℝ] E n →L[ℝ] ℝ) (hB : ∀ n, IsCoercive (B n))
    {C : ℝ} (hC : 0 ≤ C)
    (poincare : ∀ᶠ n in atTop, ∀ v, ‖j n v‖ ^ 2 ≤ C * B n v v)
    (u₀ : L) (fixed : Tendsto (fun n => Variational.pivotSolution (j n) (B n) (hB n)
      (i.toLp f)) atTop (𝓝 u₀)) :
    Tendsto (fun n => Variational.pivotSolution (j n) (B n) (hB n)
      ((ReflectedLoad.mem p (pos n) m i).toLp _)) atTop (𝓝 u₀) :=
  correctedLoad j B hB hC poincare _ _ _ fixed (strong p m i pos lim)

#print axioms reflectedSolutions

end Reflections

section Mixed

open NonLocalLib.Kernel.Boundary

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
    {μ : Measure X} {k : X → X → ℝ} {Ω : Set X}

-- claim: N3-l3-7@1
/-- Lemma 3.7, pp. 289–290. Prove the maximum principle by a strict
perturbation for nonnegative weighted integral differences. X includes
the constrained collar. This version needs a compact ambient space with
continuous extensions and a strict subsolution. The endpoint extension and
the quadratic perturbation inequality for the paper's kernel remain open. -/
theorem maximumPrinciple {u b : X → ℝ} (hu : Continuous u) (hb : Continuous b)
    (kernel : ∀ x ∈ Ω, ∀ᵐ y ∂μ, 0 ≤ k x y)
    (rowU : ∀ x ∈ Ω, Row μ k u x) (rowB : ∀ x ∈ Ω, Row μ k b x)
    (subsolution : ∀ x ∈ Ω, diffusion μ k u x ≤ 0)
    (strict : ∀ x ∈ Ω, diffusion μ k b x < 0) :
    ∀ x ∈ Ω, u x ≤ sSup (u '' Ωᶜ) := by
  have bu : BddAbove (u '' Ωᶜ) :=
    (isCompact_univ.bddAbove_image hu.continuousOn).mono (Set.image_mono (Set.subset_univ _))
  have bb : BddAbove (b '' Ωᶜ) :=
    (isCompact_univ.bddAbove_image hb.continuousOn).mono (Set.image_mono (Set.subset_univ _))
  intro x _
  exact maximum_of_strict_barrier hu hb kernel rowU rowB subsolution strict
    (fun z hz => le_csSup bu ⟨z, hz, rfl⟩) (fun z hz => le_csSup bb ⟨z, hz, rfl⟩) x

#print axioms maximumPrinciple

-- claim: N3-l3-9@1
/-- Lemma 3.9, p. 290. Apply the proved maximum principle to both signs of
the error. K bounds the residual ratio and D bounds Φ on the collar. The
compact continuous-extension assumptions of the preceding step still apply.
Constructing the specific barrier and bounding the ratio are separate tasks. -/
theorem barrierRatio {e Φ G : X → ℝ} {K D : ℝ}
    (he : Continuous e) (hΦ : Continuous Φ) (hK : 0 ≤ K)
    (kernel : ∀ x ∈ Ω, ∀ᵐ y ∂μ, 0 ≤ k x y)
    (rowE : ∀ x ∈ Ω, Row μ k e x) (rowΦ : ∀ x ∈ Ω, Row μ k Φ x)
    (positive : ∀ x ∈ Ω, 0 < G x) (strong : ∀ x ∈ Ω, G x ≤ -diffusion μ k Φ x)
    (nonneg : ∀ x ∈ Ω, 0 ≤ Φ x)
    (ratio : ∀ x ∈ Ω, |diffusion μ k e x| / G x ≤ K)
    (collarE : ∀ x ∉ Ω, e x = 0) (collarΦ : ∀ x ∉ Ω, Φ x ≤ D) :
    ∀ x ∈ Ω, |e x| ≤ K * D := by
  apply residual_bound he hΦ hK kernel rowE rowΦ _ nonneg _ collarE collarΦ
  · intro x hx
    exact neg_pos.mp ((positive x hx).trans_le (strong x hx))
  · intro x hx
    exact ((div_le_iff₀ (positive x hx)).mp (ratio x hx)).trans
      (mul_le_mul_of_nonneg_left (strong x hx) hK)

#print axioms barrierRatio

-- claim: N3-t3-10@1
/-- Theorem 3.10, p. 291. Apply the integral maximum principle to both
signs using Φ with strictly negative diffusion. A compact continuous
extension, integrable rows and a scaled residual estimate are required.
On [0,1+δ] the free set must include the left endpoint and the row
inequalities there. No assertion is made about the expansion in Lemma 3.8. -/
theorem barrierBound {e Φ : X → ℝ} {δ A D : ℝ}
    (he : Continuous e) (hΦ : Continuous Φ) (hA : 0 ≤ A)
    (kernel : ∀ x ∈ Ω, ∀ᵐ y ∂μ, 0 ≤ k x y)
    (rowE : ∀ x ∈ Ω, Row μ k e x) (rowΦ : ∀ x ∈ Ω, Row μ k Φ x)
    (strict : ∀ x ∈ Ω, diffusion μ k Φ x < 0)
    (nonneg : ∀ x ∈ Ω, 0 ≤ Φ x)
    (residual : ∀ x ∈ Ω, |diffusion μ k e x| ≤ (A * δ^2) * -diffusion μ k Φ x)
    (collarE : ∀ x ∉ Ω, e x = 0) (collarΦ : ∀ x ∉ Ω, Φ x ≤ D) :
    ∀ x ∈ Ω, |e x| ≤ (A*D) * δ^2 := by
  intro x hx
  rw [mul_right_comm A D]
  apply barrierRatio (G := fun y => -diffusion μ k Φ y) he hΦ
    (mul_nonneg hA (sq_nonneg δ)) kernel rowE rowΦ (fun z h => neg_pos.mpr (strict z h))
    (fun _ _ => le_rfl) nonneg _ collarE collarΦ x hx
  exact fun z h => (div_le_iff₀ (neg_pos.mpr (strict z h))).mpr (residual z h)

#print axioms barrierBound

end Mixed

-- claim: N3-t3-11@1
/-- Formula (31). Subtracting the load correction cancels the affine Taylor term.
    Requires a finite first moment. The left-end remainder and the global error are open. -/
theorem fluxCancellation (ρ r : ℝ → ℝ) (x a δ : ℝ)
    (hm : IntegrableOn (fun y => ρ y * (y - x)) (Set.Ioo (-δ) 0))
    (hr : IntegrableOn r (Set.Ioo (-δ) 0)) :
    (∫ y in Set.Ioo (-δ) 0, (2 * a * ρ y * (y - x) + r y)) -
      2 * a * (∫ y in Set.Ioo (-δ) 0, ρ y * (y - x)) =
    ∫ y in Set.Ioo (-δ) 0, r y := by
  simp_rw [mul_assoc (2 * a)]
  exact Boundary.flux_cancellation (2 * a) hm.integrable hr.integrable

#print axioms fluxCancellation

section MeanZero

open Set BondScale Isotropic

local notation "J" => Ioo (0 : ℝ) 1
variable {k : ℝ → ℝ}

-- claim: N3-l3-2@1
/-- Lemma 3.2, p. 286. Prove a uniform Poincaré estimate for the
normalized scaled profile of §3.1 on the mean-zero interval. Functions
are represented by zero extensions only for L² bookkeeping. Both
endpoints in the energy stay inside the interval. This proof does
not cover arbitrary concentrating sequences outside the scaled family. -/
theorem meanPoincare (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 1 < C ∧ ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ u : ℝ → ℝ,
      Square u → (∀ x ∉ J, u x = 0) → (∫ x in J, u x) = 0 → FiniteEnergy J u k δ →
        (∫ x in J, u x ^ 2) ≤ C * form J J u k δ := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, large, estimate⟩ := mean_poincare core
  refine ⟨C, large, fun δ hδ u hu outside zero finite => ?_⟩
  rw [← energy_eq_form measurableSet_Ioo hu core p.measurable hδ.1 finite,
    ← mass_on measurableSet_Ioo outside]
  exact estimate δ hδ u hu outside zero finite

#print axioms meanPoincare

-- claim: N3-l3-4@1
/-- Lemma 3.4, p. 287. Under a common finite energy bound, prove
relative compactness in L² and that each cluster point retains zero
mean and has an L² weak derivative on (0,1). The finite bound is
stronger than the literal comparison with infinity in the display.
The proof works with the normalized scaled family. It does not
claim zero trace for Neumann data or treat all concentrating kernels. -/
theorem meanCompact (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (w : ℕ → ℝ → ℝ) (hw : ∀ n, Square (w n)) (outside : ∀ n x, x ∉ J → w n x = 0)
    (zero : ∀ n, (∫ x in J, w n x) = 0) (finite : ∀ n, FiniteEnergy J (w n) k (δ n))
    {M : ℝ} (bound : ∀ n, form J J (w n) k (δ n) ≤ M) :
    IsCompact (closure (range (fun n => (hw n).asLp))) ∧
      ∀ g, MapClusterPt g atTop (fun n => (hw n).asLp) →
        FirstOrder J g ∧ (∫ x in J, g x) = 0 ∧ ∀ᵐ x ∂volume, x ∉ J → g x = 0 := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, hC, control⟩ := meanPoincare p mono
  have mass_bound : ∀ᶠ n in atTop, mass (w n) ≤ C * M := by
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [mass_on measurableSet_Ioo (outside n)]
    exact (control _ ⟨pos n, hn.le⟩ _ (hw n) (outside n) (zero n) (finite n)).trans
      (mul_le_mul_of_nonneg_left (bound n) (zero_lt_one.trans hC).le)
  have upper (n : ℕ) : energy J (w n) k (δ n) ≤ M := by
    rw [energy_eq_form measurableSet_Ioo (hw n) core p.measurable (pos n) (finite n)]
    exact bound n
  obtain ⟨compact, limits⟩ := compact_first regular_interval isOpen_Ioo (convex_Ioo _ _)
    core pos lim hw outside finite mass_bound upper
  refine ⟨compact, fun g cluster => ?_⟩
  obtain ⟨regular, out⟩ := limits g cluster
  obtain ⟨ψ, _, converges⟩ := cluster.tendsto_subseq
  exact ⟨regular, limit_mean (w := w ∘ ψ) (fun n => hw (ψ n)) converges
    measurableSet_Ioo measure_Ioo_lt_top.ne (fun n => zero (ψ n)), out⟩

#print axioms meanCompact

end MeanZero

section Physical

open Neumann BondScale Set Isotropic

local notation "J" => Ioo (0 : ℝ) 1

variable {k f u₀ : ℝ → ℝ} {δ : ℕ → ℝ} {w F : ℕ → ℝ → ℝ}

-- claim: N3-t3-5@1
/-- Theorem 3.5, pp. 287–288. For solutions of the actual two-point
equations with both variables in (0,1), prove strong L² convergence,
also allowing strongly convergent loads. Self-testing supplies the
uniform energy bound, Lemma 3.4 supplies compactness and Neumann
probes identify every cluster point. The solutions are inputs. The
local weak space uses constants plus primitives of L² functions.
Horizon sequences are in (0,1], sufficient at zero. -/
theorem intervalLimit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (sol : ∀ n, Solution k (δ n) (F n) (w n)) (target : LocalSolution f u₀)
    (i : ∀ n, MemLp (F n) 2 (volume.restrict J)) (i₀ : MemLp f 2 (volume.restrict J))
    (loads : Tendsto (fun n => (i n).toLp _) atTop (𝓝 (i₀.toLp f))) :
    Tendsto (fun n => (sol n).square.asLp) atTop (𝓝 target.square.asLp) := by
  obtain ⟨C, large, estimate⟩ := meanPoincare p mono
  have uniform (n : ℕ) : Controls k (δ n) C :=
    fun u a => estimate _ (pos n) u a.square a.outside a.zero a.finite
  obtain ⟨M, upper⟩ := uniform_energy sol i i₀ loads (zero_lt_one.trans large) uniform
  have compact := (meanCompact p mono δ (fun n => (pos n).1) lim w (fun n => (sol n).square)
    (fun n => (sol n).outside) (fun n => (sol n).zero) (fun n => (sol n).finite) upper).1
  exact Neumann.convergence p pos lim sol target i i₀ loads compact

#print axioms intervalLimit

-- claim: N3-t3-5@1
/-- Theorem 3.5, pp. 287–288. For every compatible fixed L² load,
construct the unique local weak solution by integration and prove
convergence of any corresponding nonlocal weak solutions. Equality
and convergence are in L² of the zero extensions. Existence of the
nonlocal solutions is separate from this implication. -/
theorem fixedInterval (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (i : MemLp f 2 (volume.restrict J)) (zero : (∫ x in J, f x) = 0)
    (sol : ∀ n, Solution k (δ n) f (w n)) :
    (∀ v, ∀ a : LocalSolution f v, a.square.asLp = (local_solution i zero).square.asLp) ∧
    Tendsto (fun n => (sol n).square.asLp) atTop (𝓝 (local_solution i zero).square.asLp) :=
  ⟨fun _ a => a.unique (local_solution i zero), intervalLimit p mono pos lim
    (F := fun _ => f) sol (local_solution i zero) (fun _ => i) i tendsto_const_nhds⟩

#print axioms fixedInterval

-- claim: N3-c3-6@1
/-- Corollary 3.6, pp. 288–289. Apply the physical convergence theorem
to (16) with the single-integral reflected load (15), proving strong
convergence to the same explicit local solution as for the unmodified
load. No stability or fixed-load convergence is assumed. We use a
measurable representative and given weak solutions on the open unit interval. -/
theorem correctedInterval (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (m : Measurable f) (i : MemLp f 2 (volume.restrict J)) (zero : (∫ x in J, f x) = 0)
    (sol : ∀ n, Solution k (δ n) (ReflectedLoad.corrected k (δ n) f) (w n)) :
    Tendsto (fun n => (sol n).square.asLp) atTop (𝓝 (local_solution i zero).square.asLp) :=
  intervalLimit p mono pos lim sol (local_solution i zero)
    (fun n => ReflectedLoad.mem p (pos n).1 m i) i
    (reflectedLoads p m i zero (fun n => (pos n).1) lim).2

#print axioms correctedInterval

-- claim: N3-p2-2@1
/-- Proposition 2.2, p. 285. At every positive horizon, construct a
complete graph space for the mean-zero interval form and prove
coercivity, existence, uniqueness up to null sets and the exact
energy dual norm as the least test bound. All L² data are allowed
because the tests are mean-zero. This is the interval specialization,
not the general assertion for arbitrary closed complements. -/
theorem intervalWellPosed (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    {h : ℝ} (hh : 0 < h) (i : MemLp f 2 (volume.restrict J)) :
    IsCoercive (BondGraph.operator (BondGraph.space J J True measure_Ioo_lt_top.ne k h)) ∧
    ∃ u, Solution k h f u ∧ (∀ v, Solution k h f v → v =ᵐ[volume] u) ∧
      IsLeast {B : ℝ | 0 ≤ B ∧ ∀ v, Trial k h v →
        |∫ x in J, f x * v x| ≤ B * Real.sqrt (form J J v k h)}
        (Real.sqrt (form J J u k h)) := by
  obtain ⟨C, pos, pc⟩ := fixed_control p mono hh
  obtain ⟨u, a, unique⟩ := unique_solution p hh pos.le pc i
  exact ⟨BondGraph.operator_coercive _ pos.le
    (BondGraph.control measurableSet_Ioo measurableSet_Ioo p hh (controls_graph pc)),
    u, a, unique, a.dual_norm p hh⟩

#print axioms intervalWellPosed

-- claim: N3-t3-3@1
/-- Theorem 3.3, p. 287. Construct continuous linear inverses for the
two-point equations and bound their operator norms independently of
the horizon in (0,1]. The domain and range are precisely mean-zero
L² classes supported on the unit interval, using zero extension.
The input profile is the normalized scaled family of Section 3.1. -/
theorem intervalInverse (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h ∈ Ioc (0 : ℝ) 1, ∃ A : compatible →L[ℝ] compatible, ‖A‖ ≤ C ∧
      ∀ f : compatible, (∃ u, Solution k h f.val u ∧ ⇑(A f).val =ᵐ[volume] u) ∧
        ∀ u, Solution k h f.val u → ⇑(A f).val =ᵐ[volume] u := by
  obtain ⟨C, large, estimate⟩ := meanPoincare p mono
  have pos := zero_lt_one.trans large
  refine ⟨C, pos, fun h hh => compatible_inverse p hh.1 pos.le ?_⟩
  exact fun u a => estimate h hh u a.square a.outside a.zero a.finite

#print axioms intervalInverse

-- claim: N3-c3-6@1
/-- Corollary 3.6, pp. 288–289. For every compatible L² load and
shrinking positive horizons at most one, construct the original and
corrected weak solutions. Both converge strongly to the same explicit
local solution. Formula (15) is independent of the representative.
The setting is the scaled profile on the open unit interval with
the local Sobolev space described by primitives of L² derivatives. -/
theorem solveBoth (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (i : MemLp f 2 (volume.restrict J)) (zero : (∫ x in J, f x) = 0) :
    ∃ v w : ℕ → ℝ → ℝ, ∃ a : ∀ n, Solution k (δ n) f (v n),
      ∃ b : ∀ n, Solution k (δ n) (ReflectedLoad.corrected k (δ n) f) (w n),
        (∀ n, (∫ x in J, ReflectedLoad.corrected k (δ n) f x) = 0) ∧
        Tendsto (fun n => (a n).square.asLp) atTop (𝓝 (local_solution i zero).square.asLp) ∧
        Tendsto (fun n => (b n).square.asLp) atTop (𝓝 (local_solution i zero).square.asLp) := by
  obtain ⟨j, preserved, loads⟩ := corrected_sequence p i zero (fun n => (pos n).1) lim
  choose v hv using fun n => (intervalWellPosed p mono (pos n).1 i).2
  choose w hw using fun n => (intervalWellPosed p mono (pos n).1 (j n)).2
  have a (n) := (hv n).1
  have b (n) := (hw n).1
  exact ⟨v, w, a, b, preserved, (fixedInterval p mono pos lim i zero a).2,
    intervalLimit p mono pos lim b (local_solution i zero) j i loads⟩

#print axioms solveBoth

end Physical

end NonLocalLib.Application.N3
