module

public import NonLocalLib.Kernel.OptimalityStability

/-!
# I5 · distributed source control, illustrative Hilbert model

The publication record supplies only an abstract. The fixed feasible set,
quadratic tracking cost, positive penalty and symmetry assumptions below
are explicit choices for this model. They do not identify a theorem,
equation or discretization from the full article.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.I5

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

-- claim: I5-result-1@1
/-- Publisher abstract only. In a quadratic tracking model with fixed
closed convex controls and positive penalty, prove unique optima and strong
convergence of both optimal sources and states from fixed-source convergence
of symmetric solution operators. This model does not check the paper's
objective, kernel conditions, volume constraints or local-limit theorem. -/
theorem distributedSource {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (S : H →L[ℝ] H) (T : ι → H →L[ℝ] H) (target : H) {μ : ℝ} (hμ : 0 < μ)
    {K : Set H} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (symS : S.IsSymmetric) (symT : ∀ i, (T i).IsSymmetric)
    (fixed : ∀ y, Tendsto (fun i => T i y) l (𝓝 (S y))) :
    (∃! z, z ∈ K ∧ IsMinOn (cost S target μ) K z) ∧
    (∀ i, ∃! w, w ∈ K ∧ IsMinOn (cost (T i) target μ) K w) ∧
    ∀ z, z ∈ K → IsMinOn (cost S target μ) K z →
    ∀ w : ι → H, (∀ i, w i ∈ K ∧ IsMinOn (cost (T i) target μ) K (w i)) →
      Tendsto w l (𝓝 z) ∧ Tendsto (fun i => T i (w i)) l (𝓝 (S z)) := by
  refine ⟨existsUnique_minimum S target μ ne closed cv hμ,
    fun i => existsUnique_minimum (T i) target μ ne closed cv hμ, ?_⟩
  intro z hz localOpt w discrete
  exact source_limit symS symT hμ hz (fun i => (discrete i).1)
    ((minimum_iff S target μ closed cv hμ hz).mp localOpt)
    (fun i => (minimum_iff (T i) target μ closed cv hμ (discrete i).1).mp (discrete i).2)
    fixed

#print axioms distributedSource

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J : E →L[ℝ] H) (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)

omit [CompleteSpace H] in
theorem symmetric (sym : ∀ u v, B u v = B v u) :
    (pivotSolution J B hB).IsSymmetric := by
  let U := (solve B hB).comp (pivotLoad J)
  intro f g
  change ⟪J (U f), g⟫ = ⟪f, J (U g)⟫
  have weak (q : H) (v : E) : B (U q) v = ⟪q, J v⟫ := pivotSolution_apply J B hB _ _
  rw [real_inner_comm, ← weak, ← weak, sym]

variable (W : Submodule ℝ E) [CompleteSpace W]

/-- Discretize the state on a complete conforming trial space. -/
def trial : H →L[ℝ] H := pivotSolution (J.comp W.subtypeL)
  (B.bilinearComp W.subtypeL W.subtypeL) (coerciveOn B hB W)

/-- The pivot-space discrepancy at a fixed load. -/
def error (M c : ℝ) (f : H) : ℝ :=
  ‖J‖ * (M / c * infDist (solve B hB (pivotLoad J f)) (W : Set E))

omit [CompleteSpace H] in
theorem discrepancy {c M : ℝ} (hc : 0 < c) (hM : 0 < M)
    (coercive : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (bounded : ∀ v w, |B v w| ≤ M * ‖v‖ * ‖w‖) (f : H) :
    ‖trial J B hB W f - pivotSolution J B hB f‖ ≤ error J B hB W M c f := by
  change ‖J (galerkin B hB W (pivotLoad J f)) - J (solve B hB (pivotLoad J f))‖ ≤ _
  rw [← map_sub]
  exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (galerkin_bound B hB W _ hc hM coercive bounded) (norm_nonneg _))

-- claim: I5-result-2@1
/-- Publisher abstract only. For the same model, construct the Galerkin
state and derive source and state errors from best approximation at two
fixed loads. This assumes a common admissible control set, a symmetric
coercive form, a bounded observation and a pivot Poincaré estimate.
Continuous or discontinuous elements qualify only if they are conforming
for that energy. No mesh rate or correspondence with the two published
discretizations is claimed. -/
theorem sourceGalerkin (target : H) {K : Set H} (closed : IsClosed K) (cv : Convex ℝ K)
    {μ c M P : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hM : 0 < M) (hP : 0 ≤ P)
    (sym : ∀ u v, B u v = B v u)
    (coercive : ∀ v, c * ‖v‖ ^ 2 ≤ B v v)
    (bounded : ∀ v w, |B v w| ≤ M * ‖v‖ * ‖w‖)
    (poincare : ∀ v, ‖J v‖ ^ 2 ≤ P * B v v)
    {z w : H} (hz : z ∈ K) (hw : w ∈ K)
    (full : IsMinOn (cost (pivotSolution J B hB) target μ) K z)
    (discrete : IsMinOn (cost (trial J B hB W) target μ) K w) :
    let S := pivotSolution J B hB
    let D := error J B hB W M c
    let R := (P * D z + D (S z - target)) / μ
    ‖z - w‖ ≤ R ∧ ‖trial J B hB W w - S z‖ ≤ P * R + D z := by
  let S := pivotSolution J B hB
  let T := trial J B hB W
  let D := error J B hB W M c
  have symT : T.IsSymmetric :=
    symmetric (J.comp W.subtypeL) _ (coerciveOn B hB W) (fun u v => sym u v)
  have normT : ‖T‖ ≤ P :=
    pivotSolution_norm_le (J.comp W.subtypeL) _ (coerciveOn B hB W) hP
      (fun v => poincare v)
  have d (f : H) : ‖T f - S f‖ ≤ D f :=
    discrepancy J B hB W hc hM coercive bounded f
  have pair := variational_error S T (symmetric J B hB sym) symT target hμ z w hz hw
    ((minimum_iff _ _ _ closed cv hμ hz).mp full)
    ((minimum_iff _ _ _ closed cv hμ hw).mp discrete) (d z) (d (S z - target))
  have sharper := div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right normT ((norm_nonneg _).trans (d z)))
    (le_refl (D (S z - target)))) hμ.le
  exact ⟨pair.1.trans sharper, pair.2.trans (add_le_add
    (mul_le_mul normT sharper ((norm_nonneg _).trans pair.1) hP) le_rfl)⟩

#print axioms sourceGalerkin

end NonLocalLib.Application.I5
