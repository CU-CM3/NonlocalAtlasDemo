module

public import NonLocalLib.Application.I6
public import NonLocalLib.Kernel.EnergyTrace
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.ProjectedControl

/-!
# I6 · Truncation, Galerkin states and piecewise constant controls

For the truncated problem E denotes the energy space, with the
normalized form as inner product when using the trace adjoint.
The set of controls is a pointwise box in L².
-/

public section

namespace NonLocalLib.Application.I6Discrete

open MeasureTheory NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace X] {ν : Measure X}

local notation "H" => Lp ℝ 2 ν

-- claim: I6-t4-5@1
/-- Theorem 4.5, p. 11. For variable L² lower and upper bounds, prove
that the pointwise admissible set has the properties needed for the
unique optimum and its state-adjoint characterization. The symmetric
coercive truncated form and bounded trace must be supplied. -/
theorem truncated (J : E →L[ℝ] H) (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B)
    (symm : ∀ u v, B u v = B v u) (target : H) {μ : ℝ} (hμ : 0 < μ)
    {lo hi : H} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x) :
    let K := boxOf ν lo hi
    let U := (solve B hB).comp (pivotLoad J)
    let P := fun q => U (J (U q) - target)
    (∀ q v, B (U q) v = ⟪q, J v⟫) ∧
    (∀ q v, B (P q) v = ⟪J (U q) - target, J v⟫) ∧
    (∃! q, q ∈ K ∧ IsMinOn (cost (J.comp U) target μ) K q) ∧
    ∀ q ∈ K, IsMinOn (cost (J.comp U) target μ) K q ↔
      ∀ w ∈ K, 0 ≤ ⟪μ • q + J (P q), w - q⟫ :=
  I6.extendedControl J B hB symm target hμ (boxOf_nonempty hab)
    (boxOf_closed ν lo hi) (boxOf_convex ν lo hi)

#print axioms truncated

variable {V : Submodule ℝ E}

-- claim: I6-t5-3@1
/-- Theorem 5.3, (5.8)–(5.9), p. 14. Use the Galerkin error as a
dual load after taking the trace. Primal and dual best approximation
bounds A and B give the product AB for the truncated trace, with the
truncation tail added for the original trace. The graded interpolation
and decay estimates giving the paper's mesh powers are still inputs. -/
theorem traceAccuracy (J : E →L[ℝ] H) (x : H) {u v : E} (gal : Galerkin V u v)
    {A B τ : ℝ} (hB : 0 ≤ B) (primal : ∃ z ∈ V, ‖u - z‖ ≤ A)
    (dual : ∀ y, ∃ t ∈ V, ‖J.adjoint y - t‖ ≤ B * ‖y‖) (tail : ‖x - J u‖ ≤ τ) :
    ‖J u - J v‖ ≤ A * B ∧ ‖x - J v‖ ≤ τ + A * B := by
  have h := Galerkin.trace_error J gal hB primal dual
  exact ⟨h, (norm_sub_le_norm_sub_add_norm_sub x (J u) (J v)).trans (add_le_add tail h)⟩

#print axioms traceAccuracy

variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]

-- claim: I6-t5-8@1
/-- Theorem 5.8, p. 15. Construct the Galerkin states by projecting
the adjoint trace in the energy norm. Deduce the weak equations,
symmetry of the discrete response, unique control and optimality
criterion for the original variable pointwise bounds. Realization of
the energy space and trace on the graded cylinder is external. -/
theorem semidiscrete (J : E →L[ℝ] H) (target : H) {μ : ℝ} (hμ : 0 < μ)
    {lo hi : H} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x) :
    let K := boxOf ν lo hi
    let U := extension J V
    let P := fun q => U (J (U q) - target)
    (∀ q, U q ∈ V ∧ P q ∈ V) ∧
    (∀ q, ∀ v ∈ V, ⟪U q, v⟫ = ⟪q, J v⟫) ∧
    (∀ q, ∀ v ∈ V, ⟪P q, v⟫ = ⟪J (U q) - target, J v⟫) ∧
    (∃! q, q ∈ K ∧ IsMinOn (cost (J.comp U) target μ) K q) ∧
    ∀ q ∈ K, IsMinOn (cost (J.comp U) target μ) K q ↔
      ∀ w ∈ K, 0 ≤ ⟪μ • q + J (P q), w - q⟫ :=
  ⟨fun _ => ⟨extension_mem J V _, extension_mem J V _⟩, fun _ => extension_weak J _,
    fun _ => extension_weak J _, I6.fractionalControl _ (extension_symmetric J V)
      target hμ (boxOf_nonempty hab) (boxOf_closed ν lo hi) (boxOf_convex ν lo hi)⟩

#print axioms semidiscrete

set_option maxHeartbeats 1600000

variable {a b μ : ℝ}

-- claim: I6-t5-15@1
/-- Theorem 5.15, (5.20)–(5.24), p. 18. Test against cell indicators
to establish admissibility of the mean projection for admissible
inputs. This gives a nonempty closed convex discrete control set and
the full state-adjoint characterization and unique minimizer. The
trial spaces, trace and cellwise representation are inputs. -/
theorem fullyDiscrete {ι : Type*} [Countable ι] [IsFiniteMeasure ν]
    {A : ι → Set X} {W : Submodule ℝ (Lp ℝ 2 ν)} [W.HasOrthogonalProjection]
    (J : E →L[ℝ] H) (target : H) (hμ : 0 < μ)
    (hab : a ≤ b) (cells : Cells ν A W) (closed : IsClosed (W : Set H)) :
    let K := box ν a b ∩ (W : Set H)
    let U := extension J V
    let P := fun q => U (J (U q) - target)
    (∀ q ∈ box ν a b, W.starProjection q ∈ K) ∧
    (∀ q, U q ∈ V ∧ P q ∈ V) ∧
    (∀ q, ∀ v ∈ V, ⟪U q, v⟫ = ⟪q, J v⟫) ∧
    (∀ q, ∀ v ∈ V, ⟪P q, v⟫ = ⟪J (U q) - target, J v⟫) ∧
    (∃! q, q ∈ K ∧ IsMinOn (cost (J.comp U) target μ) K q) ∧
    ∀ q ∈ K, IsMinOn (cost (J.comp U) target μ) K q ↔
      ∀ w ∈ K, 0 ≤ ⟪μ • q + J (P q), w - q⟫ := by
  obtain ⟨u, hu⟩ := box_nonempty (μ := ν) hab
  have ne : (box ν a b ∩ (W : Set H)).Nonempty :=
    ⟨_, cells.project hu, W.starProjection_apply_mem _⟩
  exact ⟨fun _ h => ⟨cells.project h, W.starProjection_apply_mem _⟩,
    fun _ => ⟨extension_mem J V _, extension_mem J V _⟩, fun _ => extension_weak J _,
    fun _ => extension_weak J _, I6.fractionalControl _ (extension_symmetric J V)
      target hμ ne ((box_closed ν a b).inter closed) ((box_convex ν a b).inter W.convex)⟩

#print axioms fullyDiscrete

-- claim: I6-t5-16@1
/-- Theorem 5.16, pp. 19–20. Starting from the two minimizers, prove
the two bounds by testing with the admissible mean projection. The
energy best approximation bounds for state and adjoint and the two
control-space approximations must be at most R. The trace norms L
and M for L² and the stronger trace space should be mesh independent.
The paper's regularity and interpolation estimates giving R in
(5.28)–(5.29) on graded cylinders remain external. -/
theorem controlAndTrace {ι : Type*} [Countable ι] [IsFiniteMeasure ν]
    {A : ι → Set X} {W : Submodule ℝ (Lp ℝ 2 ν)} [W.HasOrthogonalProjection]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (J : E →L[ℝ] H) (F : E →L[ℝ] G) (target : H) (hμ : 0 < μ)
    (cells : Cells ν A W) (closed : IsClosed (W : Set H)) {z w : H}
    (hz : z ∈ box ν a b) (hw : w ∈ box ν a b ∩ (W : Set H))
    (first : IsMinOn (cost (J.comp J.adjoint) target μ) (box ν a b) z)
    (second : IsMinOn (cost (J.comp (extension J V)) target μ)
      (box ν a b ∩ (W : Set H)) w)
    {L M R : ℝ} (trace : ‖J‖ ≤ L) (strong : ‖F‖ ≤ M)
    (trial : ∃ d ∈ W, ‖z - d‖ ≤ R)
    (grad : ∃ d ∈ W, ‖J (J.adjoint (J (J.adjoint z) - target)) + μ • z - d‖ ≤ R)
    (state : ∃ d ∈ V, ‖J.adjoint z - d‖ ≤ R)
    (adj : ∃ d ∈ V, ‖J.adjoint (J (J.adjoint z) - target) - d‖ ≤ R) :
    let D := costFactor μ (L * L) * max 1 L
    ‖w - z‖ ≤ D * R ∧
    ‖F (extension J V w) - F (J.adjoint z)‖ ≤ M * ((L * D + 1) * R) := by
  let U := extension J V
  let S := J.comp J.adjoint
  let T := J.comp U
  let u := S z
  let p := S (u - target)
  have symS : S.IsSymmetric := by
    intro x y
    change ⟪J (J.adjoint x), y⟫ = ⟪x, J (J.adjoint y)⟫
    rw [← J.adjoint_inner_right, J.adjoint_inner_left]
  have symT : T.IsSymmetric := extension_symmetric J V
  have projected_mem : W.starProjection z ∈ box ν a b ∩ (W : Set H) :=
    ⟨cells.project hz, W.starProjection_apply_mem z⟩
  have f := ((I6.fractionalControl S symS target hμ ⟨z, hz⟩
    (box_closed ν a b) (box_convex ν a b)).2 z hz).mp first w hw.1
  have g := ((I6.fractionalControl T symT target hμ ⟨w, hw⟩
    ((box_closed ν a b).inter closed) ((box_convex ν a b).inter W.convex)).2 w hw).mp
      second _ projected_mem
  rw [add_comm] at f g
  obtain ⟨d, hd, t⟩ := trial
  obtain ⟨e, he, k⟩ := grad
  have hr := (norm_nonneg _).trans t
  have hR : R ≤ max 1 L * R := le_mul_of_one_le_left hr (le_max_left _ _)
  have pos := (norm_nonneg _).trans trace
  have best {q : H} (approx : ∃ d ∈ V, ‖J.adjoint q - d‖ ≤ R) :
      ‖U q - J.adjoint q‖ ≤ R := by
    obtain ⟨x, hx, h⟩ := approx
    rw [norm_sub_rev]
    exact ((projected V (J.adjoint q)).best hx).trans h
  have weak {q : H} (approx : ∃ d ∈ V, ‖J.adjoint q - d‖ ≤ R) :
      ‖T q - S q‖ ≤ max 1 L * R := by
    change ‖J (U q) - J (J.adjoint q)‖ ≤ _
    rw [← map_sub]
    exact (J.le_opNorm _).trans (mul_le_mul (trace.trans (le_max_right _ _))
      (best approx) (norm_nonneg _) (pos.trans (le_max_right _ _)))
  have uniform : ‖U‖ ≤ L := by
    calc
      ‖U‖ ≤ ‖V.starProjection‖ * ‖J.adjoint‖ := V.starProjection.opNorm_comp_le _
      _ ≤ 1 * ‖J.adjoint‖ := mul_le_mul_of_nonneg_right V.starProjection_norm_le (norm_nonneg _)
      _ ≤ L := by rw [one_mul, LinearIsometryEquiv.norm_map]; exact trace
  have bound : ‖T‖ ≤ L * L :=
    (J.opNorm_comp_le _).trans (mul_le_mul trace uniform (norm_nonneg _) pos)
  have ctrl := projected_rate (p := p) (z := z) T symT hμ hw.2 0 target u f
    (by rw [zero_add]; exact g) bound
    (by rw [norm_sub_rev]; exact ((projected W z).best hd).trans (t.trans hR))
    (((projected W (p + μ • z)).best he).trans (k.trans hR))
    (by rw [zero_add]; exact weak state) (weak adj)
  rw [← mul_assoc] at ctrl
  have energy := state_rate (z := z) U (J.adjoint z) 0 uniform
    (R := R) (by rw [zero_add]; exact best state) ctrl
  rw [zero_add] at energy
  refine ⟨ctrl, ?_⟩
  rw [← map_sub]
  exact (F.le_opNorm _).trans (mul_le_mul strong energy (norm_nonneg _)
    ((norm_nonneg _).trans strong))

#print axioms controlAndTrace

end NonLocalLib.Application.I6Discrete
