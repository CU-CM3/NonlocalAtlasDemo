module

public import NonLocalLib.Kernel.SourceInverse
public import NonLocalLib.Kernel.SourceTest
public import NonLocalLib.Kernel.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability and identification of volume-constrained Galerkin limits

The approximating test is arbitrary. Its physical energy distance to
the smooth test alone bounds the residual, by the uniform embedding and
Galerkin orthogonality. Taking limits only requires this distance to
vanish and compactness of the states. No rate or horizon-to-mesh ratio
is stipulated.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Topology Laplacian
open scoped Classical ContDiff RealInnerProductSpace

namespace NonLocalLib.Kernel.SourceForm

open BondScale BondGraph Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u v y : E → ℝ} {k : ℝ → ℝ} {δ C a c : ℝ} {finite : volume Ω ≠ ⊤}

local notation "X" => Lp ℝ 2 (volume : Measure E)

theorem field_squared (s : MeasurableSet Ω) (x : space univ Ω False finite k δ) :
    ‖sourceField s finite k δ x‖ ^ 2 = sourceOperator s finite k δ x x :=
  (real_inner_self_eq_norm_sq _).symm

theorem embedded (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (pos : 0 ≤ C) (est : Estimate Ω k δ C) (x : space univ Ω False finite k δ) :
    ‖observe _ x‖ ≤ Real.sqrt C * ‖sourceField s finite k δ x‖ := by
  have b := control s p h est x
  rw [← field_squared] at b
  have r := Real.sqrt_le_sqrt b
  rwa [Real.sqrt_mul pos, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at r

theorem subtract (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ)
    (hv : Trial Ω k δ v) (hy : Trial Ω k δ y)
    {b t : space univ Ω False finite k δ}
    (eq : ⇑(observe _ b) =ᵐ[volume] v) (et : ⇑(observe _ t) =ᵐ[volume] y) :
    ‖sourceField s finite k δ (b - t)‖ =
      Real.sqrt (ballForm Ω (fun x => v x - y x) k δ) := by
  have diff : ⇑(observe _ (b - t)) =ᵐ[volume] (fun x => v x - y x) := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (observe _ b) (observe _ t), eq, et] with x sub hb ht
    rw [sub, Pi.sub_apply, hb, ht]
  have adm : Admissible univ Ω False k δ (fun x => v x - y x) := by
    refine ⟨hv.square.sub hy.square, fun x hx => ?_, False.elim, ?_⟩
    · rw [hv.outside x hx, hy.outside x hx, sub_zero]
    · apply (finite_iff_gradient MeasurableSet.univ p h (hv.square.sub hy.square)).mpr
      exact (Lp.memLp (field _ (b - t))).ae_eq (field_eq (b - t) diff)
  rw [← diagonal, ← source_apply s p h adm adm diff diff, ← field_squared,
    Real.sqrt_sq (norm_nonneg _)]

variable {W : Submodule ℝ (space univ Ω False finite k δ)} {f : Lp ℝ 2 (volume : Measure E)}

theorem Discrete.residual (sol : Discrete W f u) (core : Core k a c)
    (s : MeasurableSet Ω) (p : Profile E k) (h : 0 < δ) (pos : 0 ≤ C)
    (est : Estimate Ω k δ C) (hv : Trial Ω k δ v) (hy : Trial Ω k δ y)
    (member : Represents W y) :
    |sourceBilinear Ω k δ u v - ∫ x in Ω, f x * v x| ≤
      2 * (‖f‖ * Real.sqrt C) * Real.sqrt (ballForm Ω (fun x => v x - y x) k δ) := by
  obtain ⟨x, hx⟩ := sol.member
  obtain ⟨t, ht⟩ := member
  have au := (trial_iff core s p h).mp sol.toTrial
  have av := (trial_iff core s p h).mp hv
  obtain ⟨b, hb⟩ := of_admissible MeasurableSet.univ p h finite av
  let J := observe (space univ Ω False finite k δ)
  let F := sourceField s finite k δ
  let B := sourceOperator s finite k δ
  have weak (z : W) : B x.val z.val = ⟪f, J z.val⟫ := by
    obtain ⟨w, hw, hz⟩ := to_admissible MeasurableSet.univ s p h z.val
    unfold B J
    rw [source_apply s p h au hw hx hz, observation_eq s f hw hz]
    exact sol.weak w ((trial_iff core s p h).mpr hw) ⟨z, hz⟩
  have load (z : space univ Ω False finite k δ) :
      |⟪f, J z⟫| ≤ ‖f‖ * Real.sqrt C * ‖F z‖ := by
    rw [← Real.norm_eq_abs, mul_assoc]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (embedded s p h pos est z) (norm_nonneg _))
  have state : ‖F x.val‖ ≤ ‖f‖ * Real.sqrt C := by
    by_cases z : F x.val = 0
    · rw [z, norm_zero]
      positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr z)
    rw [← sq, show ‖F x.val‖ ^ 2 = B x.val x.val from field_squared s x.val, weak x]
    exact (le_abs_self _).trans (load x.val)
  have orth : B x.val b - ⟪f, J b⟫ = B x.val (b - t.val) - ⟪f, J (b - t.val)⟫ := by
    rw [map_sub, map_sub, inner_sub_right, weak t]
    ring
  rw [← source_apply s p h au av hx hb, ← observation_eq s f av hb, orth,
    ← subtract s p h hv hy hb ht]
  apply (abs_sub _ _).trans
  have bound : |B x.val (b - t.val)| ≤ ‖f‖ * Real.sqrt C * ‖F (b - t.val)‖ := by
    change |⟪F x.val, F (b - t.val)⟫| ≤ _
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right state (norm_nonneg _))
  exact (add_le_add bound (load (b - t.val))).trans_eq (by unfold F; ring)

/-- Weak Dirichlet equation in the zero-extension class. Equality of this
class with H¹₀(Ω) is a separate boundary regularity question. -/
structure Poisson (Ω : Set E) (f g : X) : Prop where
  derivative : FirstOrder univ g
  outside : ∀ᵐ x ∂volume, x ∉ Ω → g x = 0
  tests : ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
    (∫ x in Ω, g x * (-(Δ v) x)) = ∫ x in Ω, f x * v x

variable {r : ℕ → ℝ} {w : ℕ → E → ℝ}

/-- Approximation in the physical energy on the chosen path. -/
def Approximates (U : ∀ n, Submodule ℝ (space univ Ω False finite k (r n))) : Prop :=
  ∀ v : E → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Ω →
    ∃ y : ℕ → E → ℝ, (∀ n, Trial Ω k (r n) (y n)) ∧ (∀ n, Represents (U n) (y n)) ∧
      Tendsto (fun n => ballForm Ω (fun x => v x - y n x) k (r n)) atTop (𝓝 0)

theorem cluster_poisson (core : Core k a c) (o : IsOpen Ω)
    (bounded : Bornology.IsBounded Ω) (p : Profile E k)
    (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (hC : 0 ≤ C) (est : ∀ n, Estimate Ω k (r n) C)
    {U : ∀ n, Submodule ℝ (space univ Ω False finite k (r n))}
    (approx : Approximates U) (sol : ∀ n, Discrete (U n) f (w n))
    (admissible : ∀ g, MapClusterPt g atTop (fun n => (sol n).square.asLp) →
      FirstOrder univ g ∧ ∀ᵐ x ∂volume, x ∉ Ω → g x = 0)
    (g : X) (hg : MapClusterPt g atTop (fun n => (sol n).square.asLp)) :
    Poisson Ω f g := by
  obtain ⟨d, out⟩ := admissible g hg
  refine ⟨d, out, fun v smooth compact inside => ?_⟩
  obtain ⟨M, b⟩ := Horizon.bounds smooth compact
  obtain ⟨y, hy, member, close⟩ := approx v smooth compact inside
  have equation : Tendsto (fun n => sourceBilinear Ω k (r n) (w n) v) atTop
      (𝓝 (∫ x in Ω, f x * v x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp_rw [Real.norm_eq_abs]
    apply squeeze_zero (fun _ => abs_nonneg _) (fun n =>
      (sol n).residual core o.measurableSet p (pos n) hC (est n)
        (smooth_trial o.measurableSet p b (pos n) compact inside) (hy n) (member n))
    simpa only [Real.sqrt_zero, mul_zero] using close.sqrt.const_mul (2 * (‖f‖ * Real.sqrt C))
  obtain ⟨ψ, hψ, conv⟩ := hg.tendsto_subseq
  have tr (n : ℕ) : Trial Ω k ((r ∘ ψ) n) ((w ∘ ψ) n) := (sol (ψ n)).toTrial
  exact tendsto_nhds_unique
    (test_limit core o bounded p smooth compact inside (fun n => pos (ψ n))
      (lim.comp hψ.tendsto_atTop) tr conv)
    (equation.comp hψ.tendsto_atTop)

end NonLocalLib.Kernel.SourceForm
