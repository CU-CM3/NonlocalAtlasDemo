module

public import NonLocalLib.Application.E6ChamberTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# L² convergence under varying strong majorants
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

variable {X : Type*} [MeasurableSpace X] {κ : Measure X}

theorem norm_square (U : Lp ℝ 2 κ) : ‖U‖ ^ 2 = ∫ x, (U x)^2 ∂κ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

/-- A dominated convergence argument with a majorant varying strongly in L². -/
theorem dominated {U V : ℕ → Lp ℝ 2 κ} {F : Lp ℝ 2 κ}
    (hf : Tendsto V atTop (𝓝 F)) (hu : ∀ᵐ x ∂κ, Tendsto (fun n => U n x) atTop (𝓝 0))
    (hb : ∀ n, ∀ᵐ x ∂κ, |U n x| ≤ |V n x|) :
    Tendsto (fun n => ‖U n‖) atTop (𝓝 0) := by
  let G := fun n x => min ((U n x)^2) ((F x)^2)
  have hi : Integrable (fun x => (F x)^2) κ := (Lp.memLp F).integrable_sq
  have hg (n) : AEStronglyMeasurable (G n) κ :=
    (((Lp.stronglyMeasurable (U n)).measurable.pow_const 2).min
      ((Lp.stronglyMeasurable F).measurable.pow_const 2)).aestronglyMeasurable
  have hm n : ∀ᵐ x ∂κ, ‖G n x‖ ≤ F x ^ 2 := Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (show 0 ≤ G n x from le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_right _ _
  have ht : Tendsto (fun n => ∫ x, G n x ∂κ) atTop (𝓝 (∫ _ : X, (0:ℝ) ∂κ)) := by
    apply tendsto_integral_of_dominated_convergence _ hg hi hm
    filter_upwards [hu] with x hx
    have h := (hx.pow 2).min (tendsto_const_nhds (x := (F x)^2))
    rw [show (0:ℝ)^2 = 0 by norm_num,min_eq_left (sq_nonneg (F x))] at h
    exact h
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp hf).pow 2
  have hd := (ht.const_mul 2).add (hh.const_mul 2)
  simp only [integral_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,add_zero] at hd
  have he : Tendsto (fun n => ‖U n‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) hd
    change ‖U n‖^2 ≤ 2 * (∫ x, G n x ∂κ) + 2 * ‖V n - F‖ ^ 2
    have hj := (Lp.memLp (V n - F)).integrable_sq
    have hk := hi.mono' (hg n) (hm n)
    rw [norm_square,norm_square,← integral_const_mul,← integral_const_mul,
      ← integral_add (hk.const_mul _) (hj.const_mul _)]
    apply integral_mono_ae (Lp.memLp _).integrable_sq ((hk.const_mul _).add (hj.const_mul _))
    filter_upwards [hb n,Lp.coeFn_sub (V n) F] with x hx hy
    simp only [Pi.add_apply,hy,Pi.sub_apply]
    unfold G
    rcases min_choice (U n x ^ 2) (F x ^ 2) with h|h <;> rw [h]
    · nlinarith only [sq_nonneg (U n x),sq_nonneg (V n x - F x)]
    · nlinarith only [sq_le_sq.mpr hx,sq_nonneg (V n x - 2 * F x)]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using he.sqrt

end NonLocalLib.Application.E6Cylinder.Trajectories
