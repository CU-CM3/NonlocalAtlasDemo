module

public import NonLocalLib.Application.G6CloudSampling
public import NonLocalLib.Application.G6MomentConstant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, the lower bound including the infinite branch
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
variable {e : E}

omit [IsProbabilityMeasure μ] in
theorem Region.angular_joint (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E)) (hg : MemLp g 2 volume) :
    Integrable (Function.uncurry (fun z x : E => η ‖z‖ * ((D.indicator ρ x)^2 * ⟪z,g x⟫^2)))
      ((vol).prod vol) := by
  let := h.nontrivial
  have hi := (kernel_data (E:=E) hp hm).2
  have hj := h.rho_int ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg)
  have hz : AEStronglyMeasurable (fun z : E × E => ⟪z.1,g z.2⟫) ((vol).prod vol) :=
    measurable_fst.aestronglyMeasurable.inner hg.aestronglyMeasurable.comp_snd
  refine (hi.mul_prod hj).mono' ?_ ?_
  · have hq : Measurable (fun p : E × E => η ‖p.1‖) := hp.decreasing.measurable.comp measurable_fst.norm
    simp only [sq]
    exact hq.aestronglyMeasurable.mul
      ((h.cut.comp measurable_snd).aestronglyMeasurable.mul
        (h.cut.comp measurable_snd).aestronglyMeasurable |>.mul (hz.mul hz))
  · filter_upwards with p
    change ‖η ‖p.1‖ * ((D.indicator ρ p.2)^2 * ⟪p.1,g p.2⟫^2)‖ ≤
      ‖p.1‖^2 * η ‖p.1‖ * ((D.indicator ρ p.2)^2 * ‖g p.2‖^2)
    rw [Real.norm_of_nonneg (mul_nonneg (hp.nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p.1 (g p.2)) 2
    rw [sq_abs,mul_pow] at ht
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
      (hp.nonneg _)).trans_eq (by ring)

omit [IsProbabilityMeasure μ] in
theorem Region.angular (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E)) (he : ‖e‖ = 1) (hg : MemLp g 2 volume) :
    Integrable (fun z => η ‖z‖ * directed D ρ g z) volume ∧
      (∫ z, η ‖z‖ * directed D ρ g z) = sigma η e * bulk D ρ g := by
  have hi := h.angular_joint hp hm hg
  unfold directed
  simp_rw [← integral_const_mul]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi,bulk,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ z, η ‖z‖ * (D.indicator ρ x ^ 2 * ⟪z,g x⟫ ^ 2)) =
    sigma η e * (D.indicator ρ x ^ 2 * ‖g x‖ ^ 2)
  simp_rw [mul_left_comm (η _) (D.indicator ρ x ^ 2)]
  rw [integral_const_mul,← show sigma η (g x) = ∫ z, η ‖z‖ * ⟪z,g x⟫^2 from rfl,
    isotropic_coefficient η he]
  ring

theorem Region.floor_bulk (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E)) (he : ‖e‖ = 1)
    {w : ℕ → E → ℝ} (S : SequenceOn D u w ε) (hg : Gradient D u g) :
    ENNReal.ofReal (sigma η e * bulk D ρ g) ≤ lowerTotal μ η w ε := by
  obtain ⟨hi,ha⟩ := h.angular hp hm he hg.mem
  have hn : 0 ≤ᵐ[volume] (fun z => η ‖z‖ * directed D ρ g z) :=
    Eventually.of_forall fun _ => mul_nonneg (hp.nonneg _)
      (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← ha,ofReal_integral_eq_lintegral_ofReal hi hn]
  exact (lintegral_mono (h.directional_floor hp S hg)).trans (h.fatou hp S).2

#print axioms Region.angular_joint
#print axioms Region.angular
#print axioms Region.floor_bulk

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

/-- The ρ²-weighted Dirichlet integral with coefficient c on L²(D).
Absence of a square-integrable distributional gradient costs infinity. -/
def limitEnergy (D : Set E) (ρ : E → ℝ) (c : ℝ) (u : E → ℝ) : ℝ≥0∞ :=
  if h : ∃ g, Gradient D u g then ENNReal.ofReal (c * bulk D ρ h.choose) else ⊤

theorem Gradient.change (h : Gradient D u g)
    (he : ∀ᵐ x ∂volume, x ∈ D → u x = v x) : Gradient D v g := by
  refine ⟨h.mem,fun z => ⟨(h.deriv z).mem,fun f hf => ?_⟩⟩
  rw [(h.deriv z).parts f hf]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hD : x ∈ D
  · rw [hx hD]
  simp [diff,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun hs => hD (hf.inside hs))]

omit [IsProbabilityMeasure μ] in
theorem Region.inside_ae (h : Region D μ ρ a b) (he : u =ᵐ[μ] v) :
    ∀ᵐ x ∂volume, x ∈ D → u x = v x := by
  rw [h.law] at he
  have hx := (ae_withDensity_iff (p:=fun x => u x = v x) h.cut.ennreal_ofReal).mp he
  filter_upwards [hx] with x hu hx
  refine hu (ENNReal.ofReal_ne_zero_iff.mpr ?_)
  rw [indicator_of_mem hx]
  exact h.lower.trans_le (h.limits _ hx).1

theorem Gradient.eval (h : Gradient D u g) (hd : IsOpen D) (ρ : E → ℝ) (c : ℝ) :
    limitEnergy D ρ c u = ENNReal.ofReal (c * bulk D ρ g) := by
  have hg : ∃ g, Gradient D u g := ⟨_,h⟩
  rw [limitEnergy,dite_eq_left hg]
  have he : bulk D ρ hg.choose = bulk D ρ g := by
    apply integral_congr_ae
    filter_upwards [Gradient.same hd hg.choose_spec h] with x hx
    by_cases hD : x ∈ D
    · rw [hx hD]
    simp [hD]
  rw [he]

/-- The lower bound on the original L² classes. A finite liminf itself
forces the Sobolev regularity used on the left. -/
theorem Region.lower_bound (h : Region D μ ρ a b) (hp : Profile η)
    (hm : moment η (finrank ℝ E)) (he : ‖e‖ = 1)
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hu : MemLp u 2 μ) (hw : ∀ n, MemLp (w n) 2 μ)
    (hc : Tendsto (fun n => error μ 2 (w n) u) atTop (𝓝 0)) :
    limitEnergy D ρ (sigma η e) u ≤ lowerTotal μ η w ε := by
  let W := fun n => rep D μ (w n)
  have heq : lowerTotal μ η W ε = lowerTotal μ η w ε := by
    have eq (n : ℕ) : eng η μ (finrank ℝ E) 2 (ε n) (W n) =
        eng η μ (finrank ℝ E) 2 (ε n) (w n) :=
      energy_respects _ _ _ _ _ _ (h.rep_eq (hw n))
    unfold lowerTotal
    simp_rw [eq]
  rw [← heq]
  by_cases hh : lowerTotal μ η W ε = ⊤
  · rw [hh]; exact le_top
  have S := h.sequence hε ht hu hw hc
  obtain ⟨g,hg⟩ := h.gradient_of_finite hp S hh
  rw [(hg.change (h.inside_ae (h.rep_eq hu))).eval h.domain]
  exact h.floor_bulk hp hm he S hg

#print axioms Gradient.change
#print axioms Region.inside_ae
#print axioms Gradient.eval
#print axioms Region.lower_bound

end NonLocalLib.Application.G6.Physical
