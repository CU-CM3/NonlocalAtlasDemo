module

public import NonLocalLib.Application.G6MinMax
public import NonLocalLib.Application.G6SampleCloud
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pullbacks of the two Dirichlet forms and their weighted weak problems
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
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

/-- Ordinary and normalized limiting energies before multiplication by the
kernel constants. Both use the density in the open domain only. -/
def weakForm (D : Set E) (ρ : E → ℝ) (normed : Bool) (u : E → ℝ) :=
  limitEnergy D ρ 1 (if normed then fun x => u x / Real.sqrt (ρ x) else u)

open Neumann

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure μ] [BorelSpace E] in
theorem closed_unscale {U : (E → ℝ) → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (V : ClosedUnit (limitForm μ (fun x => ENNReal.ofReal c * U x))) :
    ClosedUnit (limitForm μ U) := by
  intro z r b hz he ht
  obtain ⟨u,ψ,hψ,hu,hh⟩ := V z (fun n => c*r n) (c*b) hz
    (fun n => by
      rw [ENNReal.ofReal_mul hc.le]
      exact mul_le_mul_of_nonneg_left (he n) bot_le) (ht.const_mul _)
  rw [ENNReal.ofReal_mul hc.le] at hh
  exact ⟨u,ψ,hψ,hu,(ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp hh⟩

section
variable {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)] {r : ℕ → ℝ}
    {S : Sampling μ ν r} {C : Cloud S} {T : Matrices} {s : ℕ → ℝ}
    {F : ℕ → (E → ℝ) → ℝ} {U : (E → ℝ) → ℝ≥0∞} {c : ℝ}

structure Comparison (A : Represents C F T s) (U : (E → ℝ) → ℝ≥0∞) (c : ℝ) : Prop where
  positive : 0 < c
  estimates : SpectralLimit A U c
  gamma : Converges (graphForm S F) (limitForm μ (fun u => ENNReal.ofReal c * U u))
  closed : ClosedUnit (limitForm μ U)

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem comparison (A : Represents C F T s) (hc : 0 < c)
    (L : SampleLimit 2 S F (fun u => ENNReal.ofReal c * U u)) (J : SampleCompact 2 S F) :
    Comparison A U c :=
  ⟨hc,A.scaled L J hc (fun _ => rfl),L.spectrum J,closed_unscale hc (sample_unit L J)⟩

#print axioms closed_unscale
#print axioms comparison
end

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}

/-- Both fixed-space convergence statements and both spectral comparisons.
The values, modes and projections in SpectralLimit refer to variational
levels. No eigenbasis of a continuum operator is postulated here. -/
theorem joint_spectra (h : Region D μ ρ a b) (C : Cloud S)
    (hη : RadialData η (finrank ℝ E)) {e : E} (he : ‖e‖ = 1) :
    let β := mass η (volume : Measure E)
    let σ := sigma η e
    let A := original_pair hη.extend.1 (finrank ℝ E) C
    let B := norm_pair hη.extend.1 C
    let U := weakForm D ρ false
    let W := weakForm D ρ true
    Comparison A U σ ∧ Comparison B W (σ/β) := by
  let := h.nontrivial
  intro β σ A B U W
  have hp := hη.extend.1
  have hm := hη.extend.2
  have hs := coefficients hη he
  have hb := coefficients_pos hp hm he
  have hd := h.continuum hp hm he
  have hc := h.compact hp
  obtain ⟨L,K⟩ := dirichlet hp S hd hc
  obtain ⟨M,J⟩ := normalized_limit hp h.data (kernel_data hp hm).1 h.balls S hd hc
  obtain ⟨hσ,hβ⟩ := extend_constants η e
  rw [hσ] at L
  rw [normalized_energy h.domain ρ hb.1,hσ,hβ] at M
  have H : limitEnergy D ρ σ = (fun u => ENNReal.ofReal σ * U u) :=
    funext fun u => split_energy D ρ hs.2 u
  have I : (fun u => limitEnergy D ρ (σ/β) (fun x => u x / Real.sqrt (ρ x))) =
      (fun u => ENNReal.ofReal (σ/β) * W u) :=
    funext fun _ => split_energy D ρ (div_pos hs.2 hs.1) _
  rw [H] at L
  rw [I] at M
  exact ⟨comparison A hs.2 L K,comparison B (div_pos hs.2 hs.1) M J⟩

#print axioms joint_spectra

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

def argument (ρ : E → ℝ) (m : Bool) (u : E → ℝ) :=
  if m then (fun x => u x / Real.sqrt (ρ x)) else u

def restore (D : Set E) (ρ : E → ℝ) (m : Bool) (u : E → ℝ) (x : E) :=
  if m then Real.sqrt (D.indicator ρ x) * u x else u x

omit [IsProbabilityMeasure μ] in
theorem arg_mem (h : Region D μ ρ a b) (m : Bool) (hu : MemLp u 2 μ) :
    MemLp (argument ρ m u) 2 μ := by
  cases m
  · exact hu
  have hp := Real.sqrt_pos.mpr h.lower
  have hm : AEStronglyMeasurable (fun x => u x / Real.sqrt (ρ x)) μ := by
    refine (hu.aestronglyMeasurable.mul
      (Real.continuous_sqrt.measurable.comp h.cut).inv.aestronglyMeasurable).congr ?_
    filter_upwards [h.concentrated] with x hx
    simp only [Pi.mul_apply,Function.comp_apply,indicator_of_mem hx,Pi.inv_apply,div_eq_mul_inv]
  apply hu.of_le_mul (c:=(Real.sqrt a)⁻¹) hm
  filter_upwards [h.concentrated] with x hx
  have hr := Real.sqrt_le_sqrt (h.limits x hx).1
  rw [norm_div,Real.norm_of_nonneg (hp.le.trans hr),div_eq_inv_mul]
  have he := one_div_le_one_div_of_le hp hr
  simp only [one_div] at he
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem restore_mem (h : Region D μ ρ a b) (m : Bool) (hu : MemLp u 2 μ) :
    MemLp (restore D ρ m u) 2 μ := by
  cases m
  · exact hu
  apply hu.of_le_mul (c:=Real.sqrt b)
    ((Real.continuous_sqrt.measurable.comp h.cut).aestronglyMeasurable.mul hu.aestronglyMeasurable)
  filter_upwards with x
  change ‖Real.sqrt (D.indicator ρ x) * u x‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h.upper x)) (norm_nonneg _)

omit [IsProbabilityMeasure μ] in
theorem restore_inverse (h : Region D μ ρ a b) (m : Bool) (u : E → ℝ) {x : E}
    (hx : x ∈ D) : argument ρ m (restore D ρ m u) x = u x := by
  cases m
  · rfl
  have hp := Real.sqrt_pos.mpr (h.lower.trans_le (h.limits x hx).1)
  simp only [argument,restore,↓reduceIte,indicator_of_mem hx,mul_div_cancel_left₀ _ hp.ne']

omit [IsProbabilityMeasure μ] in
theorem Gradient.plus (h : Region D μ ρ a b) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hg : Gradient D u g) (hj : Gradient D v j) : Gradient D (u+v) (g+j) := by
  have hi (f : E → ℝ) (hf : Test D f) (z : E) {w : E → ℝ} (hw : MemLp w 2 μ) :
      Integrable (fun x => diff f z x * w x) volume := by
    apply ((hf.direction z).integrable_mul (h.square hw).memLp).congr
    filter_upwards [h.inside_ae (h.rep_eq hw)] with x hx
    by_cases hd : x ∈ D
    · simp [hx hd]
    simp [diff,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun hs => hd (hf.inside hs))]
  have hm := hg.mem.add hj.mem
  refine ⟨hm,fun z => ⟨hm.const_inner z,fun f hf => ?_⟩⟩
  simp only [Pi.add_apply,inner_add_right,mul_add]
  rw [integral_add (f:=fun x => f x * ⟪z,g x⟫) (g:=fun x => f x * ⟪z,j x⟫)
    (hf.mem.integrable_mul (hg.deriv z).mem)
    (hf.mem.integrable_mul (hj.deriv z).mem),(hg.deriv z).parts f hf,
    (hj.deriv z).parts f hf,integral_add (hi _ hf _ hu) (hi _ hf _ hv)]
  ring

theorem gradient_zero (D : Set E) : Gradient D (0:E → ℝ) (0:E → E) := by
  refine ⟨MemLp.zero,fun z => ⟨?_,?_⟩⟩
  · simp
  simp

omit [IsProbabilityMeasure μ] in
theorem weighted_mem (h : Region D μ ρ a b) (hg : MemLp g 2 volume) :
    MemLp (D.indicator ρ • g) 2 volume := by
  apply hg.of_le_mul (c:=b) (h.cut.aestronglyMeasurable.smul hg.aestronglyMeasurable)
  filter_upwards with x
  change ‖D.indicator ρ x • g x‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (h.density_nn _)]
  exact mul_le_mul_of_nonneg_right (h.upper _) (norm_nonneg _)

#print axioms arg_mem
#print axioms restore_mem
#print axioms restore_inverse
#print axioms Gradient.plus
#print axioms gradient_zero
#print axioms weighted_mem

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

/-- Each pair is a signal and its weighted weak derivative. The density
factor in the second coordinate produces precisely ρ² in the energy. -/
def weakSpace (h : Region D μ ρ a b) (m : Bool) :
    Submodule ℝ ((Lp ℝ 2 μ) × (Lp E 2 (volume : Measure E))) where
  carrier := {p | ∃ g, Gradient D (argument ρ m p.1) g ∧
    (⇑p.2) =ᵐ[volume] (D.indicator ρ • g)}
  zero_mem' := by
    refine ⟨0,(gradient_zero D).change ?_,?_⟩
    · filter_upwards [h.inside_ae (Lp.coeFn_zero ℝ 2 μ).symm] with x hx hx'
      change (0:E → ℝ) x = argument ρ m (⇑(0 : Lp ℝ 2 μ)) x
      cases m
      · exact hx hx'
      · change (0:ℝ) = (⇑(0 : Lp ℝ 2 μ)) x / Real.sqrt (ρ x)
        rw [← hx hx',Pi.zero_apply,zero_div]
    rw [smul_zero]
    exact Lp.coeFn_zero E 2 (volume : Measure E)
  add_mem' := by
    rintro ⟨u,p⟩ ⟨v,q⟩ ⟨g,hg,hp⟩ ⟨j,hj,hq⟩
    refine ⟨g+j,(Gradient.plus h (arg_mem h m (Lp.memLp u))
      (arg_mem h m (Lp.memLp v)) hg hj).change ?_,?_⟩
    · filter_upwards [h.inside_ae (Lp.coeFn_add u v)] with x hx hx'
      change (argument ρ m u + argument ρ m v) x = argument ρ m (⇑(u+v)) x
      cases m
      · exact (hx hx').symm
      · change u x / _ + v x / _ = (⇑(u+v)) x / _
        rw [hx hx',Pi.add_apply,add_div]
    change ⇑(p+q) =ᵐ[volume] _
    exact (Lp.coeFn_add p q).trans (by rw [smul_add]; exact hp.add hq)
  smul_mem' := by
    rintro c ⟨u,p⟩ ⟨g,hg,hp⟩
    refine ⟨c • g,(hg.scale c).change ?_,?_⟩
    · filter_upwards [h.inside_ae (Lp.coeFn_smul c u)] with x hx hx'
      change c * argument ρ m u x = argument ρ m (⇑(c • u)) x
      cases m <;> simp [argument,hx hx',mul_div_assoc]
    change ⇑(c • p) =ᵐ[volume] _
    apply (Lp.coeFn_smul c p).trans
    filter_upwards [hp] with x hx
    change c • p x = D.indicator ρ x • (c • g x)
    rw [hx]
    exact smul_comm _ _ _

omit [IsProbabilityMeasure μ] in
theorem arg_eq (h : Region D μ ρ a b) (m : Bool) (he : u =ᵐ[μ] v) :
    ∀ᵐ x ∂volume, x ∈ D → argument ρ m u x = argument ρ m v x := by
  filter_upwards [h.inside_ae he] with x hx hx'
  cases m <;> simp [argument,hx hx']

omit [IsProbabilityMeasure μ] in
theorem weak_norm {v : Lp E 2 (volume : Measure E)}
    (hv : (⇑v) =ᵐ[volume] (D.indicator ρ • g)) :
    ‖v‖^2 = bulk D ρ g := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [real_inner_self_eq_norm_sq,hx]
  change ‖D.indicator ρ x • g x‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]

omit [IsProbabilityMeasure μ] in
theorem actual (h : Region D μ ρ a b) (m : Bool) :
    Realization (limitForm μ (weakForm D ρ m)) (weakSpace h m) := by
  constructor
  · intro y
    exact ⟨⟨y,Lp.memLp y⟩,Lp.toLp_coeFn y (Lp.memLp y)⟩
  · rintro ⟨u,hu⟩ v ⟨g,hg,hv⟩
    have he := hg.change (arg_eq h m hu.coeFn_toLp)
    change limitEnergy D ρ 1 (argument ρ m u) = _
    rw [he.eval h.domain,one_mul,weak_norm hv]
  · rintro ⟨u,hu⟩ he
    change limitEnergy D ρ 1 (argument ρ m u) ≠ ⊤ at he
    have hi : ∃ g, Gradient D (argument ρ m u) g := by
      by_contra hn
      exact he (by rw [limitEnergy,dite_eq_right hn])
    obtain ⟨g,hg⟩ := hi
    let hm := weighted_mem h hg.mem
    exact ⟨hm.toLp _,g,hg.change (arg_eq h m hu.coeFn_toLp.symm),hm.coeFn_toLp⟩

#print axioms arg_eq
#print axioms weak_norm
#print axioms actual

end NonLocalLib.Application.G6.Physical
