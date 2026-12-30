module

public import NonLocalLib.Application.H5NoiseChainCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, uniformity in translations of smooth probes
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory ContDiff

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem SmoothTest.displace (hg : SmoothTest g) (v : X × ℝ) :
    ∃ f : Phase X, SmoothTest f ∧ ‖f‖ ≤ ‖g‖ ∧ ∀ x, f x = g (x+v) := by
  let u := fun x => g (x+v)
  have h : ContDiff ℝ ∞ u := hg.1.comp (contDiff_id.add contDiff_const)
  have hp : HasCompactSupport u := hg.2.comp_homeomorph (Homeomorph.addRight v)
  have ht : Tendsto u (cocompact _) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp.isCompact.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm
  let f : Phase X := ⟨⟨u,h.continuous⟩,ht⟩
  exact ⟨f,⟨h,hp⟩,phase_size _ (norm_nonneg g) (fun _ => phase_le g _),fun _ => rfl⟩

theorem uniform_norm_diff {E Y : Type*} [PseudoMetricSpace E] [NormedAddCommGroup Y]
    {f : E → Y} (h : UniformContinuous f) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y, dist x y < δ → ‖f x-f y‖ ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp h _ he
  exact ⟨δ,hδ,fun x y he' => by simpa [dist_eq_norm] using (hd he').le⟩

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem Test2.nearby (hg : Test2 g) (he : 0 < ε) :
    ∃ δ > 0, ∀ x y : X × ℝ, dist x y < δ →
      ∃ ℓ : StrongDual ℝ (X × ℝ), ‖ℓ‖ ≤ ε ∧
      ∀ w, |g (x+w)-g x - (g (y+w)-g y) - ℓ w| ≤ ε*‖w‖^2 := by
  have hu := (hg.2.fderiv ℝ).uniformContinuous_of_continuous
    (hg.1.continuous_fderiv (by norm_num))
  have hv := ((hg.2.fderiv ℝ).fderiv ℝ).uniformContinuous_of_continuous
    (hg.smooth_gradient.continuous_fderiv one_ne_zero)
  obtain ⟨r,hr,hr'⟩ := Metric.uniformContinuous_iff.mp hu ε he
  obtain ⟨s,hs,hs'⟩ := uniform_norm_diff (f:=fderiv ℝ (fderiv ℝ g)) hv he
  refine ⟨min r s,lt_min hr hs,fun x y hxy => ?_⟩
  let f := fun v : X × ℝ => (fun w => g (w+v))
  let a := fun v : X × ℝ => (fun w => fderiv ℝ g (w+v))
  have hf (v) : Differentiable ℝ (f v) :=
    (hg.1.differentiable (by norm_num)).comp (differentiable_id.add_const _)
  have ha (v) : Differentiable ℝ (a v) :=
    (hg.smooth_gradient.differentiable one_ne_zero).comp (differentiable_id.add_const _)
  have hd : fderiv ℝ (f x-f y) = a x-a y := by
    funext w
    rw [fderiv_sub (hf _ w) (hf _ w)]
    simp only [Pi.sub_apply,f,a,fderiv_comp_add_right]
  have hb (w) : ‖fderiv ℝ (fderiv ℝ (f x-f y)) w‖ ≤ ε := by
    rw [hd,fderiv_sub (ha _ w) (ha _ w)]
    simp only [a,fderiv_comp_add_right]
    exact hs' (w+x) (w+y) (by simpa using (lt_min_iff.mp hxy).2)
  refine ⟨fderiv ℝ (f x-f y) 0,?_,fun w => ?_⟩
  · rw [hd,Pi.sub_apply,← dist_eq_norm]
    simpa [a] using (hr' (lt_min_iff.mp hxy).1).le
  have h := taylor_base (φ:=f x-f y) (by rw [hd]; exact (ha x).sub (ha y))
    ((hf x).sub (hf y)) he.le hb 0 w
  rw [zero_add,Pi.sub_apply,Pi.sub_apply] at h
  simp only [f,zero_add] at h
  rw [add_comm x w,add_comm y w]
  convert h using 2
  ring

#print axioms SmoothTest.displace
#print axioms uniform_norm_diff
#print axioms Test2.nearby

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

theorem ProjectedMoment.taylor {Y₀ : U → X × ℝ}
    (hp : ProjectedMoment ρ π Y₀ (h*D) (h*D))
    (hπ : ∀ w, ‖w‖ ≤ ‖π w‖) (hD : 0 ≤ D) (hd : 0 ≤ δ)
    {ℓ : StrongDual ℝ (X × ℝ)} (hℓ : ‖ℓ‖ ≤ δ)
    {f : X × ℝ → ℝ} (hf : Integrable (fun w => f (Y₀ w)) ρ)
    (hr : ∀ w, |f w-ℓ w| ≤ δ*‖w‖^2) :
    |∫ w, f (Y₀ w) ∂ρ| ≤ (h:ℝ)*(2*δ*D) := by
  have hi := hp.plain hπ
  have hj := ℓ.integrable_comp (hi.integrable (by norm_num))
  have hv := (memLp_two_iff_integrable_sq_norm hp.sq.aestronglyMeasurable).mp hp.sq
  have hm := (hp.linear hπ ℓ).trans (mul_le_mul_of_nonneg_right hℓ (by positivity))
  have hv' : |(∫ w, f (Y₀ w) ∂ρ) - ∫ w, ℓ (Y₀ w) ∂ρ| ≤ δ*(h*D) := by
    rw [← integral_sub hf hj,← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hv.const_mul δ) ?_).trans ?_
    · filter_upwards with w
      exact (hr _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hπ _) 2) hd)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hp.bound hd
  rw [abs_le] at hm hv' ⊢
  constructor <;> linarith only [hm,hv']

#print axioms ProjectedMoment.taylor

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (hr : RegularIncrements U W π)
include hr

theorem RegularIncrements.far (z : X × ℝ) (hg : Test2 g) (he : 0 < ε) :
    ∃ R : ℝ, ∀ h : ℝ≥0, (h:ℝ) ≤ 1 → ∀ x : X × ℝ, R < ‖x‖ →
      |slideAvg (W.increment h z) g x| ≤ (h:ℝ)*ε := by
  obtain ⟨D,hD,hd⟩ := hr.estimates z
  obtain ⟨S,hS,hs⟩ := hg.support
  have hp := zero_lt_one.trans_le hD
  let η := ε/(2*D)
  have hη : 0 < η := by unfold η; positivity
  have hev : 2*η*D = ε := by unfold η; field_simp
  refine ⟨S+1+‖g‖/η,fun h hh x hx => ?_⟩
  obtain ⟨ρ,hρ,k,hk⟩ := hd h hh
  have hi : Integrable (fun w => g (x+k z w)) ρ :=
    int_bounded ((map_continuous g).measurable.comp ((hk.meas z).const_add x))
      (fun _ => phase_le _ _)
  rw [slideAvg,hk.base_read _ (map_continuous g).measurable,← hev]
  refine hk.base.taylor hr.dominates hp.le hη.le (ℓ:=0) (by simpa using hη.le) (f:=fun w => g (x+w)) hi ?_
  intro w
  change |g (x+w)-0| ≤ _
  rw [sub_zero]
  by_cases hw : S < ‖x+w‖
  · rw [(hs _ hw).1,abs_zero]
    positivity
  have h₁ : ‖x‖ ≤ ‖x+w‖+‖w‖ := by simpa using norm_sub_le (x+w) w
  have h₂ : 1+‖g‖/η < ‖w‖ := by linarith only [hx,h₁,le_of_not_gt hw]
  have h₃ : 1 ≤ ‖w‖ := le_trans (le_add_of_nonneg_right (by positivity)) h₂.le
  have h₄ : ‖g‖/η ≤ ‖w‖^2 :=
    (le_trans (le_add_of_nonneg_left zero_le_one) h₂.le).trans
      (by nlinarith only [h₃,sq_nonneg (‖w‖-1)])
  rw [mul_comm]
  exact (phase_le g _).trans ((div_le_iff₀ hη).mp h₄)

#print axioms RegularIncrements.far

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (hr : RegularIncrements U W π)
include hr

theorem RegularIncrements.local_osc (z : X × ℝ) (hg : Test2 g) (he : 0 < ε) :
    ∃ δ > 0, ∀ h : ℝ≥0, (h:ℝ) ≤ 1 → ∀ x y, dist x y < δ →
      |(slideAvg (W.increment h z) g x-g x) -
        (slideAvg (W.increment h z) g y-g y)| ≤ (h:ℝ)*ε := by
  obtain ⟨D,hD,hd⟩ := hr.estimates z
  have hp := zero_lt_one.trans_le hD
  let η := ε/(2*D)
  have hη : 0 < η := by unfold η; positivity
  have hev : 2*η*D = ε := by unfold η; field_simp
  obtain ⟨δ,hδ,hg'⟩ := hg.nearby hη
  refine ⟨δ,hδ,fun h hh x y hxy => ?_⟩
  obtain ⟨ρ,hρ,k,hk⟩ := hd h hh
  obtain ⟨ℓ,hℓ,hb⟩ := hg' _ _ hxy
  have hi (x) : Integrable (fun w => g (x+k z w)) ρ :=
    int_bounded ((map_continuous g).measurable.comp ((hk.meas z).const_add x))
      (fun _ => phase_le _ _)
  let f := fun w => (g (x+w)-g x) - (g (y+w)-g y)
  have hf : Integrable (fun w => f (k z w)) ρ :=
    ((hi x).sub (integrable_const _)).sub ((hi y).sub (integrable_const _))
  have hu := hk.base.taylor hr.dominates hp.le hη.le hℓ hf hb
  simp only [f] at hu
  rw [integral_sub ((hi x).sub' (integrable_const _)) ((hi y).sub' (integrable_const _)),
    integral_sub (hi x) (integrable_const _),integral_sub (hi y) (integrable_const _),
    integral_const,integral_const,probReal_univ,one_smul,one_smul,hev] at hu
  rw [slideAvg,slideAvg,hk.base_read _ (map_continuous g).measurable,
    hk.base_read _ (map_continuous g).measurable]
  exact hu

#print axioms RegularIncrements.local_osc

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

def FirstOrder (A : Action (Phase X)) : Prop :=
  ∀ (g : Phase X), SmoothTest g → ∀ c z,
    Tendsto (fun t => A.deviation (translate c) g t z) (𝓝[>] (0:ℝ)) (𝓝 0)

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem FirstOrder.small (hs : FirstOrder A) (hg : SmoothTest g) (c : ℝ) (z : X × ℝ)
    (he : 0 < ε) : ∀ᶠ (r : ℝ≥0) in 𝓝 0,
    |A.T r (translate c g) z - A.T r g (move c z)| ≤ (r:ℝ)*ε := by
  obtain ⟨δ,hδ,ht⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hs g hg c z) ε he
  filter_upwards [(NNReal.continuous_coe.tendsto 0).eventually
    (gt_mem_nhds (show ((0:ℝ≥0):ℝ) < δ from hδ))] with r hr
  rcases r.coe_nonneg.eq_or_lt with hh|hh
  · rw [← hh,A.unit,A.unit,translate_eval,sub_self,abs_zero,zero_mul]
  have hu := ht (show (r:ℝ) ∈ Ioi 0 from hh) (by simpa [Real.dist_eq,abs_of_pos hh] using hr)
  change dist ((r:ℝ)⁻¹ * (A.T r (translate c g) z - A.T r g (move c z))) 0 < ε at hu
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos (inv_pos.mpr hh),inv_mul_lt_iff₀ hh] at hu
  exact hu.le

omit [BorelSpace X] [ProperSpace X] in
theorem Freezing.pair_limit (hr : Freezing W) (hs : FirstOrder A)
    (hp : ∀ y, ChainControl A W a y)
    (c : ℝ) (z : X × ℝ) (hg : SmoothTest g) (x : X × ℝ) (he : 0 < ε) :
    ∀ᶠ (r : ℝ≥0) in 𝓝 0,
      |slideAvg (W.increment r z) g x - slideAvg (W.increment r (move c z)) g x| ≤
        (r:ℝ)*(4*a*‖g‖+ε) := by
  obtain ⟨f,hf,hfg,hf'⟩ := hg.displace (x-move c z)
  have hd : 0 < ε/3 := by positivity
  have hf₁ : ‖translate c f‖ ≤ ‖g‖ :=
    (phase_size _ (norm_nonneg f) (fun y => phase_le f (move c y))).trans hfg
  filter_upwards [hr.to_action (hp z) (hf.move c).twice hd,
    hr.to_action (hp (move c z)) hf.twice hd,hs.small hf c z hd] with r hu hv hw
  have h₀ (w) : (translate c f) (z+w) = g (x+w) := by
    rw [translate_eval,hf',move_displacement]
    congr 1
    abel
  have h₁ (w) : f (move c z+w) = g (x+w) := by
    rw [hf']
    congr 1
    abel
  simp only [slideAvg,h₀,h₁] at hu hv ⊢
  have hu' := mul_le_mul_of_nonneg_left hf₁ (show 0 ≤ (r:ℝ)*a by positivity)
  have hv' := mul_le_mul_of_nonneg_left hfg (show 0 ≤ (r:ℝ)*a by positivity)
  rw [abs_le] at hu hv hw ⊢
  constructor <;> linarith only [hu,hv,hw,hu',hv']

#print axioms FirstOrder.small
#print axioms Freezing.pair_limit

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (hr : Freezing W) (hs : FirstOrder A)
    (hp : ∀ y, ChainControl A W a y)
include hr hs hp

omit [BorelSpace X] [ProperSpace X] in
theorem uniform_ball {S : Set (X × ℝ)} (hS : IsCompact S)
    (c : ℝ) (z : X × ℝ) (hg : SmoothTest g) (he : 0 < ε) :
    ∀ᶠ (r : ℝ≥0) in 𝓝 0, ∀ x ∈ S,
      |slideAvg (W.increment r z) g x - slideAvg (W.increment r (move c z)) g x| ≤
        (r:ℝ)*(4*a*‖g‖+ε) := by
  have hd : 0 < ε/3 := by positivity
  obtain ⟨δ,hδ,hδ'⟩ := hr.local_osc z hg.twice hd
  obtain ⟨η,hη,hη'⟩ := hr.local_osc (move c z) hg.twice hd
  refine hS.induction_on (Eventually.of_forall fun _ _ hx => False.elim hx) ?_ ?_ ?_
  · intro s t hst ht
    exact ht.mono fun r hr x hx => hr _ (hst hx)
  · intro s t hs' ht'
    filter_upwards [hs',ht'] with r h₁ h₂ x hx
    exact hx.elim (h₁ x) (h₂ x)
  intro x _
  refine ⟨Metric.ball x (min δ η),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (lt_min hδ hη)),?_⟩
  filter_upwards [hr.pair_limit hs hp c z hg x hd,
    ge_mem_nhds (show (0:ℝ≥0) < 1 by positivity)] with r h₁ h₂ y hy
  rw [Metric.mem_ball,lt_min_iff] at hy
  have hr' : (r:ℝ) ≤ 1 := by exact_mod_cast h₂
  have hv := hδ' r hr' y x hy.1
  have hw := hη' r hr' y x hy.2
  rw [abs_le] at hv hw h₁ ⊢
  constructor <;> linarith only [hv,hw,h₁]

omit [BorelSpace X] in
theorem uniform_comparison (c : ℝ) (z : X × ℝ) (hg : SmoothTest g) (he : 0 < ε) :
    ∀ᶠ (r : ℝ≥0) in 𝓝 0, ∀ x,
      |slideAvg (W.increment r z) g x - slideAvg (W.increment r (move c z)) g x| ≤
        (r:ℝ)*(4*a*‖g‖+ε) := by
  obtain ⟨R,hR⟩ := hr.far z hg.twice (half_pos he)
  obtain ⟨S,hS⟩ := hr.far (move c z) hg.twice (half_pos he)
  filter_upwards [uniform_ball hr hs hp (isCompact_closedBall (0:X × ℝ) (max R S))
    c z hg he,ge_mem_nhds (show (0:ℝ≥0) < 1 by positivity)] with r h₁ h₂ x
  by_cases hx : ‖x‖ ≤ max R S
  · exact h₁ _ (by simpa [Metric.mem_closedBall] using hx)
  have ht := max_lt_iff.mp (lt_of_not_ge hx)
  have hr' : (r:ℝ) ≤ 1 := by exact_mod_cast h₂
  have hv := hR r hr' x ht.1
  have hw := hS r hr' x ht.2
  rw [abs_le] at hv hw ⊢
  have hp' : 0 ≤ (r:ℝ)*a*‖g‖ := by positivity
  constructor <;> linarith only [hv,hw,hp']

#print axioms uniform_ball
#print axioms uniform_comparison

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (hr : Freezing W) (hs : FirstOrder A)
    (hp : ∀ y, ChainControl A W a y)
include hr hs hp

theorem frozen_difference (c : ℝ) (z : X × ℝ) (r : ℝ≥0) (hg : SmoothTest g) :
    |(∫ y, g y ∂W.increment r z) - ∫ y, g y ∂W.increment r (move c z)| ≤
      4*a*(r:ℝ)*‖g‖ := by
  apply le_of_forall_pos_le_add
  intro η hη
  let ε := η/((r:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have heq : ε*((r:ℝ)+1) = η := div_mul_cancel₀ _ (by positivity)
  have ht : Tendsto (meshWidth r) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mp (by simpa using meshWidth_tendsto r)
  obtain ⟨j,hj⟩ := (ht.eventually (uniform_comparison hr hs hp c z hg he)).exists
  have hv := W.compare_grid hj (j+1) 0
  simp only [tick_end,slideAvg,zero_add] at hv
  apply hv.trans
  linarith only [heq,he]

theorem frozen_borel (c : ℝ) (z : X × ℝ) (r : ℝ≥0) {f : X × ℝ → ℝ}
    (hf : Measurable f) (hB : 0 ≤ B) (hb : ∀ y, |f y| ≤ B) :
    |(∫ y, f y ∂W.step r (move c z)) -
      ∫ y, f (move c y) ∂W.step r z| ≤ 4*a*(r:ℝ)*B := by
  have := W.inc_prob r z
  have := W.inc_prob r (move c z)
  have hv := variation_bound (m₁:=W.increment r z) (m₂:=W.increment r (move c z))
    (u:=fun y => f (move c z+y)) (C:=4*a*(r:ℝ))
    (phase_closure (fun g => frozen_difference hr hs hp c z r (g:=g)))
    (by positivity) (hf.comp (measurable_id.const_add (move c z))) hB (fun _ => hb _)
  rw [abs_sub_comm,← W.inc_eval r z (f:=fun y => f (move c y))
    (hf.comp (move_meas _)),← W.inc_eval r _ hf]
  simp only [move_displacement]
  exact hv

#print axioms frozen_difference
#print axioms frozen_borel

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

section
variable (hr : Freezing W) (hs : FirstOrder A)
    (hp : ∀ y, ChainControl A W a y)
include hr hs hp

theorem chain_shift (r : ℝ≥0) (g : Phase X) (c : ℝ) (m : ℕ) (z : X × ℝ) :
    |chainValue W r m g (move c z) - chainValue W r m (translate c g) z| ≤
      4*a*(tick r m:ℝ)*‖g‖ := by
  induction m generalizing z with
  | zero => simp [chainValue,Frozen.grid,translate_eval,tick]
  | succ m ih =>
    have := W.prob r r.2 z
    have hh (f : Phase X) (x : X × ℝ) : |chainValue W r m f x| ≤ ‖f‖ := by
      have : IsProbabilityMeasure (W.grid r x m) := W.grid_prob (t:=(r:ℝ)) r.2 x m
      exact avg_bound (phase_le f)
    have hv := frozen_borel hr hs hp c z r (chain_meas W r m g) (norm_nonneg g) (hh g)
    have hu := avg_sub_bound (μ:=W.step r z)
      (avg_finite ((chain_meas W r m g).comp (move_meas c)) (fun _ => hh g _))
      (avg_finite (chain_meas W r m (translate c g)) (hh _)) ih
    rw [chain_next,chain_next,tick_succ,NNReal.coe_add]
    refine (abs_sub_le _ _ _).trans ((add_le_add hv hu).trans_eq ?_)
    ring

theorem freezing_cost (c : ℝ) : LinearCost A c (8*(a:ℝ)) := by
  intro t ht g
  let r : ℝ≥0 := ⟨t,ht.le⟩
  apply phase_size _ (by positivity)
  intro z
  change |A.T r (translate c g) z - A.T r g (move c z)| ≤ 8*(a:ℝ)*r*‖g‖
  apply le_of_forall_pos_le_add
  intro ε he
  have h₁ := hp z r (translate c g) _ (half_pos he)
  have h₂ := hp (move c z) r g _ (half_pos he)
  obtain ⟨m,hm,h₃,h₄⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₁.and h₂)).exists
  have h₅ := chain_shift hr hs hp (r/m) g c m z
  rw [split_mesh r hm] at h₅
  rw [← NNReal.coe_natCast,← NNReal.coe_div] at h₃ h₄
  unfold chainValue at h₅
  have hb : ‖translate c g‖ ≤ ‖g‖ :=
    phase_size _ (norm_nonneg g) (fun v => phase_le g (move c v))
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(a:ℝ)*r by positivity)
  rw [abs_le] at h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₃,h₄,h₅,hh]

end

#print axioms chain_shift
#print axioms freezing_cost

end NonLocalLib.Application.H5Path
