module

public import NonLocalLib.Application.P6Scaling
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# P6 · Fourier coefficients on the completed graph of the gradient

Du and Tian, arXiv:1710.05119v1 (2017), §3, (3.1), (3.5),
§5, (5.1)–(5.3), Lemma 1, PDF pp. 5 and 8–10.
https://arxiv.org/pdf/1710.05119v1

We begin on continuously differentiable periodic fields, a class that
includes the smooth mean-zero test functions. The weighted difference
is jointly integrable without requiring the ratio alone to be integrable.
Passing to the L² closure of pairs (field, gradient) gives the coefficient
formula for the energy completion.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P6.Scaling
open MeasureTheory Set Filter Topology NonLocalLib.Kernel.Periodic
open AddCircle (haarAddCircle)
open Complex (I)
open scoped Real NNReal

local instance period_graph_pos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {δ : ℝ} {ρ : ℝ → ℝ} {u : Torus → ℂ}

/-- The lift has a uniform derivative bound on the real interval
needed to evaluate the differences at this horizon. -/
lemma difference_bound (δ : ℝ)
    (hu : ContDiff ℝ 1 (fun r : ℝ => u (r:Torus))) :
    ∃ C : ℝ≥0, ∀ x : Torus, ∀ z ∈ Ioc (0:ℝ) δ,
      ‖u (x+(z:Torus)) - u (x-(z:Torus))‖ ≤ C * (2*z) := by
  obtain ⟨C,hC⟩ := (hu.contDiffOn (s := Icc (-δ) (1+δ))).exists_lipschitzOnWith
    one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨C,?_⟩
  intro x z hz
  have hm : x ∈ (fun r : ℝ => (r:Torus)) '' Ico (0:ℝ) (0+1) := by
    rw [AddCircle.coe_image_Ico_eq]
    exact mem_univ _
  obtain ⟨r,⟨hr,hr'⟩,rfl⟩ := hm
  obtain ⟨hz,hz'⟩ := hz
  have hl : r+z ∈ Icc (-δ) (1+δ) := by constructor <;> linarith
  have hr : r-z ∈ Icc (-δ) (1+δ) := by constructor <;> linarith
  have h := hC.dist_le_mul _ hl _ hr
  rw [dist_eq_norm,Real.dist_eq,show r+z-(r-z) = 2*z by ring,
    abs_of_pos (mul_pos two_pos hz)] at h
  simpa only [AddCircle.coe_add,AddCircle.coe_sub] using h

theorem joint (H : Profile ρ) (hd : 0 < δ) (hu : Continuous u)
    (hs : ContDiff ℝ 1 (fun r : ℝ => u (r:Torus))) :
    Integrable (fun p : Torus × ℝ => ((scaled ρ δ p.2 / p.2:ℝ):ℂ) *
      (u (p.1 + (p.2:Torus)) - u (p.1 - (p.2:Torus))))
      (haarAddCircle.prod (volume.restrict (Ioc (0:ℝ) δ))) := by
  let μ := volume.restrict (Ioc (0:ℝ) δ)
  have hρ : Integrable (scaled ρ δ) μ := (H.halfMass hd).finite
  obtain ⟨C,hC⟩ := difference_bound δ hs
  have hh := hρ.comp_snd (haarAddCircle (T := (1:ℝ)))
  apply (hh.mul_const ((C:ℝ)*2)).mono'
  · have hm : AEMeasurable (fun p : Torus × ℝ => scaled ρ δ p.2 / p.2)
        (haarAddCircle.prod μ) :=
      hh.aestronglyMeasurable.aemeasurable.div measurable_snd.aemeasurable
    have hq := Complex.continuous_ofReal.measurable.comp_aemeasurable hm
    have hc : Continuous (fun p : Torus × ℝ =>
        u (p.1 + (p.2:Torus)) - u (p.1 - (p.2:Torus))) := by fun_prop
    exact (hq.mul hc.measurable.aemeasurable).aestronglyMeasurable
  have hm : ∀ᵐ p : Torus × ℝ ∂haarAddCircle.prod μ, p.2 ∈ Ioc (0:ℝ) δ :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with p hp
  have hz := hp.1
  have hn := div_nonneg ((H.halfMass hd).nonneg p.2 hp) hz.le
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact (mul_le_mul_of_nonneg_left (hC p.1 p.2 hp) hn).trans_eq (by field_simp)

theorem coefficient (H : Profile ρ) (hd : 0 < δ) (hu : Continuous u)
    (hs : ContDiff ℝ 1 (fun r : ℝ => u (r:Torus))) (n : ℤ) :
    AddCircle.fourierCoeff (gradient δ (scaled ρ δ) u) n =
      I * factor δ (scaled ρ δ) n * AddCircle.fourierCoeff u n :=
  (symbolAndLimit (ρ := scaled ρ) (fun _ h => H.halfMass h) n).1 δ hd u
    (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (joint H hd hu hs)

abbrev Fields := Lp ℂ 2 (haarAddCircle (T := (1:ℝ)))

def testGraph (δ : ℝ) (ρ : ℝ → ℝ) : Set (Fields × Fields) :=
  {p | ∃ u : Torus → ℂ, Continuous u ∧
    ContDiff ℝ 1 (fun r : ℝ => u (r:Torus)) ∧
    (p.1 : Torus → ℂ) =ᵐ[haarAddCircle] u ∧
    (p.2 : Torus → ℂ) =ᵐ[haarAddCircle] gradient δ (scaled ρ δ) u}

lemma coefficient_continuous (n : ℤ) :
    Continuous (fun u : Fields => AddCircle.fourierCoeff (u : Torus → ℂ) n) := by
  simp_rw [← AddCircle.fourierBasis_repr]
  exact (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 n).continuous.comp
    AddCircle.fourierBasis.repr.continuous

lemma closure_coefficient (H : Profile ρ) (hd : 0 < δ) (n : ℤ)
    {p : Fields × Fields} (hp : p ∈ closure (testGraph δ ρ)) :
    AddCircle.fourierCoeff (p.2 : Torus → ℂ) n =
      I * factor δ (scaled ρ δ) n * AddCircle.fourierCoeff (p.1 : Torus → ℂ) n := by
  have hc := coefficient_continuous n
  have closed : IsClosed {q : Fields × Fields |
      AddCircle.fourierCoeff (q.2 : Torus → ℂ) n =
      I * factor δ (scaled ρ δ) n * AddCircle.fourierCoeff (q.1 : Torus → ℂ) n} :=
    isClosed_eq (hc.comp continuous_snd) (continuous_const.mul (hc.comp continuous_fst))
  refine closure_minimal ?_ closed hp
  rintro q ⟨u,hu,hs,hf,hg⟩
  exact (congrFun (AddCircle.fourierCoeff_congr_ae hg) n).trans
    ((coefficient H hd hu hs n).trans
      (congrArg (fun a => I * factor δ (scaled ρ δ) n * a)
        (congrFun (AddCircle.fourierCoeff_congr_ae hf.symm) n)))

-- claim: P6-result-2@1
/-- The coefficient formula for graph limits and the fixed-mode limit
for the scaled unit profile. -/
theorem multiplierAndLimit (H : Profile ρ) (n : ℤ) :
    (∀ δ > 0, ∀ p ∈ closure (testGraph δ ρ),
      AddCircle.fourierCoeff (p.2 : Torus → ℂ) n =
        I * factor δ (scaled ρ δ) n * AddCircle.fourierCoeff (p.1 : Torus → ℂ) n) ∧
    Tendsto (fun δ => factor δ (scaled ρ δ) n) (𝓝[>] 0) (𝓝 (2 * π * n)) :=
  ⟨fun _ hd _ hp => closure_coefficient H hd n hp,(modeAndLimit H n).2⟩

#print axioms joint
#print axioms multiplierAndLimit

end NonLocalLib.Application.P6.Scaling
