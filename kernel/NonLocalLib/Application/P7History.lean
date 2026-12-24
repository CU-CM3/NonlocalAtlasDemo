module

public import NonLocalLib.Application.P7Versions
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.Softening NonLocalLib.Kernel.BondHistory
open scoped ENNReal NNReal RealInnerProductSpace

namespace NonLocalLib.Application.P7.Fracture

/-!
# P7 · The irreversible force as a map on L∞ paths

The interaction data are masked to the body at the observation point
and to the retained neighborhood at the source. All displacement fields
are represented in ambient space by zero extension. The kernel can be
signed for the norm estimates.
-/

abbrev Field (d : ℕ) := Lp (Space d) ∞ (volume : Measure (Space d))

structure Material (d : ℕ) where
  k : Space d → Space d → ℝ
  s : Thresholds
  A : ℝ
  pos : 0 ≤ A
  meas : Measurable (Function.uncurry k)
  integrable : ∀ᵐ x ∂volume, Integrable (weight k x) volume
  integral : ∀ᵐ x ∂volume, (∫ y, weight k x y) ≤ A

namespace Material

variable {d : ℕ} {T : Type*} [MetricSpace T] [CompactSpace T] (K : Material d)
    {w v : C(T,Field d)} (t : T)

def rate := 2 * K.A * sensitivity K.s

theorem rate_pos : 0 ≤ K.rate :=
  mul_nonneg (mul_nonneg (by norm_num) K.pos) (sensitivity_pos K.s).le

private theorem dense_peak [Nonempty T] {X : Type*} [MeasurableSpace X]
    (r : T → X → ℝ) (m : ∀ t, Measurable (r t))
    (c : ∀ q, Continuous (fun t => r t q))
    (bd : ∀ q, BddAbove (range fun t => r t q)) :
    Measurable (fun q => ⨆ t, r t q) := by
  let a := TopologicalSpace.denseSeq T
  have dense : DenseRange a := TopologicalSpace.denseRange_denseSeq T
  have e : (fun q => ⨆ t, r t q) =
      (fun q => ⨆ n, r (a n) q) := by
    funext q
    have b : BddAbove (range fun t => r t q) := bd q
    have b' : BddAbove (range fun n => r (a n) q) := b.mono (by
      rintro _ ⟨n,rfl⟩
      exact ⟨a n,rfl⟩)
    exact le_antisymm (ciSup_le fun t =>
      dense.induction_on t (isClosed_le (c q) continuous_const)
        (fun n => le_ciSup b' n)) (ciSup_le fun n => le_ciSup b (a n))
  rw [e]
  exact Measurable.iSup (f := fun n => r (a n)) (fun n => m (a n))

private theorem peak_meas [Nonempty T] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (u : T → E → E) (m : ∀ t, Measurable (u t)) (c : ∀ x, Continuous (fun t => u t x))
    {M : ℝ} (cap : ∀ t x, ‖u t x‖ ≤ M) :
    Measurable (fun q : E × E => peak (bond u q.1 q.2)) := by
  let r (t : T) (q : E × E) := stretch (bond u q.1 q.2 t)
  have m (t : T) : Measurable (r t) := by
    have h := m t
    have p : Measurable (fun q : E × E => q.2 - q.1) :=
      measurable_snd.sub measurable_fst
    exact (p.norm.inv.smul (((h.comp measurable_snd).sub (h.comp measurable_fst)).add
      p)).norm.sub measurable_const
  have c (q : E × E) : Continuous (fun t => r t q) :=
    (continuous_const.smul (((c q.2).sub (c q.1)).add
      continuous_const)).norm.sub continuous_const
  exact dense_peak r m c (fun q => bounded_peak cap q.1 q.2)

private theorem density_meas (g : Version w) :
    Measurable (Function.uncurry (density K.k K.s t g.u)) := by
  let _ : Nonempty T := ⟨t⟩
  have h : Measurable (fun q : Space d × Space d => bond g.u q.1 q.2 t) := by
    have h := g.meas t
    have p : Measurable (fun q : Space d × Space d => q.2 - q.1) :=
      measurable_snd.sub measurable_fst
    exact p.norm.inv.smul (((h.comp measurable_snd).sub (h.comp measurable_fst)).add p)
  have f : LipschitzWith ⟨K.s.slope,K.s.slope_pos.le⟩ K.s.force :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Real.dist_eq] using! K.s.force_change x y
  have u : LipschitzWith ⟨K.s.loss,K.s.loss_pos.le⟩ K.s.damage :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [Real.dist_eq] using! K.s.damage_change x y
  exact K.meas.smul ((u.continuous.measurable.comp (peak_meas g.u g.meas g.cont g.cap)).smul
    ((f.continuous.measurable.comp (h.norm.sub measurable_const)).smul (h.norm.inv.smul h)))

def response (g : Version w) := internal volume K.k K.s t g.u

private theorem row_meas (g : Version w) (x : Space d) :
    AEStronglyMeasurable (density K.k K.s t g.u x) volume :=
  ((K.density_meas t g).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

private theorem bound (g : Version w) :
    ∀ᵐ x ∂volume, ‖K.response t g x‖ ≤ K.rate * ‖w‖ := by
  filter_upwards [K.integrable,K.integral] with x hw ha
  exact internal_growth K.s t hw ha g.cap (K.row_meas t g x)

theorem responseMem (g : Version w) : MemLp (K.response t g) ∞ volume := by
  have m : AEStronglyMeasurable (K.response t g) volume :=
    (K.density_meas t g).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero (by simp),eLpNorm_exponent_top m]
  exact lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (K.bound t g)) ENNReal.ofReal_lt_top

private theorem gap (g : Version w) (h : Version v) :
    ∀ᵐ x ∂volume, ‖K.response t g x - K.response t h x‖ ≤ K.rate * ‖w-v‖ := by
  filter_upwards [K.integrable,K.integral,pairBound g h] with x hw ha hx
  have ig := density_integrable K.s t hw g.cap (K.row_meas t g x)
  have ih := density_integrable K.s t hw h.cap (K.row_meas t h x)
  unfold response internal
  rw [← integral_sub ig ih]
  refine (norm_integral_le_of_norm_le (hw.mul_const (2 * sensitivity K.s * ‖w-v‖)) ?_).trans ?_
  · filter_upwards [pairBound g h] with y hy
    have bd (i : T) :
        ‖bond g.u x y i - bond h.u x y i‖ ≤ ‖y-x‖⁻¹ * (2 * ‖w-v‖) := by
      rw [bond,bond,← smul_sub,add_sub_add_right_eq_sub,sub_sub_sub_comm,norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ‖y-x‖⁻¹),two_mul]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hy i) (hx i))) (by positivity)
    have u := damaged_change K.s t (bounded_peak g.cap x y) (bounded_peak h.cap x y) bd
    rw [density,density,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left u (abs_nonneg _)).trans_eq (by unfold weight; ring)
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right ha (by have := sensitivity_pos K.s; positivity)).trans_eq
    (by unfold rate; ring)

def force (w : C(T,Field d)) : Field d := (K.responseMem t (version w)).toLp _

theorem coe (g : Version w) : ⇑(K.force t w) =ᵐ[volume] K.response t g := by
  have eq : ⇑(K.force t w) =ᵐ[volume] K.response t (version w) :=
    (K.responseMem t (version w)).coeFn_toLp
  filter_upwards [eq,K.gap t (version w) g] with x hx hd
  rw [hx]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hd))

theorem change (w v : C(T,Field d)) : ‖K.force t w - K.force t v‖ ≤ K.rate * ‖w-v‖ := by
  apply Lp.norm_le_of_ae_bound_top (mul_nonneg K.rate_pos (norm_nonneg _))
  filter_upwards [Lp.coeFn_sub (K.force t w) (K.force t v), K.coe t (version w),
    K.coe t (version v), K.gap t (version w) (version v)] with x e a b h
  rwa [e,Pi.sub_apply,a,b]

theorem growth (w : C(T,Field d)) : ‖K.force t w‖ ≤ K.rate * ‖w‖ := by
  apply Lp.norm_le_of_ae_bound_top (mul_nonneg K.rate_pos (norm_nonneg _))
  filter_upwards [K.coe t (version w),K.bound t (version w)] with x e h
  rwa [e]

/-- Observation outside the body, as a bounded linear map on L∞. -/
theorem exterior {Ω : Set (Space d)} (hΩ : MeasurableSet Ω) :
    ∃ B : Field d →L[ℝ] Field d, ∀ u : Field d,
      ⇑(B u) =ᵐ[volume] Ωᶜ.indicator (⇑u) := by
  have m (u : Field d) := (Lp.memLp u).indicator hΩ.compl.nullMeasurableSet
  let b (u : Field d) : Field d := (m u).toLp _
  have a (u : Field d) : ⇑(b u) =ᵐ[volume] Ωᶜ.indicator (⇑u) := (m u).coeFn_toLp
  let L : Field d →ₗ[ℝ] Field d := {
    toFun := b
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [a (u+v), Lp.coeFn_add (b u) (b v), Lp.coeFn_add u v, a u, a v]
        with x e f p i j
      change b (u+v) x = (b u + b v : Field d) x
      rw [e,f,Pi.add_apply,i,j]
      by_cases hx : x ∈ Ωᶜ
      · simp only [indicator_of_mem hx,p,Pi.add_apply]
      simp only [indicator_of_notMem hx,add_zero]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [a (c • u), Lp.coeFn_smul c (b u), Lp.coeFn_smul c u, a u]
        with x e f p i
      change b (c • u) x = (c • b u : Field d) x
      rw [e,f,Pi.smul_apply,i]
      by_cases hx : x ∈ Ωᶜ
      · simp only [indicator_of_mem hx,p,Pi.smul_apply]
      simp only [indicator_of_notMem hx,smul_zero] }
  have bound (u : Field d) : ‖L u‖ ≤ 1 * ‖u‖ := by
    rw [one_mul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [a u] with x hx
    change ‖b u x‖ ≤ _
    rw [hx]
    by_cases h : x ∈ Ωᶜ
    · simp [h]
    simp [h]
  exact ⟨L.mkContinuous 1 bound,a⟩

def Supported (Ω : Set (Space d)) (u : Field d) :=
  ∀ᵐ x ∂volume, x ∉ Ω → u x = 0

theorem mask_iff {Ω : Set (Space d)} {B : Field d →L[ℝ] Field d}
    (mask : ∀ u : Field d, ⇑(B u) =ᵐ[volume] Ωᶜ.indicator (⇑u)) (u : Field d) :
    B u = 0 ↔ Supported Ω u := by
  have z : ⇑(0 : Field d) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
  constructor
  · intro h
    have b := mask u
    rw [h] at b
    filter_upwards [b,z] with x hx hz
    intro e
    rw [hz,Pi.zero_apply,indicator_of_mem (show x ∈ Ωᶜ from e)] at hx
    exact hx.symm
  intro h
  apply Lp.ext
  filter_upwards [mask u,z,h] with x e f i
  rw [e,f,Pi.zero_apply]
  by_cases hx : x ∈ Ωᶜ
  · rw [indicator_of_mem hx]
    exact i hx
  exact indicator_of_notMem hx _

theorem supported {Ω : Set (Space d)}
    (hk : ∀ᵐ x ∂volume, x ∉ Ω → ∀ᵐ y ∂volume, K.k x y = 0)
    (w : C(T,Field d)) : Supported Ω (K.force t w) := by
  filter_upwards [K.coe t (version w),hk] with x e hx
  intro ox
  rw [e,response,internal]
  apply integral_eq_zero_of_ae
  filter_upwards [hx ox] with y hy
  simp [density,hy]

-- claim: P7-result-3@1
/-- Lemma 1, pp. 203–205. The history map takes values in the
L∞ quotient and agrees with the full peak-stretch integral for every
continuous representative satisfying the common uniform bound. -/
theorem quotient (w v : C(T,Field d)) {Ω : Set (Space d)}
    (hk : ∀ᵐ x ∂volume, x ∉ Ω → ∀ᵐ y ∂volume, K.k x y = 0) :
    Nonempty (Version w) ∧
    (∀ g : Version w, ⇑(K.force t w) =ᵐ[volume] K.response t g) ∧
    Supported Ω (K.force t w) ∧
    ‖K.force t w - K.force t v‖ ≤ K.rate * ‖w-v‖ ∧
    ‖K.force t w‖ ≤ K.rate * ‖w‖ :=
  ⟨existsVersion w, K.coe t, K.supported t hk w, K.change t w v, K.growth t w⟩

#print axioms quotient

end Material

end NonLocalLib.Application.P7.Fracture

end
