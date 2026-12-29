module
public import NonLocalLib.Application.P19GoodDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variation control for the directional choice on p. 184
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.P19.IntegralGeometry Module
variable {D : Set ℝ} {v : ℝ → ℝ} {M a b : ℝ}

def costFactor (a b M : ℝ) := 1/a + 2*M/b
def variation (R : Derivative D v) := (∫ t in D, |R.g t|) + ∑ t ∈ R.J, |R.c t|

theorem atom_size (ho : IsOpen D) (hv : IntegrableOn v D)
    (hm : ∀ᵐ t ∂volume.restrict D, |v t| ≤ M)
    (R : Derivative D v) (x : ℝ) (hx : x ∈ R.J) : |R.c x| ≤ 2*M := by
  have ht := (R.atoms x hx).1
  obtain ⟨l,hl,hr⟩ := R.traces ho hv ht
  rw [ae_restrict_iff' ho.measurableSet] at hm
  have bound {F : Filter ℝ} (hF : F ≤ 𝓝 x) :
      ∀ᶠ t in F ⊓ ae (volume : Measure ℝ), |v t| ≤ M := by
    have h := eventually_mem_set.mpr (hF (ho.mem_nhds ht))
    exact ((h.filter_mono inf_le_left).and (hm.filter_mono inf_le_right)).mono
      fun t h => h.2 h.1
  have := leftSide_ne x
  have := rightSide_ne x
  have h1 := le_of_tendsto hl.abs (bound nhdsWithin_le_nhds)
  have h2 := le_of_tendsto hr.abs (bound nhdsWithin_le_nhds)
  rw [Derivative.size,ite_eq_left hx] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem line_control (ho : IsOpen D) (hd : volume D < ∞)
    (hv : IntegrableOn v D) (hm : ∀ᵐ t ∂volume.restrict D, |v t| ≤ M)
    (hM : 0 ≤ M) (ha : 0 < a) (hb : 0 < b) (R : Derivative D v)
    (hi : IntegrableOn (fun x => R.g x) D) :
    ENNReal.ofReal (variation R) ≤ volume D +
      ENNReal.ofReal (costFactor a b M) * griffith D a b v := by
  have hf : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hd.ne
  have hg := (Lp.memLp R.g).integrable_sq.integrableOn (s:=D)
  have hu : (∫ x in D, |R.g x|) ≤ volume.real D + ∫ x in D, (R.g x)^2 := by
    have h := integral_mono hi.abs ((integrable_const (1:ℝ)).add hg)
      (show (fun x => |R.g x|) ≤ (fun _ => (1:ℝ)) + (fun x => (R.g x)^2) by
        intro x
        simp only [Pi.add_apply]
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (R.g x - 1),sq_nonneg (R.g x + 1)])
    simpa only [Pi.add_apply,integral_add (integrable_const (1:ℝ)) hg,setIntegral_const,smul_eq_mul,mul_one] using h
  have hj : ∑ t ∈ R.J, |R.c t| ≤ 2*M*R.J.card := by
    convert Finset.sum_le_sum (s:=R.J) (fun t ht => atom_size ho hv hm R t ht) using 1
    simp [mul_comm]
  let L := ∫ t in D, (R.g t)^2
  have hl : 0 ≤ L := integral_nonneg fun t => sq_nonneg _
  have hr : 0 ≤ (R.J.card:ℝ) := by positivity
  have hA : L ≤ 1/a * (a*L+b*R.J.card) := by
    calc
      _ = 1/a * (a*L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hb.le hr)) (by positivity)
  have hB : 2*M*R.J.card ≤ 2*M/b * (a*L+b*R.J.card) := by
    calc
      _ = 2*M/b * (b*R.J.card) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg ha.le hl)) (by positivity)
  have hP : 0 ≤ costFactor a b M := by unfold costFactor; positivity
  have hQ : 0 ≤ a*L+b*R.J.card := by positivity
  have hV : variation R ≤ volume.real D + costFactor a b M * (a*L+b*R.J.card) := by
    unfold variation costFactor
    rw [add_mul]
    change (∫ t in D, |R.g t|) ≤ volume.real D + L at hu
    linarith
  apply (ENNReal.ofReal_le_ofReal hV).trans
  rw [ENNReal.ofReal_add measureReal_nonneg (mul_nonneg hP hQ),Measure.real,
    ENNReal.ofReal_toReal hd.ne,ENNReal.ofReal_mul hP,R.griffith_eq ho]


variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {e : Body d}

def place (e y : Body d) (t : ℝ) := y + t • e
def portion (U : Set (Body d)) (e y : Body d) := place e y ⁻¹' U
def observed (w : Body d → Body d) (e y : Body d) (t : ℝ) := ⟪w (place e y t),e⟫

theorem place_cont (e : Body d) : Continuous (Function.uncurry (place e)) := by
  unfold Function.uncurry place
  fun_prop

theorem slab_push (he : ‖e‖ = 1) :
    MeasurePreserving (Function.uncurry (place e))
      ((volume.restrict (slab e)).prod volume) volume := by
  have h := (place_cont e).measurable
  refine ⟨h,Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply h hA,Measure.prod_apply (hA.preimage h)]
  have hm := (measurable_const : Measurable (fun _ : Body d => (1:ℝ≥0∞))).indicator hA
  have hx := slab_change he hm
  rw [lintegral_indicator hA, setLIntegral_one] at hx
  refine Eq.trans ?_ hx
  apply lintegral_congr
  intro y
  have hg : MeasurableSet (place e y ⁻¹' A) :=
    hA.preimage ((place_cont e).comp (continuous_const.prodMk continuous_id)).measurable
  change volume (place e y ⁻¹' A) = ∫⁻ t, A.indicator (fun _ => (1:ℝ≥0∞)) (place e y t)
  rw [← setLIntegral_one (μ:=volume),← lintegral_indicator hg]
  apply lintegral_congr
  intro t
  by_cases ht : place e y t ∈ A <;> simp [Set.indicator,ht]

theorem portion_meas (e : Body d) (hU : MeasurableSet U) :
    Measurable (fun y => volume (portion U e y)) :=
  measurable_measure_prodMk_left (hU.preimage (place_cont e).measurable)

theorem volume_portions (he : ‖e‖ = 1) (hU : MeasurableSet U) :
    (∫⁻ y in slab e, volume (portion U e y)) = volume U := by
  have hs := slab_push he
  have hv := hs.measure_preimage hU.nullMeasurableSet
  rw [Measure.prod_apply (hU.preimage hs.measurable)] at hv
  exact hv

theorem max_bound (he : ‖e‖ = 1) (hU : MeasurableSet U)
    (hw : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) :
    ∀ᵐ y ∂volume.restrict (slab e), ∀ᵐ t ∂volume.restrict (portion U e y),
      |observed w e y t| ≤ M := by
  have h := (slab_push he).quasiMeasurePreserving.tendsto_ae.eventually
    ((ae_restrict_iff' hU).mp hw)
  filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy
  have hm : MeasurableSet (portion U e y) :=
    hU.preimage ((place_cont e).comp (continuous_const.prodMk continuous_id)).measurable
  rw [ae_restrict_iff' hm]
  filter_upwards [hy] with t ht hx
  apply (abs_real_inner_le_norm (w (place e y t)) e).trans
  rw [he,mul_one]
  exact ht hx


def Sliced (U : Set (Body d)) (w : Body d → Body d) (e : Body d) : Prop :=
  ∃ G : Body d → ℝ, IntegrableOn G (slab e) ∧
    ∀ᵐ y ∂volume.restrict (slab e),
    ∃ R : Derivative (portion U e y) (observed w e y),
      IntegrableOn (fun t => R.g t) (portion U e y) ∧ variation R ≤ G y

theorem variation_from_cost (he : ‖e‖ = 1) (hU : IsOpen U) (hv : volume U < ∞)
    (hw : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) (hM : 0 ≤ M) (ha : 0 < a) (hb : 0 < b)
    (hc : Controlled U w a b e) : Sliced U w e := by
  obtain ⟨H,hme,hf,hh⟩ := hc
  let L := ENNReal.ofReal (costFactor a b M)
  let G := fun y => volume (portion U e y) + L * H y
  have hm := portion_meas e hU.measurableSet
  have hg : Measurable G := hm.add (measurable_const.mul hme)
  have hfin : (∫⁻ y in slab e, G y) < ∞ := by
    unfold G
    rw [lintegral_add_left hm, volume_portions he hU.measurableSet,lintegral_const_mul _ hme]
    exact ENNReal.add_lt_top.mpr ⟨hv,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩
  refine ⟨fun y => (G y).toReal,integrable_toReal_of_lintegral_ne_top hg.aemeasurable hfin.ne,?_⟩
  filter_upwards [hh,max_bound he hU.measurableSet hw,ae_lt_top hg hfin.ne] with y hy hyM hgy
  obtain ⟨⟨⟨hi,R,hR⟩,_⟩,hcost⟩ := hy
  have hop : IsOpen (portion U e y) :=
    hU.preimage ((place_cont e).comp (continuous_const.prodMk continuous_id))
  have hvol : volume (portion U e y) < ∞ := lt_of_le_of_lt le_self_add hgy
  refine ⟨R,hR,?_⟩
  rw [← ENNReal.ofReal_le_iff_le_toReal hgy.ne]
  exact (line_control hop hvol hi hyM hM ha hb R hR).trans
    (add_le_add le_rfl (mul_le_mul_right hcost _))

theorem test_bound (R : Derivative D v) (hi : IntegrableOn (fun x => R.g x) D)
    (q : Test D) (hq : ∀ t, |q.φ t| ≤ 1) :
    |∫ x in D, v x * q.d x| ≤ variation R := by
  rw [← abs_neg, R.weak q,variation]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hi.abs ?_
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hq t)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun t _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hq t)


variable {φ : Body d → ℝ}

theorem place_iso (he : ‖e‖ = 1) (y : Body d) : Isometry (place e y) := by
  refine Isometry.of_dist_eq fun t u => ?_
  rw [place,place,dist_add_left,dist_eq_norm,← sub_smul,norm_smul,he,mul_one,dist_eq_norm]

def restrictTest (he : ‖e‖ = 1) (hd : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) (ht : tsupport φ ⊆ U) (y : Body d) : Test (portion U e y) := by
  have hl : tsupport (φ ∘ place e y) ⊆ place e y ⁻¹' tsupport φ := by
    exact closure_minimal (fun x hx => subset_tsupport φ hx)
      ((isClosed_tsupport _).preimage (place_iso he y).continuous)
  refine ⟨φ ∘ place e y,fun t => fderiv ℝ φ (place e y t) e,?_,?_,?_,hl.trans (preimage_mono ht)⟩
  · intro t
    have hh : HasDerivAt (place e y) e t := by
      unfold place
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_add y
    exact ((hd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hh)
  · exact ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (place_iso he y).continuous
  exact ((place_iso he y).isClosedEmbedding.isCompact_preimage hc).of_isClosed_subset
    (isClosed_tsupport _) hl

theorem back_integral (he : ‖e‖ = 1) (hU : MeasurableSet U)
    {F : Body d → ℝ} (hi : IntegrableOn F U) :
    (∫ x in U, F x) = ∫ y in slab e, ∫ t in portion U e y, F (place e y t) := by
  have hm := slab_push he
  have hh := hi.integrable_indicator hU
  rw [← integral_indicator hU]
  conv_lhs =>
    rw [← hm.map_eq,integral_map hm.measurable.aemeasurable
      (by rw [hm.map_eq];exact hh.aestronglyMeasurable)]
  refine (integral_prod _ (hm.integrable_comp_of_integrable hh)).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [portion,← integral_indicator (hU.preimage (place_iso he y).continuous.measurable)]
  apply integral_congr_ae
  filter_upwards with t
  change U.indicator F (place e y t) = _
  by_cases h : place e y t ∈ U <;> simp [indicator,h]

def work (U : Set (Body d)) (w : Body d → Body d) (φ : Body d → ℝ) (p q : Body d) :=
  ∫ x in U, ⟪w x,p⟫ * fderiv ℝ φ x q

theorem local_integrable (hw : IntegrableOn w U)
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (p q : Body d) :
    IntegrableOn (fun x => ⟪w x,p⟫ * fderiv ℝ φ x q) U := by
  have hi : IntegrableOn (fun x => ⟪w x,p⟫) U := Integrable.inner_const hw p
  have hf : Continuous (fun x => fderiv ℝ φ x q) :=
    (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact NonLocalLib.Kernel.Slicing.integrable_times_test hi hf (hc.fderiv_apply ℝ q)


def Probe (U : Set (Body d)) (φ : Body d → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ∧ ∀ x, |φ x| ≤ 1

def Diagonal (U : Set (Body d)) (w : Body d → Body d) (e : Body d) : Prop :=
  ∃ C : ℝ, ∀ φ, Probe U φ → |work U w φ e e| ≤ C

theorem direction_bound (he : ‖e‖ = 1) (hU : IsOpen U) (hw : IntegrableOn w U)
    (hs : Sliced U w e) : Diagonal U w e := by
  obtain ⟨G,hG,h⟩ := hs
  refine ⟨∫ y in slab e, G y,?_⟩
  rintro φ ⟨hd,hc,ht,hp⟩
  rw [work,back_integral he hU.measurableSet (local_integrable hw hd hc e e),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hG
  filter_upwards [h] with y hy
  obtain ⟨R,hR,hg⟩ := hy
  rw [Real.norm_eq_abs]
  exact (test_bound R hR (restrictTest he hd hc ht y) (fun t => hp _)).trans hg

theorem smul_work (φ : Body d → ℝ) (u v : Body d) (x y : ℝ) :
    work U w φ (x • u) (y • v) = x*y * work U w φ u v := by
  rw [work,work,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [real_inner_smul_right,map_smul,smul_eq_mul]
  ring

theorem unnormalize {q : Body d} (hne : e ≠ 0) (h : Diagonal U w (direction q e)) :
    Diagonal U w e := by
  obtain ⟨C,hc⟩ := h
  refine ⟨‖e‖ * ‖e‖ * C,fun φ ht => ?_⟩
  have hs : ‖e‖ • direction q e = e := by
    rw [direction,ite_eq_right hne,smul_inv_smul₀ (norm_ne_zero_iff.mpr hne)]
  have hx := smul_work (U:=U) (w:=w) φ (direction q e) (direction q e) ‖e‖ ‖e‖
  rw [hs] at hx
  rw [hx,abs_mul,abs_of_nonneg (mul_self_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hc φ ht) (mul_self_nonneg _)


/-- Component tests for the distributional symmetric gradient, up to
the conventional factor 1/2. No rectifiability or jump hypothesis. -/
def Mixed (U : Set (Body d)) (w : Body d → Body d) (p q : Body d) : Prop :=
  ∃ C : ℝ, ∀ φ, Probe U φ → |work U w φ p q + work U w φ q p| ≤ C

theorem add_left (hw : IntegrableOn w U) (hp : Probe U φ) (p q r : Body d) :
    work U w φ (p+q) r = work U w φ p r + work U w φ q r := by
  rw [work,work,work,← integral_add (local_integrable hw hp.1 hp.2.1 _ _)
    (local_integrable hw hp.1 hp.2.1 _ _)]
  simp_rw [inner_add_right,add_mul]

theorem add_right (hw : IntegrableOn w U) (hp : Probe U φ) (p q r : Body d) :
    work U w φ p (q+r) = work U w φ p q + work U w φ p r := by
  rw [work,work,work,← integral_add (local_integrable hw hp.1 hp.2.1 _ _)
    (local_integrable hw hp.1 hp.2.1 _ _)]
  simp_rw [map_add,mul_add]

variable {p q r : Body d}

theorem Mixed.symm (h : Mixed U w p q) : Mixed U w q p := by
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun φ hp => by rw [add_comm]; exact h φ hp⟩

theorem Mixed.add (hw : IntegrableOn w U) (h : Mixed U w p r) (g : Mixed U w q r) :
    Mixed U w (p+q) r := by
  obtain ⟨C,h⟩ := h
  obtain ⟨L,g⟩ := g
  refine ⟨C+L,fun φ hp => ?_⟩
  rw [add_left hw hp,add_right hw hp,add_add_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h φ hp) (g φ hp))

theorem Mixed.scale (h : Mixed U w p q) (s : ℝ) : Mixed U w (s • p) q := by
  obtain ⟨C,h⟩ := h
  refine ⟨|s| * C,fun φ hp => ?_⟩
  have h₁ := smul_work (U:=U) (w:=w) φ p q s 1
  have h₂ := smul_work (U:=U) (w:=w) φ q p 1 s
  rw [one_smul,mul_one] at h₁
  rw [one_smul,one_mul] at h₂
  rw [h₁,h₂,← mul_add,abs_mul]
  exact mul_le_mul_of_nonneg_left (h φ hp) (abs_nonneg _)

theorem Mixed.zero (q : Body d) : Mixed U w 0 q :=
  ⟨0,fun φ _ => by simp [work]⟩

theorem mixed_polarize (hw : IntegrableOn w U) (hs : Diagonal U w (p+q))
    (hp : Diagonal U w p) (hq : Diagonal U w q) : Mixed U w p q := by
  obtain ⟨A,hs⟩ := hs
  obtain ⟨B,hp⟩ := hp
  obtain ⟨C,hq⟩ := hq
  refine ⟨A+B+C,fun φ ht => ?_⟩
  have h := hs φ ht
  have h₁ := hp φ ht
  have h₂ := hq φ ht
  rw [add_left hw ht,add_right hw ht,add_right hw ht] at h
  rw [abs_le] at h h₁ h₂ ⊢
  constructor <;> linarith

theorem mixed_basis (hw : IntegrableOn w U)
    (B : Module.Basis (Fin d) ℝ (Body d)) (hb : ∀ i, Mixed U w (B i) q) (p : Body d) :
    Mixed U w p q := by
  classical
  have he : ∀ S : Finset (Fin d), Mixed U w (∑ i ∈ S, B.repr p i • B i) q := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (Mixed.zero (U:=U) (w:=w) q)
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact Mixed.add hw ((hb i).scale _) ih
  simpa only [B.sum_repr p] using he Finset.univ

theorem basis_to_bd (hw : IntegrableOn w U)
    (B : Module.Basis (Fin d) ℝ (Body d))
    (h : ∀ i j, Diagonal U w (B i + B j)) : ∀ p q, Mixed U w p q := by
  have h₁ (i) : Diagonal U w (B i) := by
    obtain ⟨C,hc⟩ := h i i
    refine ⟨C/4,fun φ ht => ?_⟩
    have hz := hc φ ht
    rw [← two_smul ℝ,smul_work,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2*2)] at hz
    linarith
  intro p q
  apply mixed_basis hw B _ p
  intro i
  apply Mixed.symm
  apply mixed_basis hw B _ q
  intro j
  exact mixed_polarize hw (h j i) (h₁ j) (h₁ i)


open NonLocalLib.Application.P19Slicing
variable {K β : ℝ} {W f : ℝ → ℝ} {δ : ℕ → ℝ} {z : ℕ → Body d → Body d}

-- claim: P19-t6-4@1
/-- With positive radial moment, the nonlocal hypotheses imply the
uniform displacement bound and an order-zero bound for every mixed
component of the symmetric distributional derivative. This conclusion
is weaker than SBD. -/
theorem bounded_deformation [NeZero d] (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable W) (hJ : ∀ t ∈ Ico (0:ℝ) 1, W t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 β))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ W t)
    (hrm : 0 < radialMass d W)
    (hL : liminf (fun n => (longitudinal hq).potential U (normalization d) W f (δ n) (z n)) atTop < ∞) :
    (∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) ∧ ∀ p r, Mixed U w p r := by
  obtain ⟨ψ,_,hh⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    hv).exists_seq_tendsto_ae
  have hwm : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M := by
    filter_upwards [hh,ae_all_iff.mpr hzM] with x hx hm
    exact le_of_tendsto hx.norm (.of_forall fun n => hm (ψ n))
  have hvol : volume U < ∞ := hb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hvol.ne
  have hi : IntegrableOn w U := hu.integrable (by norm_num)
  obtain ⟨B,hB⟩ := controlled_basis hq hK hj hJ hc hf ha hr ht hU hb hd hdl
    hw hz hu hv hM hzM hp hrm hL
  refine ⟨hwm,basis_to_bd hi B ?_⟩
  intro i j
  obtain ⟨hne,he⟩ := hB i j
  have hs := variation_from_cost (dir_unit hq _) hU hvol hwm hM ha
    (extended hc hf ha hr ht).cap he
  exact unnormalize hne (direction_bound (dir_unit hq _) hU hi hs)

#print axioms atom_size
#print axioms line_control
#print axioms place_cont
#print axioms slab_push
#print axioms portion_meas
#print axioms volume_portions
#print axioms max_bound
#print axioms variation_from_cost
#print axioms test_bound
#print axioms place_iso
#print axioms back_integral
#print axioms local_integrable
#print axioms direction_bound
#print axioms smul_work
#print axioms unnormalize
#print axioms add_left
#print axioms add_right
#print axioms Mixed.symm
#print axioms Mixed.add
#print axioms Mixed.scale
#print axioms Mixed.zero
#print axioms mixed_polarize
#print axioms mixed_basis
#print axioms basis_to_bd
#print axioms bounded_deformation

end NonLocalLib.Application.P19.BoundedDeformation
