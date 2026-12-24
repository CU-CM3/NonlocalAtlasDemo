module

public import NonLocalLib.Application.E8Collar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · The two domain Sobolev spaces and their duals

Bonforte, Sire and Vázquez (2015), Theorem 7.3, PDF p. 33.

Section 7, p. 28, assumes the extension property for 0 < s < 1.
Use the whole-space comparison (87) and the restriction description
(103)–(104). The two whole-space norms can differ. The domain
H norm is an infimum over every ambient representative agreeing a.e.,
and the W norm uses only the domain and its square in (93).

The input comparison (87) is not derived by Fourier analysis here.
The final specialization takes the Gagliardo norm expressly allowed
in (104), with the geometric extension proved in E8Collar.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Identification
open Real MeasureTheory Filter Set Metric Module E12Energy E6Coercivity E8Collar
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {Ω : Set E} {u v : E → ℝ} {a p : ℝ}

/-- The domain norm is intrinsic. Restricting deletes nonnegative
parts of both the Lp and the difference integral. -/
theorem restriction [SFinite μ] (hs : Space μ p a v) (hp : 0 < p) (Ω : Set E) :
    Space (μ.restrict Ω) p a v ∧ magnitude (μ.restrict Ω) p a v ≤ magnitude μ p a v := by
  have h : μ.restrict Ω ≤ μ := Measure.restrict_le_self
  have hh := Measure.prod_mono h h
  refine ⟨⟨hs.measurable,hs.finite.mono_measure h,hs.seminorm.mono_measure hh⟩,?_⟩
  apply rpow_le_rpow (total_nonneg _ _ _ _) _ (inv_nonneg.mpr hp.le)
  exact add_le_add (integral_mono_measure h
    (Eventually.of_forall fun _ => rpow_nonneg (abs_nonneg _) _) hs.finite)
    (integral_mono_measure hh (Eventually.of_forall (dens_nn _ _ _)) hs.seminorm)

/-- Both norms are invariant under almost-everywhere changes of
representative. The pair measure needs changes in both coordinates. -/
theorem transfer (hu : Measurable u) (hv : Space μ p a v) (h : v =ᵐ[μ] u) :
    Space μ p a u ∧ magnitude μ p a u = magnitude μ p a v := by
  have hf : (fun x => |v x|^p) =ᵐ[μ] (fun x => |u x|^p) := by
    filter_upwards [h] with x hx
    exact congrArg (fun t : ℝ => |t|^p) hx
  have hg : density p a v =ᵐ[μ.prod μ] density p a u := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
    rw [density,density,hx,hy]
  refine ⟨⟨hu,hv.finite.congr hf,hv.seminorm.congr hg⟩,?_⟩
  unfold magnitude total part cost powerMass
  rw [integral_congr_ae hf,integral_congr_ae hg]

theorem localize [SFinite μ] (hu : Measurable u) (hv : Space μ p a v) (hp : 0 < p)
    (h : v =ᵐ[μ.restrict Ω] u) :
    Space (μ.restrict Ω) p a u ∧ magnitude (μ.restrict Ω) p a u ≤ magnitude μ p a v := by
  obtain ⟨hr,hl⟩ := restriction hv hp Ω
  obtain ⟨hs,he⟩ := transfer hu hr h
  exact ⟨hs, he.trans_le hl⟩

abbrev Domain (E : Type*) := (E → ℝ) → Prop
abbrev Size (E : Type*) := (E → ℝ) → ℝ

def lifts (μ : Measure E) (Ω : Set E) (H : Domain E) (u : E → ℝ) :=
  {v | H v ∧ v =ᵐ[μ.restrict Ω] u}

def localized (μ : Measure E) (Ω : Set E) (H : Domain E) : Domain E :=
  fun u => Measurable u ∧ (lifts μ Ω H u).Nonempty

def quotientSize (μ : Measure E) (Ω : Set E) (H : Domain E) (N : Size E) : Size E :=
  fun u => sInf (N '' lifts μ Ω H u)

/-- The two comparisons in (87), with their independent constants. -/
structure Whole (μ : Measure E) (p a : ℝ) (H : Domain E) (N : Size E) (b c : ℝ) : Prop where
  left : 0 < b
  right : 0 < c
  fromH : ∀ v, H v → Space μ p a v ∧ magnitude μ p a v ≤ b * N v
  fromW : ∀ v, Space μ p a v → H v ∧ N v ≤ c * magnitude μ p a v

/-- The bounded extension property in (97), before passing to infima. -/
def Regular (μ : Measure E) (Ω : Set E) (p a D : ℝ) : Prop :=
  0 < D ∧ ∀ u, Space (μ.restrict Ω) p a u →
    ∃ v, v =ᵐ[μ.restrict Ω] u ∧ Space μ p a v ∧
      magnitude μ p a v ≤ D * magnitude (μ.restrict Ω) p a u

variable {H : Domain E} {N : Size E} {b c D : ℝ}

theorem Whole.lower [SFinite μ] (w : Whole μ p a H N b c) (hp : 0 < p)
    (h : localized μ Ω H u) :
    Space (μ.restrict Ω) p a u ∧
    magnitude (μ.restrict Ω) p a u ≤ b * quotientSize μ Ω H N u := by
  have hs (v : E → ℝ) (hv : v ∈ lifts μ Ω H u) :
      Space (μ.restrict Ω) p a u ∧ magnitude (μ.restrict Ω) p a u ≤ b * N v := by
    obtain ⟨h1,h2⟩ := w.fromH v hv.1
    obtain ⟨h3,h4⟩ := localize h.1 h1 hp hv.2
    exact ⟨h3,h4.trans h2⟩
  obtain ⟨v,hv⟩ := h.2
  refine ⟨(hs v hv).1,?_⟩
  rw [mul_comm, ← div_le_iff₀ w.left]
  apply le_csInf (h.2.image N)
  rintro _ ⟨y,hy,rfl⟩
  rw [div_le_iff₀ w.left,mul_comm]
  exact (hs y hy).2

theorem Whole.upper (w : Whole μ p a H N b c) (hr : Regular μ Ω p a D)
    (h : Space (μ.restrict Ω) p a u) :
    localized μ Ω H u ∧
    quotientSize μ Ω H N u ≤ (c*D) * magnitude (μ.restrict Ω) p a u := by
  obtain ⟨v,hv,h1,h2⟩ := hr.2 _ h
  obtain ⟨he,hc⟩ := w.fromW v h1
  have hv' : v ∈ lifts μ Ω H u := ⟨he,hv⟩
  have hb : BddBelow (N '' lifts μ Ω H u) := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have h3 := (w.fromH y hy.1).2
    have hn : 0 ≤ magnitude μ p a y := rpow_nonneg (total_nonneg _ _ _ _) _
    exact nonneg_of_mul_nonneg_right (hn.trans h3) w.left
  refine ⟨⟨h.measurable, v,hv'⟩,?_⟩
  have hi := csInf_le hb (mem_image_of_mem N hv')
  rw [mul_assoc]
  exact hi.trans (hc.trans (mul_le_mul_of_nonneg_left h2 w.right.le))

/-- Representatives of bounded real linear functionals. Values off
the indicated space are irrelevant, and are fixed to zero. -/
def coefficient (X : Domain E) (norm F : Size E) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ u, X u → |F u| ≤ K * norm u

def dual (ν : Measure E) (X : Domain E) (norm : Size E) : Set (Size E) :=
  {F | (∀ u, ¬X u → F u = 0) ∧
    (∀ u v, X u → X v → u =ᵐ[ν] v → F u = F v) ∧
    (∀ u v, X u → X v → F (u+v) = F u + F v) ∧
    (∀ k : ℝ, ∀ u, X u → F (k • u) = k * F u) ∧
    ∃ K, coefficient X norm F K}

omit [NormedAddCommGroup E] in
theorem dual_eq {ν : Measure E} {X Y : Domain E} {N M : Size E} {b c : ℝ}
    (he : X = Y) (hb : 0 < b) (hc : 0 < c)
    (h1 : ∀ u, X u → N u ≤ b * M u) (h2 : ∀ u, Y u → M u ≤ c * N u) :
    dual ν X N = dual ν Y M ∧
    (∀ F K, coefficient X N F K → coefficient Y M F (K*b)) ∧
    (∀ F K, coefficient Y M F K → coefficient X N F (K*c)) := by
  subst Y
  have hL (F K) (h : coefficient X N F K) : coefficient X M F (K*b) := by
    refine ⟨mul_nonneg h.1 hb.le, fun u hu => ?_⟩
    rw [mul_assoc]
    exact (h.2 u hu).trans (mul_le_mul_of_nonneg_left (h1 u hu) h.1)
  have hR (F K) (h : coefficient X M F K) : coefficient X N F (K*c) := by
    refine ⟨mul_nonneg h.1 hc.le, fun u hu => ?_⟩
    rw [mul_assoc]
    exact (h.2 u hu).trans (mul_le_mul_of_nonneg_left (h2 u hu) h.1)
  refine ⟨?_,hL,hR⟩
  ext F
  constructor
  · rintro ⟨hx,hy,hz,hk,K,h⟩
    exact ⟨hx,hy,hz,hk,_,hL F K h⟩
  · rintro ⟨hx,hy,hz,hk,K,h⟩
    exact ⟨hx,hy,hz,hk,_,hR F K h⟩

structure Coincide (μ : Measure E) (Ω : Set E) (p a : ℝ)
    (H : Domain E) (N : Size E) (b c : ℝ) : Prop where
  functions : Space (μ.restrict Ω) p a = localized μ Ω H
  primal1 : ∀ u, localized μ Ω H u →
    magnitude (μ.restrict Ω) p a u ≤ b * quotientSize μ Ω H N u
  primal2 : ∀ u, Space (μ.restrict Ω) p a u →
    quotientSize μ Ω H N u ≤ c * magnitude (μ.restrict Ω) p a u
  functionals :
    dual (μ.restrict Ω) (Space (μ.restrict Ω) p a) (magnitude (μ.restrict Ω) p a) =
      dual (μ.restrict Ω) (localized μ Ω H) (quotientSize μ Ω H N)
  dual1 : ∀ F K, coefficient (Space (μ.restrict Ω) p a) (magnitude (μ.restrict Ω) p a) F K →
    coefficient (localized μ Ω H) (quotientSize μ Ω H N) F (K*b)
  dual2 : ∀ F K, coefficient (localized μ Ω H) (quotientSize μ Ω H N) F K →
    coefficient (Space (μ.restrict Ω) p a) (magnitude (μ.restrict Ω) p a) F (K*c)

theorem compare [SFinite μ] (hp : 0 < p) (hr : Regular μ Ω p a D)
    (w : Whole μ p a H N b c) : Coincide μ Ω p a H N b (c*D) := by
  have hL (u) (hu : localized μ Ω H u) := w.lower hp hu
  have hR (u) (hu : Space (μ.restrict Ω) p a u) := w.upper hr hu
  have he : Space (μ.restrict Ω) p a = localized μ Ω H := by
    funext u
    exact propext ⟨fun hu => (hR u hu).1, fun hu => (hL u hu).1⟩
  have hh := dual_eq (ν := μ.restrict Ω) he w.left (mul_pos w.right hr.1)
    (fun u hu => (hL u (hR u hu).1).2) (fun u hu => (hR u (hL u hu).1).2)
  exact ⟨he,fun u hu => (hL u hu).2,fun u hu => (hR u hu).2,hh.1,hh.2.1,hh.2.2⟩

variable [NormedSpace ℝ E]

-- claim: E8-t7-3@1
/-- Theorem 7.3, taking the whole-space equivalence (87), the extension
property stated at the start of Section 7, and definition (104). -/
theorem sobolev [SFinite μ] (s : ℝ)
    (hr : Regular μ Ω 2 (order E s 2) D)
    (w : Whole μ 2 (order E s 2) H N b c) :
    Coincide μ Ω 2 (order E s 2) H N b (c*D) :=
  compare zero_lt_two hr w

/-- In the Gagliardo realization no comparison constant is lost.
E8Collar supplies the domain extension instead of taking it as input. -/
theorem folded [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] [μ.IsAddHaarMeasure]
    (hΩ : MeasurableSet Ω) {U : Set E} {r : E → E} {d L C s : ℝ}
    (h : Fold μ Ω U r d L C) (hs : s ∈ Ioo (0:ℝ) 1) :
    let a := order E s 2
    ∃ D : ℝ, 0 < D ∧ Coincide μ Ω 2 a (Space μ 2 a) (magnitude μ 2 a) 1 D := by
  intro a
  obtain ⟨D,hD,he⟩ := extension h hs one_lt_two
  have hr : Regular μ Ω 2 a D := by
    refine ⟨hD,?_⟩
    intro u hu
    obtain ⟨v,hv,h1,h2⟩ := he u hu
    exact ⟨v,(ae_restrict_mem hΩ).mono (fun _ hx => hv hx),h1,h2⟩
  have hw : Whole μ 2 a (Space μ 2 a) (magnitude μ 2 a) 1 1 :=
    ⟨one_pos,one_pos,fun _ hv => ⟨hv,by simp⟩,fun _ hv => ⟨hv,by simp⟩⟩
  refine ⟨D,hD,?_⟩
  simpa only [one_mul] using compare zero_lt_two hr hw

#print axioms sobolev
#print axioms folded

end NonLocalLib.Application.E8Identification
