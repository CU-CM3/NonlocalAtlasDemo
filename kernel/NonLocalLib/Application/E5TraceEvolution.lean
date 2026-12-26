module

public import NonLocalLib.Application.E6Elliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · Comparison on the natural trace space

This variant of the mesh comparison uses only finite-trace tests and
constructs its stationary solver. A common exceptional set for all
spatial tests is not required for the time-integrated formulation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5TraceEvolution
open MeasureTheory Filter Set NonLocalLib.Kernel ImplicitFlow OrderGap E5Tests
open scoped RealInnerProductSpace Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m : ℝ}

def Equality (μ : Measure X) (κ : Measure (X × X)) (m : ℝ)
    (u v : X → ℝ) (G : Energy κ) : Prop :=
  ∀ w W, Test κ w W → E6Jump.Trace μ m w → dual μ u w - dual μ v w = -⟪G,W⟫

section
variable {u v w : X → ℝ} {P Q G F : Energy κ}

theorem Equality.monotone (h : Equality μ κ m u v P) (hm : 0 < m)
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hg : Power κ m u G) (hf : Power κ m v F)
    (ht : E6Jump.Trace μ m (pressure m ∘ u)) (hs : E6Jump.Trace μ m (pressure m ∘ v)) : ⟪P,G-F⟫ ≤ 0 := by
  have hw := hg.sub hf
  choose A hA using clip_test hw
  apply le_of_tendsto (clip_limit hw P hA)
  filter_upwards with n
  apply neg_nonneg.mp
  have hi : E6Jump.Trace μ m (trace m u v) := ht.subtract hs hm hg.meas hf.meas
  have hi' : E6Jump.Trace μ m (clip n ∘ trace m u v) := by
    apply hi.dominated hm (hA n).meas zero_le_one
    intro x
    have hz : clip n 0 = 0 := clip_same n (by simpa only [abs_zero] using Nat.cast_nonneg (α := ℝ) n)
    simpa only [hz,sub_zero,one_mul,Function.comp_apply] using clip_diff n (trace m u v x) 0
  rw [← h _ _ (hA n) hi',(hA n).subtract hu hv]
  apply integral_nonneg
  intro x
  have hp : Monotone (clip n) := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  have hz : clip n 0 = 0 := clip_same n (by simpa only [abs_zero] using Nat.cast_nonneg (α := ℝ) n)
  rcases le_total (v x) (u x) with he|he
  · exact mul_nonneg (sub_nonneg.mpr he) (hz.symm.trans_le
      (hp (sub_nonneg.mpr ((pressure_strict hm).monotone he))))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
      ((hp (sub_nonpos.mpr ((pressure_strict hm).monotone he))).trans_eq hz)

theorem Equality.chain (hu : Equality μ κ m u v P) (hv : Equality μ κ m v w Q) :
    Equality μ κ m u w (P+Q) := by
  intro p Z h hi
  rw [inner_add_left]
  linarith only [hu p Z h hi,hv p Z h hi]

theorem Equality.reverse (hu : Equality μ κ m u v P) : Equality μ κ m v u (-P) := by
  intro p Z h hi
  rw [inner_neg_left]
  linarith only [hu p Z h hi]

theorem Equality.zero (μ : Measure X) (κ : Measure (X × X)) (m : ℝ) (u : X → ℝ) :
    Equality μ κ m u u 0 := by
  intro p Z _ _
  simp

end

variable {D : (X → ℝ) → Prop} {a b s t h : ℝ}
    {u v : ℝ → X → ℝ} {f g : X → ℝ} {G F : ℝ → Energy κ} {P Q W : Energy κ}

/-- No monotonicity or comparison estimate is included in the
stationary solvability assumption. -/
def Solvable (μ : Measure X) (κ : Measure (X × X)) (m : ℝ) (D : (X → ℝ) → Prop) :=
  ∀ f, D f → ∀ h : ℝ, 0 < h → ∃ v Z, D v ∧ E6Jump.Step μ κ m h v f Z

def Slice (μ : Measure X) (κ : Measure (X × X)) (m : ℝ) (D : (X → ℝ) → Prop)
    (u : ℝ → X → ℝ) (G : ℝ → Energy κ) (t : ℝ) :=
  D (u t) ∧ Power κ m (u t) (G t) ∧
    E6Jump.Trace μ m (pressure m ∘ u t)

structure Solution (μ : Measure X) (κ : Measure (X × X)) (m : ℝ)
    (D : (X → ℝ) → Prop) (u : ℝ → X → ℝ) (G : ℝ → Energy κ) : Prop where
  finite : ∀ a, 0 ≤ a → Integrable (u a) μ
  continuous : ∀ a, 0 ≤ a → Tendsto (fun s => distance μ (u s) (u a)) (𝓝[>] a) (𝓝 0)
  flux : ∀ s t, 0 < s → s ≤ t → IntegrableOn G (Ioc s t)
  square : ∀ s t, 0 < s → s ≤ t → IntegrableOn (fun r => ‖G r‖^2) (Ioc s t)
  power : ∀ s t, 0 < s → s < t →
    ∀ᵐ r ∂volume.restrict (Ioc s t), Slice μ κ m D u G r
  equation : ∀ s t, 0 < s → s < t → Equality μ κ m (u t) (u s) (∫ r in Ioc s t, G r)

def cost (G : ℝ → Energy κ) (a b : ℝ) := ∫ r in Ioc a b, ‖G r‖^2

structure Error (μ : Measure X) (κ : Measure (X × X)) (m : ℝ) (D : (X → ℝ) → Prop)
    (u : ℝ → X → ℝ) (G : ℝ → Energy κ)
    (a s h : ℝ) (f : X → ℝ) (P : Energy κ) : Prop where
  domain : D f
  finite : Integrable f μ
  equation : Equality μ κ m (u s) f P
  bound : ‖P‖^2 ≤ 2*h*cost G a s

theorem Solution.start (hu : Solution μ κ m D u G) (ha : 0 < a) (hd : D (u a)) (h : ℝ) :
    Error μ κ m D u G a a h (u a) 0 := by
  refine ⟨hd,hu.finite a ha.le,Equality.zero _ _ _ _,?_⟩
  simp [cost]

/-- Compare one implicit step to the weak trajectory. The monotone
pairing is with the new discrete pressure throughout the interval. -/
theorem Solution.advance (hu : Solution μ κ m D u G) (hm : 0 < m)
    (ha : 0 < a) (hs : a ≤ s) (ht : s < t)
    (old : Error μ κ m D u G a s (t-s) f P) (hd : D g)
    (step : E6Jump.Step μ κ m (t-s) g f W) :
    ∃ R, Error μ κ m D u G a t (t-s) g R := by
  have hs' := ha.trans_le hs
  have pair (r : ℝ) (hr : s < r) : Equality μ κ m (u r) g
      (P + (∫ z in Ioc s r, G z) - (t-s) • W) := by
    rw [add_comm P,sub_eq_add_neg]
    exact ((hu.equation s r hs' hr).chain old.equation).chain (show Equality μ κ m g f ((t-s) • W) from step.equation).reverse
  have budget := E5Intervals.budget (hu.flux s t hs' ht.le)
    (hu.square s t hs' ht.le) ht.le P W
  have mon : ∀ᵐ r ∂volume.restrict (Ioc s t),
      ⟪P + (∫ z in Ioc s r, G z) - (t-s) • W, G r - W⟫ ≤ 0 := by
    filter_upwards [hu.power s t hs' ht,ae_restrict_mem measurableSet_Ioc] with r h₁ h₂
    exact (pair r h₂.1).monotone hm (hu.finite r (hs'.trans h₂.1).le) step.finite
      h₁.2.1 step.power h₁.2.2 step.trace
  refine ⟨_,hd,step.finite,pair t ht,(budget mon).trans ?_⟩
  have sum : cost G a s + cost G s t = cost G a t :=
    E5Intervals.split hs ht.le (hu.square a s ha hs) (hu.square s t hs' ht.le)
  rw [← sum,mul_add]
  exact add_le_add old.bound le_rfl

theorem Solution.mesh (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (solve : Solvable μ κ m D) (hm : 0 < m)
    (ha : 0 < a) (du : D (u a)) (dv : D (v a)) (hh : 0 < h) (n : ℕ) :
    ∃ f g P Q, Error μ κ m D u G a (a + n*h) h f P ∧
      Error μ κ m D v F a (a + n*h) h g Q ∧ gap μ f g ≤ gap μ (u a) (v a) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨_,_,_,_,hu.start ha du h,hv.start ha dv h,le_rfl⟩
  | succ n ih =>
    obtain ⟨f,g,P,Q,hu',hv',he⟩ := ih
    obtain ⟨f',Z,df,sf⟩ := solve f hu'.domain h hh
    obtain ⟨g',W,dg,sg⟩ := solve g hv'.domain h hh
    have hs : a ≤ a + n*h := le_add_of_nonneg_right (by positivity)
    have ht : a + n*h < a + (n.succ:ℝ)*h := by
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact lt_add_of_pos_right _ hh
    have heq : a + (n.succ:ℝ)*h - (a + n*h) = h := by rw [Nat.cast_succ]; ring
    have h₁ := hu.advance hm ha hs ht (P := P) (f := f) (g := f') (W := Z)
    have h₂ := hv.advance hm ha hs ht (P := Q) (f := g) (g := g') (W := W)
    rw [heq] at h₁ h₂
    obtain ⟨P',e₁⟩ := h₁ hu' df sf
    obtain ⟨Q',e₂⟩ := h₂ hv' dg sg
    exact ⟨f',g',P',Q',e₁,e₂,(sf.gap sg hm hh hu'.finite hv'.finite).trans he⟩

theorem Error.test (old : Error μ κ m D u G a b h f P)
    {w : X → ℝ} (hw : Test κ w W) (ht : E6Jump.Trace μ m w) :
    |dual μ (u b) w - dual μ f w| ≤ Real.sqrt (2*h*cost G a b) * ‖W‖ := by
  rw [old.equation _ _ hw ht,abs_neg]
  have hp : ‖P‖ ≤ Real.sqrt (2*h*cost G a b) := by
    simpa only [Real.sqrt_sq (norm_nonneg P)] using Real.sqrt_le_sqrt old.bound
  exact (abs_real_inner_le_norm P W).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))

def meshWidth (a b : ℝ) (n : ℕ) := (b-a) * (1 / ((n:ℝ)+1))

theorem mesh_zero (a b : ℝ) :
    Tendsto (meshWidth a b) atTop (𝓝 0) := by
  unfold meshWidth
  simpa only [mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)

theorem error_zero (a b C : ℝ) :
    Tendsto (fun n => Real.sqrt (2*meshWidth a b n*C)) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul,Real.sqrt_zero] using
    (((mesh_zero a b).const_mul 2).mul_const C).sqrt

theorem Solution.slices (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (solve : Solvable μ κ m D) (hm : 0 < m) (ha : 0 < a) (hb : a < b)
    (au : Slice μ κ m D u G a) (av : Slice μ κ m D v F a)
    (bu : Slice μ κ m D u G b) (bv : Slice μ κ m D v F b) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  have hw := bu.2.1.sub bv.2.1
  refine gap_test hm hw (hu.finite b (ha.trans hb).le) (hv.finite b (ha.trans hb).le) ?_
  intro k W hW _
  have hi : E6Jump.Trace μ m (trace m (u b) (v b)) :=
    bu.2.2.subtract bv.2.2 hm bu.2.1.meas bv.2.1.meas
  have hi' : E6Jump.Trace μ m (positive k ∘ trace m (u b) (v b)) := by
    apply hi.dominated hm hW.meas (Nat.cast_nonneg k)
    intro x
    let r := trace m (u b) (v b) x
    rw [Function.comp_apply,abs_of_nonneg (positive_range _ _).1]
    exact (min_le_left _ _).trans (max_le
      (mul_le_mul_of_nonneg_left (le_abs_self r) (Nat.cast_nonneg k)) (by positivity))
  have ht := (((error_zero a b (cost G a b)).add (error_zero a b (cost F a b))).mul_const
    ‖W‖).const_add (gap μ (u a) (v a))
  rw [zero_add,zero_mul,add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards with n
  have hh : 0 < meshWidth a b n :=
    mul_pos (sub_pos.mpr hb) (one_div_pos.mpr (by positivity))
  have last : a + ((n+1:ℕ):ℝ)*meshWidth a b n = b := by
    unfold meshWidth
    rw [Nat.cast_add,Nat.cast_one]
    have h₁ : 0 < (n:ℝ)+1 := by positivity
    field_simp
    ring
  obtain ⟨f,g,P,Q,h₁,h₂,h₃⟩ := hu.mesh hv solve hm ha au.1 av.1 hh (n+1)
  rw [last] at h₁ h₂
  have h₄ := forcing hw h₁.finite h₂.finite k
  linarith only [h₃,h₄,(abs_le.mp (h₁.test hW hi')).2,(abs_le.mp (h₂.test hW hi')).1]

theorem Solution.near (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (ha : 0 ≤ a) {p : ℝ → Prop} (hp : ∀ᶠ r in 𝓝[>] a, p r) :
    ∃ r, a < r ∧ p r ∧ Slice μ κ m D u G r ∧ Slice μ κ m D v F r := by
  obtain ⟨c,hc,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  obtain ⟨s,has,hsc⟩ := exists_between (show a < c from hc)
  have hn : volume (Ioc s c) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsc)).ne'
  obtain ⟨r,hr,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn
    ((hu.power s c (ha.trans_lt has) hsc).and (hv.power s c (ha.trans_lt has) hsc))
  exact ⟨r,has.trans hr.1,hs ⟨has.trans hr.1,hr.2⟩,h₁,h₂⟩

/-- Equation (2.8) for the weak pair-energy formulation with
stationary solvability on a class of regular slices. -/
theorem comparison (hu : Solution μ κ m D u G) (hv : Solution μ κ m D v F)
    (solve : Solvable μ κ m D) (hm : 0 < m) (ha : 0 ≤ a) (hb : a < b) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) := by
  by_contra! he
  obtain ⟨C,h₁,h₂⟩ := exists_between he
  have hb' := (ha.trans_lt hb).le
  have ta := ((hu.continuous a ha).add (hv.continuous a ha)).const_add (gap μ (u a) (v a))
  have tb := ((hu.continuous b hb').add (hv.continuous b hb')).const_add C
  rw [zero_add,add_zero] at ta tb
  obtain ⟨s,has,⟨hs,hs'⟩,su,sv⟩ := hu.near hv ha
    ((ta.eventually (gt_mem_nhds h₁)).and (Ioo_mem_nhdsGT hb))
  obtain ⟨t,hbt,ht,tu,tv⟩ := hu.near hv hb' (tb.eventually (gt_mem_nhds h₂))
  have hs₀ := ha.trans_lt has
  have ht₀ := hb'.trans_lt hbt
  have h₃ := hu.slices hv solve hm hs₀ (hs'.2.trans hbt) su sv tu tv
  have h₄ := perturb (hu.finite s hs₀.le) (hv.finite s hs₀.le)
    (hu.finite a ha) (hv.finite a ha)
  have h₅ := perturb (hu.finite b hb') (hv.finite b hb')
    (hu.finite t ht₀.le) (hv.finite t ht₀.le)
  rw [symmetric μ (u b),symmetric μ (v b)] at h₅
  linarith only [h₃,h₄,h₅,hs,ht]


def Regular (μ : Measure X) (f : X → ℝ) :=
  Integrable f μ ∧ ∃ B > (0:ℝ), E6StepMoment.Cap μ f B

theorem solvable (hm : 0 < m) (hk : κ ≪ μ.prod μ) :
    Solvable μ κ m (Regular μ) := by
  rintro f ⟨hf,B,hB,hf'⟩ h hh
  obtain ⟨u,G,hr⟩ := E6TraceStep.minimize hk hm hh hf hf'
  have hs := E6TraceStep.finite hr hm hh hf
  exact ⟨u,G,⟨hs.finite,B,hB,E6Elliptic.maximum hm hh hB hs hr.meas hf hf'⟩,hs⟩

-- archived version: E5-t2-5@2
/-- Order contraction for the two time-integrated energy equations.
The initial datum need not be bounded. Boundedness of individual slices
is needed at almost every strictly positive time. -/
theorem contraction (hu : Solution μ κ m (Regular μ) u G)
    (hv : Solution μ κ m (Regular μ) v F)
    (hk : κ ≪ μ.prod μ) (hm : 0 < m) (ha : 0 ≤ a) (hb : a < b) :
    gap μ (u b) (v b) ≤ gap μ (u a) (v a) :=
  comparison hu hv (solvable hm hk) hm ha hb

#print axioms contraction

end NonLocalLib.Application.E5TraceEvolution
