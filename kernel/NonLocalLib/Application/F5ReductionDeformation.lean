module

public import NonLocalLib.Application.F5ReductionChange
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5, derivatives of the deformed extension
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def shell (p : Z) := Real.sqrt (p.2^2+‖p.1‖^2)

def backward (k δ : ℝ) (p : Z) : Z := expandR k δ (shell p) • p

def forward (k δ : ℝ) (p : Z) : Z := stretch k δ (shell p) • p

theorem shell_pos {p : Z} (ht : 0 < p.2) : 0 < shell p := by unfold shell; positivity
theorem shell_nn (p : Z) : 0 ≤ shell p := Real.sqrt_nonneg _
theorem shell_sq (p : Z) : shell p ^ 2 = p.2^2+‖p.1‖^2 :=
  Real.sq_sqrt (by positivity)

theorem shell_cont (n : ℕ) : Continuous (shell (n:=n)) := by unfold shell; fun_prop

theorem shell_scales (p : Z) (hr : 0 ≤ r) : shell (r • p) = r * shell p := by
  apply (sq_eq_sq₀ (shell_nn _) (mul_nonneg hr (shell_nn p))).mp
  rw [shell_sq,mul_pow,shell_sq,Prod.smul_fst,Prod.smul_snd,norm_smul_of_nonneg hr,
    smul_eq_mul,mul_pow,mul_pow,mul_add]

theorem shell_path (ht : 0 < t) (y v : X) :
    HasDerivAt (fun a : ℝ => shell (y+a • v,a))
      ((t + ⟪y+t • v,v⟫)/shell (y+t • v,t)) t := by
  have h : HasDerivAt (fun a : ℝ => y+a • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  convert ((hasDerivAt_pow 2 t).add (HasDerivAt.norm_sq h)).sqrt
    (by dsimp; positivity) using 1
  · rfl
  simp only [shell,Pi.add_apply]
  push_cast
  ring

theorem backward_cont (hk : 0 < k) (hd : 0 < δ) (n : ℕ) :
    Continuous (backward (n:=n) k δ) :=
  ((expand_cont hk hd).comp (shell_cont n)).smul continuous_id

theorem forward_after (hk : 0 < k) (hd : 0 < δ) (p : Z) :
    backward k δ (forward k δ p) = p := by
  rw [forward,backward,shell_scales p (stretch_pos hk hd (shell_nn p)).le,mul_comm]
  change expandR k δ (squeezeR k δ (shell p)) • (stretch k δ (shell p) • p) = p
  rw [expandR,restore_after hk hd (shell_nn p),
    inv_smul_smul₀ (stretch_pos hk hd (shell_nn p)).ne']

#print axioms shell_pos
#print axioms shell_nn
#print axioms shell_sq
#print axioms shell_cont
#print axioms shell_scales
#print axioms shell_path
#print axioms backward_cont
#print axioms forward_after

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def dotZ (p z : Z) := ⟪p.1,z.1⟫ + p.2*z.2
def sqZ (p : Z) := ‖p.1‖^2+p.2^2
def adj (k δ : ℝ) (p z : Z) :=
  expandR k δ (shell p) •
    (z + ((radialR k δ (shell p)-1)*dotZ z p / (shell p)^2) • p)

def velocity (k δ : ℝ) (p z : Z) :=
  expandR k δ (shell p) • z +
    (expandR k δ (shell p) * (radialR k δ (shell p)-1) / shell p *
      (dotZ p z / shell p)) • p

theorem adj_identity (k δ : ℝ) (p z w : Z) :
    dotZ z (velocity k δ p w) = dotZ (adj k δ p z) w := by
  simp only [dotZ,velocity,adj,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    smul_eq_mul,real_inner_smul_left,real_inner_smul_right,inner_add_right,inner_add_left]
  ring

theorem adj_sq (k δ : ℝ) (p z : Z) :
    sqZ (adj k δ p z) =
      expandR k δ (shell p)^2 * (sqZ z + (radialR k δ (shell p)^2-1) *
        (dotZ z p ^ 2 / (shell p)^2)) := by
  let b := radialR k δ (shell p)
  let d := (b-1)*dotZ z p / (shell p)^2
  have h : sqZ (z+d • p) = sqZ z + 2*d*dotZ z p + d^2*(shell p)^2 := by
    rw [shell_sq]
    simp only [sqZ,dotZ,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    ring
  have hh (a : ℝ) (w : Z) : sqZ (a • w) = a^2 * sqZ w := by
    simp only [sqZ,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,mul_add]
  change sqZ (expandR k δ (shell p) • (z+d • p)) = _
  rw [hh,h]
  congr 1
  by_cases h₀ : shell p = 0
  · simp [d,h₀]
  dsimp only [d,b]
  field_simp
  ring

#print axioms adj_identity
#print axioms adj_sq

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def atLift (s : ℝ) (E : Set X) (p : Z) := extensionAt s E p.1 p.2
def fullGrad (s : ℝ) (E : Set X) (p : Z) : Z := (gradX s E p.1 p.2,gradT s E p.1 p.2)

def changedVal (s k δ : ℝ) (E : Set X) (p : Z) := atLift s E (backward k δ p)
def changedGrad (s k δ : ℝ) (E : Set X) (p : Z) :=
  adj k δ p (fullGrad s E (backward k δ p))

theorem height_grows (hk : 0 < k) (hd : 0 < δ) {p : Z} (ht : 0 ≤ p.2) :
    p.2 ≤ (backward k δ p).2 := le_mul_of_one_le_left ht (expand_bounds hk hd _).1

theorem backward_path (hk : 0 < k) (hd : 0 < δ) (ht : 0 < t) (y v : X) :
    HasDerivAt (fun a : ℝ => backward k δ (y+a • v,a))
      (velocity k δ (y+t • v,t) (v,1)) t := by
  have h : HasDerivAt (fun a : ℝ => y+a • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add y
  have h₁ := HasDerivAt.prodMk h (hasDerivAt_id' t)
  have h₂ := (expand_d hk hd (shell_pos (p:=(y+t • v,t)) ht)).comp t (shell_path ht y v)
  convert h₂.smul h₁ using 1
  · rfl
  simp only [Function.comp_apply,velocity,dotZ,mul_one,add_comm t]

theorem changed_line [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ)
    (ht : 0 < t) (E : Set X) (y v : X) :
    HasDerivAt (fun a : ℝ => changedVal s k δ E (y+a • v,a))
      (dotZ (changedGrad s k δ E (y+t • v,t)) (v,1)) t := by
  have ht' := ht.trans_le (height_grows hk hd (p:=(y+t • v,t)) ht.le)
  rw [changedGrad,← adj_identity]
  exact (lift_jet hs ht' E).comp_hasDerivAt
    (f:=fun a : ℝ => backward k δ (y+a • v,a)) t (backward_path hk hd ht y v)

#print axioms height_grows
#print axioms backward_path
#print axioms changed_line

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem adj_bound (hk : 0 < k) (hd : 0 < δ) (p z : Z) :
    sqZ (adj k δ p z) ≤ ((leastR k)⁻¹)^2 * sqZ z := by
  obtain ⟨ha,hb⟩ := ratio_bounds hk hd (shell p)
  have h₁ : radialR k δ (shell p)^2-1 ≤ 0 := by nlinarith
  have h₂ : 0 ≤ sqZ z := by unfold sqZ; positivity
  rw [adj_sq]
  calc
    _ ≤ expandR k δ (shell p)^2 * sqZ z :=
      mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
        (mul_nonpos_of_nonpos_of_nonneg h₁ (by positivity))) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (expand_pos hk hd _).le
      (expand_bounds hk hd _).2 _) h₂

theorem square_components {p : Z} (hm : 0 ≤ M) (h : sqZ p ≤ M^2) :
    ‖p.1‖ ≤ M ∧ |p.2| ≤ M := by
  unfold sqZ at h
  exact ⟨le_of_sq_le_sq (by linarith [sq_nonneg p.2]) hm,
    le_of_sq_le_sq (by rw [sq_abs]; linarith [sq_nonneg ‖p.1‖]) hm⟩

theorem adj_meas {P : Z → Z} (hk : 0 < k) (hd : 0 < δ) (hm : Measurable P) :
    Measurable (fun p => adj k δ p (P p)) := by
  have hr := (shell_cont n).measurable
  have h₁ : Measurable (fun p : Z => expandR k δ (shell p)) :=
    (expand_cont hk hd).measurable.comp hr
  have h₂ : Measurable (fun p : Z => radialR k δ (shell p)) := (radial_meas hk hd).comp hr
  have h₃ : Measurable (fun p => dotZ (P p) p) :=
    (ip_meas hm.fst measurable_fst).add (hm.snd.mul measurable_snd)
  exact h₁.smul (hm.add (((h₂.sub measurable_const).mul h₃ |>.div
    (hr.pow_const 2)).smul measurable_id))

#print axioms adj_bound
#print axioms square_components
#print axioms adj_meas

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem changed_meas (hk : 0 < k) (hd : 0 < δ) (s : ℝ) (E : Set X) :
    Measurable (changedVal s k δ E) ∧ Measurable (changedGrad s k δ E) := by
  have hi := (backward_cont hk hd n).measurable
  obtain ⟨hx,ht⟩ := grad_meas E s
  exact ⟨(lift_meas s E).comp hi,
    adj_meas (P:=fun p => fullGrad s E (backward k δ p)) hk hd ((hx.prodMk ht).comp hi)⟩

theorem changed_size [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ)
    (E : Set X) {p : Z} (ht : 0 < p.2) :
    |changedVal s k δ E p| ≤ liftMass n s :=
  lift_le hs (ht.trans_le (height_grows hk hd ht.le)) E _

theorem changed_slab [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ) (E : Set X)
    (ha : 0 < a) : ∃ N > (0:ℝ), ∀ p : Z, a ≤ p.2 →
      |changedVal s k δ E p| ≤ N ∧
      ‖(changedGrad s k δ E p).1‖ ≤ N ∧ |(changedGrad s k δ E p).2| ≤ N := by
  obtain ⟨M,hM,h⟩ := lift_slab hs E ha
  have hp := least_pos k
  refine ⟨M+(leastR k)⁻¹*(2*M),by positivity,?_⟩
  intro p ht
  have hu := ht.trans (height_grows hk hd (ha.le.trans ht))
  obtain ⟨h₁,h₂,h₃⟩ := h (backward k δ p).1 _ hu
  refine ⟨h₁.trans (le_add_of_nonneg_right (by positivity)),
    square_components (by positivity) ((adj_bound hk hd p _).trans ?_)⟩
  have hb : sqZ (fullGrad s E (backward k δ p)) ≤ (2*M)^2 := by
    have h₂' := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    have h₃' := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at h₃'
    simp only [sqZ,fullGrad]
    nlinarith only [h₂',h₃',sq_nonneg M]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg ((leastR k)⁻¹))).trans
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left hM.le) 2

#print axioms changed_meas
#print axioms changed_size
#print axioms changed_slab

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

def deformed [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ) (E : Set X) : Test n where
  val x t := changedVal s k δ E (x,t)
  dx x t := (changedGrad s k δ E (x,t)).1
  dt x t := (changedGrad s k δ E (x,t)).2
  meas := by
    intro t _
    have hm : Measurable (fun x : X => (x,t)) := measurable_id.prodMk measurable_const
    obtain ⟨h,hg⟩ := changed_meas hk hd s E
    exact ⟨h.comp hm,(hg.comp hm).fst,(hg.comp hm).snd⟩
  line := by
    intro y v t ht
    simpa only [dotZ,mul_one] using changed_line hs hk hd ht E y v
  slab := by
    intro a ha _ _
    obtain ⟨N,hp,hu⟩ := changed_slab hs hk hd E ha
    exact ⟨N,hp,fun x t ht => hu (x,t) ht.1⟩

theorem unchanged (hk : 0 < k) (hd : 0 < δ) (s : ℝ) (E : Set X) {p : Z}
    (hu : 1 ≤ shell p) :
    changedVal s k δ E p = atLift s E p ∧ changedGrad s k δ E p = fullGrad s E p := by
  obtain ⟨he,hr⟩ := expand_outer hk hd hu
  simp [changedVal,changedGrad,backward,adj,he,hr]

theorem deformed_local [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ) (E : Set X) :
    ((deformed hs hk hd E).difference (lifted hs E)).localIn (ball 0 1) := by
  intro x hx t _
  have he : 1 ≤ ‖x‖ := by simpa [mem_ball] using hx
  have hr : 1 ≤ shell (x,t) := by
    have h := shell_sq (x,t)
    simp only at h
    nlinarith [shell_nn (x,t),sq_nonneg t]
  obtain ⟨hv,hg⟩ := unchanged hk hd s E hr
  exact ⟨sub_eq_zero.mpr hv,sub_eq_zero.mpr (congrArg Prod.fst hg),
    sub_eq_zero.mpr (congrArg Prod.snd hg)⟩

#print axioms unchanged
#print axioms deformed_local

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem shell_limit (ht : 0 < t) (x : X) : |shell (x,t)-‖x‖| ≤ t := by
  have h := shell_sq (x,t)
  dsimp only at h
  have hr := shell_pos (p:=(x,t)) ht
  rw [abs_le]
  constructor <;> nlinarith [norm_nonneg x]

theorem displaced (hk : 0 < k) (hd : 0 < δ) (x : X) (ht : 0 < t) :
    ‖(backward k δ (x,t)).1 - preR k δ x‖ ≤
      ((leastR k)⁻¹ + (leastR k)⁻¹) * (backward k δ (x,t)).2 := by
  let z := shell (x,t)
  have hz := shell_nn (x,t)
  have hp : 0 ≤ (leastR k)⁻¹ := (inv_pos.mpr (least_pos _)).le
  have hb : |expandR k δ z| ≤ (leastR k)⁻¹ := by
    rw [abs_of_pos (expand_pos hk hd _)]
    exact (expand_bounds hk hd _).2
  change ‖expandR k δ z • x - expandR k δ ‖x‖ • x‖ ≤ _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (radial_factor (norm_nonneg x) hb (preR_dist hk hd (norm_nonneg x) hz)).trans
    (mul_le_mul_of_nonneg_left ((shell_limit ht x).trans
      (height_grows hk hd (p:=(x,t)) ht.le)) (add_nonneg hp hp))

theorem displaced_height (hk : 0 < k) (hd : 0 < δ) (x : X) :
    Tendsto (fun t => (backward k δ (x,t)).2) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t => (backward k δ (x,t)).2) :=
    ((backward_cont hk hd n).comp (continuous_const.prodMk continuous_id)).snd
  have h := hc.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi (0:ℝ)) |>.tendsto
  simpa [backward] using h

#print axioms shell_limit
#print axioms displaced
#print axioms displaced_height

end NonLocalLib.Application.F5.Reduction

namespace NonLocalLib.Application.F5.Reduction
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open Metric NonLocalLib.Application.F5 NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Control
open NonLocalLib.Application.F5.Blowup NonLocalLib.Application.F5.FlatScale
open scoped RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s t c r R L : ℝ} {E D F B : Set (Space n)}
    {x y v : Space n} {A : ℕ → Set (Space n)} {u : Space n → ℝ}
    {seq : ℕ → ℝ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "pvol" => Measure.prod vol vol

variable {δ q k g d : ℝ}
local notation "Z" => Space n × ℝ
local notation "πx" => Measure.prod vol (volume : Measure ℝ)

variable {a b M : ℝ}

variable {J H : Test n}

theorem deformed_trace [NeZero n] (hs : 0 < s) (hk : 0 < k) (hd : 0 < δ)
    (he : MeasurableSet E) (ha : finiteAction s E) :
    hasTrace s (competitor k δ E) (deformed hs hk hd E) := by
  obtain ⟨K,hK⟩ := moveR_lip hk hd n
  have hu : ∀ᵐ x ∂vol, goodAt s E (preR k δ x) := by
    rw [ae_iff]
    refine le_antisymm (le_trans (measure_mono ?_)
      ((lipschitz_volume vol hK {y | ¬goodAt s E y}).trans ?_)) bot_le
    · exact fun x hx => ⟨preR k δ x,hx,moveR_after hk hd x⟩
    rw [ae_iff.mp (good_points he ha),mul_zero]
  filter_upwards [hu] with x hx
  exact hx.trace hs he (z:=fun t => (backward k δ (x,t)).1) (displaced_height hk hd x)
    (fun t ht => ⟨ht.trans_le (height_grows hk hd (p:=(x,t)) ht.le),displaced hk hd x ht⟩)

theorem controlled_change [NeZero n] (hs : 0 < s) (hs' : s < 1) (hk : 0 < k) (hd : 0 < δ)
    (he : MeasurableSet E) (hm : minimizes s E)
    (hi : Integrable (changeAt s E ((deformed hs hk hd E).difference (lifted hs E))) πx) :
    0 ≤ ∫ p, changeAt s E ((deformed hs hk hd E).difference (lifted hs E)) p ∂πx := by
  obtain ⟨hp,hf⟩ := radial_pair hk hd hs hs' he hm
  have ha : finiteAction s E := fun _ _ => finite hs hs' he hm
  exact variational hs hs' hp hm hf (deformed_trace hs hk hd he ha)
    (deformed_local hs hk hd E) (fun x t ht => changed_size hs hk hd E (p:=(x,t)) ht) hi

#print axioms deformed_trace
#print axioms controlled_change

end NonLocalLib.Application.F5.Reduction
