module

public import NonLocalLib.Application.C13Variation
public import NonLocalLib.Application.C13PiolaGradient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal NNReal ContDiff

namespace NonLocalLib.Application.C13.Variation

variable {n : ℕ} {α p s : ℝ}

local notation "E" => Space n

local notation "M" => MatrixSpace n

open NonLocalLib.Application.C13.Piola NonLocalLib.Application.C10.Inversion Metric

variable {U V : Space n → Space n} {A B : Space n → MatrixSpace n}

/-- The principal value for each row and the signed prefactor of
Definition 2.1. The representative A may be arbitrary on a null set. -/
def Represents (s : ℝ) (U : E → E) (A : E → M) :=
  ∀ᵐ x ∂volume, ∀ i, ∃ h : E, Principal x (gradRow s (coord U i) x) h ∧
    ∀ j, A x (i,j) = prefactor n s * h j

/-- The class (6) with an explicit gradient representative. -/
def Admissible (s p : ℝ) (Ω : Set E) (g U : E → E) (A : E → M) :=
  MemLp U (ENNReal.ofReal p) volume ∧ MemLp A (ENNReal.ofReal p) volume ∧
  Represents s U A ∧ U =ᵐ[volume.restrict Ωᶜ] g

def testGradient (s : ℝ) (V : E → E) (x : E) : M :=
  WithLp.toLp 2 (fun ij => Ds s (coord V ij.1) x ij.2)

theorem smooth_rep [NeZero n] (hs : 0 < s) (lt : s < 1)
    (d : ContDiff ℝ ∞ V) (c : HasCompactSupport V) : Represents s V (testGradient s V) := by
  filter_upwards with x
  intro i
  obtain ⟨a,b⟩ := coord_smooth d c i
  exact ⟨_,(smooth_pv hs lt a b x).2,fun _ => rfl⟩

theorem from_bound {X : Type*} [NormedAddCommGroup X] {f : E → X}
    (hp : 1 < p) (i : Integrable f) {K : ℝ} (b : ∀ x, ‖f x‖ ≤ K) :
    MemLp f (ENNReal.ofReal p) volume := by
  have h := zero_lt_one.trans hp
  have nz : ENNReal.ofReal p ≠ 0 := by positivity
  apply (memLp_norm_rpow_iff i.1 nz ENNReal.ofReal_ne_top).mp
  rw [ENNReal.div_self nz ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal h.le,
    memLp_one_iff_integrable]
  have kp := (norm_nonneg _).trans (b 0)
  apply (i.norm.mul_const (K ^ (p-1))).mono'
    (i.norm.aemeasurable.pow_const p).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have e : ‖f x‖ ^ p = ‖f x‖ * ‖f x‖ ^ (p-1) := by
    have q := Real.rpow_add_of_nonneg (norm_nonneg (f x)) (by norm_num : (0:ℝ) ≤ 1)
      (sub_nonneg.mpr hp.le)
    rwa [show 1+(p-1)=p by ring,Real.rpow_one] at q
  rw [e]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (b x)
    (sub_nonneg.mpr hp.le)) (norm_nonneg _)

theorem gradient_info [NeZero n] (hs : 0 < s) (lt : s < 1) (hp : 1 < p)
    (d : ContDiff ℝ ∞ V) (c : HasCompactSupport V) :
    MemLp (testGradient s V) (ENNReal.ofReal p) volume ∧
      ∃ K, ∀ x, ‖testGradient s V x‖ ≤ K := by
  have h (ij : Fin n × Fin n) :
      Integrable (fun x => testGradient s V x ij) ∧ ∃ K, ∀ x, ‖testGradient s V x ij‖ ≤ K := by
    obtain ⟨a,b⟩ := coord_smooth d c ij.1
    obtain ⟨_,_,_,i,B,hB⟩ := smoothGradient hs lt a b
    have bound (x) : ‖testGradient s V x ij‖ ≤ ‖C10.grad s (coord V ij.1) x‖ := by
      change ‖Ds s (coord V ij.1) x ij.2‖ ≤ _
      apply (PiLp.norm_apply_le _ _).trans
      rw [signed_grad hs,norm_neg]
    have m : Continuous (fun x => testGradient s V x ij) := by
      have r := (good_partial hs lt a b (basis ij.2)).smooth.continuous
      simp only [coordinate] at r
      exact r
    exact ⟨i.mono m.aestronglyMeasurable (ae_of_all _ bound),B,fun x => (bound x).trans (hB x)⟩
  choose K k using fun ij => (h ij).2
  constructor
  · exact memLp_piLp_iff.mpr (fun ij => from_bound hp (h ij).1 (k ij))
  refine ⟨Real.sqrt (∑ ij, K ij ^ 2),fun x => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_le_sum (fun ij _ => pow_le_pow_left₀ (norm_nonneg _) (k ij x) _)

theorem shift_rep (u : Represents s U A) (v : Represents s V B) (t : ℝ) :
    Represents s (U+t • V) (A+t • B) := by
  filter_upwards [u,v] with x hu hv
  intro i
  obtain ⟨h,p,q⟩ := hu i
  obtain ⟨g,l,m⟩ := hv i
  have e (y : E) : gradRow s (coord (U+t • V) i) x y =
      gradRow s (coord U i) x y + t • gradRow s (coord V i) x y := by
    simp only [gradRow,coord,Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,
      smul_smul,← add_smul]
    congr 1
    ring
  refine ⟨h + t • g,⟨?_,?_⟩,?_⟩
  · intro r hr
    apply ((p.1 r hr).add ((l.1 r hr).smul t)).congr
    filter_upwards with y
    exact (e y).symm
  · apply (p.2.add (l.2.const_smul t)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [e]
    have j : Integrable (fun y => t • gradRow s (coord V i) x y)
        (volume.restrict (ball x r)ᶜ) := (l.1 r hr).smul t
    rw [integral_add (p.1 r hr) j,integral_smul]
  intro j
  change A x (i,j) + t * B x (i,j) = prefactor n s * (h j + t * g j)
  rw [q,m]
  ring

theorem tails (hs : 0 < s) (h : Represents s U A) :
    ∀ᵐ x ∂volume, ∀ i, ∀ r > 0, IntegrableOn (massRow s (coord U i) x) (ball x r)ᶜ := by
  filter_upwards [h] with x hx
  intro i r hr
  obtain ⟨_,k,_⟩ := hx i
  apply (k.1 r hr).norm.congr
  filter_upwards with y
  rw [gradRow,norm_smul,kernel_norm hs,Real.norm_eq_abs,
    abs_sub_comm (coord U i x),mul_one_div,massRow]

variable {Ω : Set (Space n)} {g : Space n → Space n}

theorem shift [NeZero n] (hs : 0 < s) (lt : s < 1) (hp : 1 < p)
    (u : Admissible s p Ω g U A) (d : ContDiff ℝ ∞ V) (c : HasCompactSupport V)
    (z : ∀ x ∈ Ωᶜ, V x = 0) (o : IsOpen Ω) (t : ℝ) :
    Admissible s p Ω g (U+t • V) (A+t • testGradient s V) := by
  have v : MemLp V (ENNReal.ofReal p) volume := d.continuous.memLp_of_hasCompactSupport c
  refine ⟨u.1.add (v.const_smul _),u.2.1.add ((gradient_info hs lt hp d c).1.const_smul _),
    shift_rep u.2.2.1 (smooth_rep hs lt d c) _,?_⟩
  filter_upwards [ae_restrict_mem o.measurableSet.compl,u.2.2.2] with x hx he
  rw [Pi.add_apply,Pi.smul_apply,z x hx,smul_zero,add_zero,he]

/-- Comparison is only with integrable energies. This avoids giving
an undefined Bochner integral any role in minimality. -/
def Minimizes (W : Density n) (s p : ℝ) (Ω : Set E) (g U : E → E) (A : E → M) :=
  Admissible s p Ω g U A ∧
    ∀ Z C, Admissible s p Ω g Z C → Integrable (fun x => W.W x (Z x,C x)) →
      (∫ x, W.W x (U x,A x)) ≤ ∫ x, W.W x (Z x,C x)

def Equilibrium (W : Density n) (s : ℝ) (Ω : Set E) (U : E → E) (A : E → M) :=
  ∀ V : E → E, ContDiff ℝ ∞ V → HasCompactSupport V → (∀ x ∈ Ωᶜ, V x = 0) →
    Integrable (slopeValue W U V A (testGradient s V)) ∧
      (∫ x, slopeValue W U V A (testGradient s V) x) = 0

variable {W : Density n} {c : ℝ} {a : Space n → ℝ}

theorem finite_energy (h : Regular W p α c a) (hp : 0 < p) (hq : 0 < α)
    (u : MemLp U (ENNReal.ofReal α) volume) (r : MemLp A (ENNReal.ofReal p) volume) :
    Integrable (fun x => W.W x (U x,A x)) := by
  have i := h.integrable.add (((power_int hq u).add (power_int hp r)).const_mul c)
  apply i.mono' (graph h
    (u.aestronglyMeasurable.aemeasurable.prodMk r.aestronglyMeasurable.aemeasurable))
  filter_upwards [h.growth] with x hx
  exact ((le_add_of_nonneg_right (norm_nonneg _)).trans
    (le_add_of_nonneg_right (norm_nonneg _))).trans (hx (U x,A x))

-- claim: C13-t6-2@1
/-- Bellido, Cueto and Mora-Corral (2020), pp. 979–980, Theorem 6.2.
Derive (59) for every smooth compact variation vanishing outside Ω.
The principal values, their linearity, the admissibility of the path,
measurability and the integrable envelope in (60)–(61) are checked.
For α > p this step uses the additional integrability of the minimizer,
leaving the fractional Sobolev embedding to be justified separately. -/
theorem equilibrium [NeZero n] (hs : 0 < s) (lt : s < 1) (hp : 1 < p) (hq : p ≤ α)
    (o : IsOpen Ω) (h : Regular W p α c a) (m : Minimizes W s p Ω g U A)
    (u : MemLp U (ENNReal.ofReal α) volume) :
    Equilibrium W s Ω U A := by
  intro V d k z
  have v : MemLp V (ENNReal.ofReal α) volume := d.continuous.memLp_of_hasCompactSupport k
  obtain ⟨b,L,l⟩ := gradient_info hs lt hp d k
  obtain ⟨K,r⟩ := k.exists_bound_of_continuous d.continuous
  have p₀ := zero_lt_one.trans hp
  exact first_variation h p₀ (p₀.trans_le hq) u v m.1.2.1 b
    (fun x => (r x).trans (le_max_left K L)) (fun x => (l x).trans (le_max_right K L))
    (fun t => m.2 _ _ (shift hs lt hp m.1 d k z o t)
      (finite_energy h p₀ (p₀.trans_le hq) (u.add (v.const_smul t)) (m.1.2.1.add (b.const_smul t))))

-- claim: C13-t6-2@1
/-- For α = p no extra integrability assumption is needed. -/
theorem equal_growth [NeZero n] (hs : 0 < s) (lt : s < 1) (hp : 1 < p)
    (o : IsOpen Ω) (h : Regular W p p c a) (m : Minimizes W s p Ω g U A) :
    Equilibrium W s Ω U A :=
  equilibrium hs lt hp le_rfl o h m m.1.1

#print axioms equilibrium
#print axioms equal_growth

end NonLocalLib.Application.C13.Variation
