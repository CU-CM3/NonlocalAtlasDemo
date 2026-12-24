module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10PerimeterCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Application.C10.Average NonLocalLib.Application.C10.Inversion NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.Increment Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

namespace Compact

variable {n : ℕ} {f : Space n → ℝ} {u : ℕ → Space n → ℝ}
  {s M R : ℝ} {A : Set (Space n)}

open NonLocalLib.Application.C10.Derivative NonLocalLib.Application.C10.Lebesgue NonLocalLib.Application.C10.Balls
  NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional

variable {r : ℝ} {a : Space n}

def shrink (a : Space n) (r : ℝ) (x : Space n) := r⁻¹ • (x-a)

theorem shrinkTest (a : Space n) (hr : 0 < r) {φ : Space n → Space n}
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (φ ∘ shrink a r) ∧ HasCompactSupport (φ ∘ shrink a r) := by
  refine ⟨hd.comp (by unfold shrink; fun_prop),?_⟩
  let S := (Homeomorph.addRight (-a)).trans
    (Homeomorph.smul (α:=Space n) (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit)
  have he : shrink a r = S := by funext x; rw [shrink,sub_eq_add_neg]; rfl
  rw [he]
  exact hc.comp_homeomorph S

theorem Khomogeneous (s : ℝ) (hr : 0 < r) (z : Space n) :
    kernel (normalization n s) s (r • z) =
      r^(-(n:ℝ)-s) • kernel (normalization n s) s z := by
  rw [kernelDirect,kernelDirect,norm_smul,Real.norm_of_nonneg hr.le]
  unfold direct
  rw [Real.mul_rpow hr.le (norm_nonneg _),smul_smul,smul_smul]
  congr 1
  have he : r^(-(n:ℝ)-s) = r^(-(n:ℝ)-1-s)*r := by
    rw [← Real.rpow_add_one hr.ne',show -(n:ℝ)-1-s+1 = -(n:ℝ)-s by ring]
  rw [he]
  ring

theorem shrinkDivergence (s : ℝ) (hr : 0 < r) (a : Space n)
    (φ : Space n → Space n) (x : Space n) :
    div s φ (shrink a r x) = r^s * div s (φ ∘ shrink a r) x := by
  let K := kernel (normalization n s) s (E:=Space n)
  let g := trace K (φ ∘ shrink a r) x
  have he (z : Space n) :
      g (r • z) = r^(-(n:ℝ)-s) * trace K φ (shrink a r x) z := by
    have hs : shrink a r (x+r • z) = shrink a r x + z := by
      rw [shrink,shrink,add_sub_right_comm,smul_add,inv_smul_smul₀ hr.ne']
    simp only [g,trace,Function.comp_apply,hs,K,Khomogeneous s hr,real_inner_smul_right]
  have h := volume.integral_comp_smul_of_nonneg g r (hR:=hr.le)
  simp only [he,integral_const_mul,smul_eq_mul,
    show Module.finrank ℝ (Space n) = n by simp [Space]] at h
  rw [Real.rpow_sub hr,Real.rpow_neg hr.le,Real.rpow_natCast] at h
  change _ * div s φ (shrink a r x) = _ * div s (φ ∘ shrink a r) x at h
  field_simp at h
  exact h

#print axioms shrinkDivergence

theorem scaleTest (s : ℝ) (hr : 0 < r) (a : Space n) (φ : Space n → Space n)
    (f : Space n → ℝ) :
    (∫ x, f (a+r • x) * div s φ x) =
      r^(s-(n:ℝ)) * ∫ y, f y * div s (φ ∘ shrink a r) y := by
  let g := fun y => f y * div s (φ ∘ shrink a r) y
  have he (x) : f (a+r • x) * div s φ x = r^s * g (a+r • x) := by
    have hx : shrink a r (a+r • x) = x := by
      rw [shrink,add_sub_cancel_left,inv_smul_smul₀ hr.ne']
    have h := shrinkDivergence s hr a φ (a+r • x)
    rw [hx] at h
    rw [h]
    unfold g
    ring
  simp only [he,integral_const_mul]
  have h := volume.integral_comp_smul_of_nonneg (fun x => g (a+x)) r (hR:=hr.le)
  rw [integral_add_left_eq_self,smul_eq_mul,show Module.finrank ℝ (Space n) = n by simp [Space]] at h
  rw [h,Real.rpow_sub hr,Real.rpow_natCast,div_eq_mul_inv,mul_assoc]

#print axioms scaleTest

variable {E : Set (Space n)} {L : ℝ}

def clipped (E : Set (Space n)) (a : Space n) (r L : ℝ) (x : Space n) :=
  charField (E ∩ ball a (r*L)) (a+r • x)

theorem clippedValue (E : Set (Space n)) (a : Space n) (hr : 0 < r) (L : ℝ) :
    clipped E a r L = charField ({x | a+r • x ∈ E} ∩ ball 0 L) := by
  funext x
  have he : a+r • x ∈ ball a (r*L) ↔ x ∈ ball (0:Space n) L := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_of_nonneg hr.le,mul_lt_mul_iff_right₀ hr,mem_ball_zero_iff]
  by_cases h : a+r • x ∈ E <;> by_cases hx : x ∈ ball (0:Space n) L <;>
    simp [clipped,charField,he,h,hx]

theorem clippedBound (hE : MeasurableSet E) (hr : 0 < r)
    (hD : ∃ D, Polar s (charField (E ∩ ball a (r*L))) D ∧
      D.variation.real univ ≤ M * (r*L)^((n:ℝ)-s))
    (hL : 0 < L) :
    Integrable (clipped E a r L) ∧
      BddAbove (tests s (clipped E a r L)) ∧
      (∫ x, ‖clipped E a r L x‖) + sSup (tests s (clipped E a r L)) ≤
        volume.real (ball (0:Space n) L) + M * L^((n:ℝ)-s) := by
  obtain ⟨D,hD,hv⟩ := hD
  have hb := boundedTests hD
  have h₁ : MeasurableSet {x | a+r • x ∈ E} :=
    (show Measurable (fun x => a+r • x) by fun_prop) hE
  have h₂ := charBound (h₁.inter (show MeasurableSet (ball (0:Space n) L) from measurableSet_ball)).nullMeasurableSet
    inter_subset_right measure_ball_lt_top.ne
  rw [← clippedValue E a hr L] at h₂
  have h₃ : ∀ b ∈ tests s (clipped E a r L), b ≤ M * L^((n:ℝ)-s) := by
    rintro _ ⟨φ,hd,hc,hB,rfl⟩
    obtain ⟨hd',hc'⟩ := shrinkTest a hr hd hc
    have htest : (∫ y, charField (E ∩ ball a (r*L)) y * div s (φ ∘ shrink a r) y)
        ∈ tests s (charField (E ∩ ball a (r*L))) :=
      ⟨_,hd',hc',fun x => hB _,rfl⟩
    unfold clipped
    rw [scaleTest s hr a]
    refine (mul_le_mul_of_nonneg_left ((le_csSup hb.1 htest).trans (hb.2.trans hv))
      (by positivity : 0 ≤ r^(s-(n:ℝ)))).trans_eq ?_
    rw [Real.mul_rpow hr.le hL.le,← neg_sub,Real.rpow_neg hr.le]
    field_simp
  exact ⟨h₂.1,⟨_,h₃⟩,add_le_add h₂.2 (csSup_le (tests_nonempty _ _) h₃)⟩

theorem dilationCompact [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : MeasurableSet E) (hR : 0 < R)
    (hv : ∀ r : ℝ, 0 < r → r < R → ∃ D, Polar s (charField (E ∩ ball a r)) D ∧
      D.variation.real univ ≤ M * r^((n:ℝ)-s)) :
    diskCompact (fun j x => charField E (a + radius j • x)) := by
  intro k φ hφ
  let L := (k:ℝ)+1
  have hL : 0 < L := by unfold L; positivity
  have hr : Tendsto radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (hr.comp hφ.tendsto_atTop).mul_const L
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hR))
  let r := fun j => radius (φ (j+N))
  have hr' (j) : 0 < r j := by unfold r radius; positivity
  have h (j : ℕ) := clippedBound hE (hr' j)
    (hv (r j * L) (mul_pos (hr' j) hL) (hN _ (Nat.le_add_left N j))) hL
  obtain ⟨ψ,hψ,f,_,hl⟩ := compactness (u:=fun j => clipped E a (r j) L) hs hs' h
  refine ⟨fun j => ψ j + N,fun i j hij => Nat.add_lt_add_right (hψ hij) N,f,?_⟩
  have ht' := hl (disk n k) isBounded_ball
  unfold L1On at *
  apply ht'.congr'
  filter_upwards with j
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (disk n k) from measurableSet_ball)] with x hx
  have hx' : x ∈ ball (0:Space n) L :=
    ball_subset_ball (show (k:ℝ) ≤ L by unfold L; linarith) hx
  by_cases hy : a + r (ψ j) • x ∈ E
  · have he := clippedValue E a (hr' (ψ j)) L
    change clipped E a (r (ψ j)) L x - f x = charField E (a+r (ψ j) • x) - f x
    rw [he]
    simp [charField,hy,hx']
  · have he := clippedValue E a (hr' (ψ j)) L
    change clipped E a (r (ψ j)) L x - f x = charField E (a+r (ψ j) • x) - f x
    rw [he]
    simp [charField,hy,hx']

#print axioms dilationCompact

-- claim: C10-t5-8@1
/-- Theorem 5.8, p. 43. Every reduced-boundary point admits a tangent
set. The hypothesis is local finiteness and the defining unit-normal
limit of Definition 4.7, with no compactness assumption on dilations.
All bounded sets share one decreasing sequence of radii. -/
theorem tangent [NeZero n] (hs : 0 < s) (hs' : s < 1)
    (hE : NullMeasurableSet E volume) (hloc : LocallyFinitePerimeter s E)
    {D : VectorMeasure (Space n) (Space n)}
    (hD : RegionPolar s E (ball a 3) D) (ha : ReducedAt D a) :
    ∃ ρ : ℕ → ℝ, (∀ j, 0 < ρ j) ∧ StrictAnti ρ ∧ Tendsto ρ atTop (𝓝[>] 0) ∧
      ∃ F : Set (Space n), MeasurableSet F ∧ ∀ A : Set (Space n), Bornology.IsBounded A →
        L1On (volume.restrict A) (fun j x => charField E (a + ρ j • x)) (charField F) := by
  obtain ⟨B,_,hB,he⟩ := hE.exists_measurable_superset_ae_eq
  obtain ⟨_,M,_,_,h⟩ := decay (n:=n) hs hs'
  obtain ⟨R,hR,hv⟩ := (h B hB ((classLocal he s).mpr hloc) a).2 D
    ((classRegion he s _ _).mpr hD) ha
  have hd := dilationCompact (s:=s) (a:=a) (M:=M) hs hs' hB hR
    (fun r hr hr' => (hv r hr hr').2)
  have hp (j : ℕ) : 0 < radius j := by unfold radius; positivity
  have hmono : StrictAnti radius := by
    intro i j hij
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast
      (Nat.add_lt_add_right hij 1))
  have ht : Tendsto radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hp⟩
  obtain ⟨φ,_,hmono',ht',F,hF,hl⟩ := tangentIndicator hB a radius hmono ht hd
  refine ⟨radius ∘ φ,fun _ => hp _,hmono',ht',F,hF,?_⟩
  intro A hA
  have hc := localAt (u:=fun j x => charField B (a+radius j • x)) (φ:=φ)
    (f:=charField F) hl hA
  unfold L1On at *
  apply hc.congr'
  filter_upwards with j
  have hq : QuasiMeasurePreserving (fun x => a+radius (φ j) • x) volume volume :=
    (measurePreserving_add_left volume a).quasiMeasurePreserving.comp
      (volume.quasiMeasurePreserving_smul (hp _).ne')
  exact eLpNorm_congr_ae (EventuallyEq.sub
    (ae_restrict_of_ae (hq.ae_eq_comp (charEq he))) (EventuallyEq.refl _ _))

#print axioms tangent

end Compact

end NonLocalLib.Application.C10
