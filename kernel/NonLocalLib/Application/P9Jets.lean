module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Set Filter Topology

namespace NonLocalLib.Application.P9.Interior

/-!
# P9 · Taylor estimates uniform on an interior region

We only require differentiability on the open body. A compact subset
contains all the closed bonds around the chosen observation points.
Induction in the target space of continuous linear maps gives a common
modulus at the top derivative without an extra derivative hypothesis.
-/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {V D K : Set E} {R : ℝ}

def jet (n : ℕ) (f : E → F) (x z : E) :=
  (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x (fun _ => z)

def poly (n : ℕ) (f : E → F) (x z : E) (t : ℝ) :=
  ∑ j ∈ Finset.range (n+1), t^j • jet j f x z

theorem jet_zero (f : E → F) (x z : E) : jet 0 f x z = f x := by
  simp [jet,iteratedFDeriv_zero_apply]

theorem poly_init (n : ℕ) (f : E → F) (x z : E) : poly n f x z 0 = f x := by
  rw [poly,Finset.sum_range_succ']
  simp [jet_zero]

theorem jet_step (n : ℕ) (f : E → F) (x z : E) :
    (n+1:ℝ) • jet (n+1) f x z = jet n (fderiv ℝ f) x z z := by
  rw [jet,jet,iteratedFDeriv_succ_apply_right,smul_smul,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  have e : ((n:ℝ)+1) * (((n:ℝ)+1) * (n.factorial:ℝ))⁻¹ = (n.factorial:ℝ)⁻¹ := by
    field_simp
  rw [e]
  rfl

theorem poly_deriv (n : ℕ) (f : E → F) (x z : E) (t : ℝ) :
    HasDerivAt (poly (n+1) f x z) (poly n (fderiv ℝ f) x z t z) t := by
  have e (j : ℕ) :
      HasDerivAt (fun r : ℝ => r^(j+1) • jet (j+1) f x z)
        (t^j • jet j (fderiv ℝ f) x z z) t := by
    have p := ((hasDerivAt_id' t).pow (j+1)).smul_const (jet (j+1) f x z)
    rw [← jet_step,smul_smul,mul_comm]
    simpa only [Nat.cast_succ,Nat.add_sub_cancel,mul_one] using! p
  have h := HasDerivAt.fun_sum (u := Finset.range (n+1)) (fun j _ => e j)
  have p : poly n (fderiv ℝ f) x z t z =
      ∑ j ∈ Finset.range (n+1), t^j • jet j (fderiv ℝ f) x z z := by
    let L := ContinuousLinearMap.apply ℝ F z
    change L (∑ j ∈ Finset.range (n+1), t^j • jet j (fderiv ℝ f) x z) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  rw [p]
  have q : poly (n+1) f x z = fun r : ℝ =>
      (∑ j ∈ Finset.range (n+1), r^(j+1) • jet (j+1) f x z) + f x := by
    funext r
    rw [poly,Finset.sum_range_succ']
    simp only [pow_zero,one_smul,jet_zero]
  rw [q]
  exact h.add_const _

structure Region (V D K : Set E) (R : ℝ) : Prop where
  openBody : IsOpen V
  compact : IsCompact K
  sub : K ⊆ V
  radius : 0 < R
  tube : ∀ x ∈ D, ∀ z, ‖z‖ ≤ R → x+z ∈ K

omit [NormedSpace ℝ E] in
theorem Region.center (S : Region V D K R) {x : E} (hx : x ∈ D) : x ∈ K := by
  simpa using S.tube x hx 0 (by simpa using S.radius.le)

theorem Region.segment (S : Region V D K R) {x z : E} (hx : x ∈ D)
    (hz : ‖z‖ ≤ R) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : x+t • z ∈ K := by
  apply S.tube x hx
  rw [norm_smul_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz

theorem small (S : Region V D K R) (n : ℕ) (hf : ContDiffOn ℝ n f V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r ∈ Ioc (0:ℝ) R, ∀ x ∈ D, ∀ z, ‖z‖ ≤ r → ∀ t ∈ Icc (0:ℝ) 1,
      ‖f (x+t • z) - poly n f x z t‖ ≤ ε * ‖z‖ ^ n := by
  induction n generalizing F with
  | zero =>
    have c := S.compact.uniformContinuousOn_of_continuous (hf.continuousOn.mono S.sub)
    obtain ⟨b,hb,h⟩ := Metric.uniformContinuousOn_iff.mp c ε hε
    refine ⟨min R (b/2),⟨lt_min S.radius (half_pos hb),min_le_left _ _⟩,?_⟩
    intro x hx z hz t ht
    have g := h _ (S.segment hx (hz.trans (min_le_left _ _)) ht) _ (S.center hx) (by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg ht.1]
      exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
        (hz.trans (min_le_right _ _))).trans_lt (half_lt_self hb))
    simpa [poly,jet_zero,dist_eq_norm] using g.le
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen S.openBody] at hf
    obtain ⟨r,j,h⟩ := ih hf.2.2
    refine ⟨r,j,?_⟩
    intro x hx z hz t ht
    let e (u : ℝ) := f (x+u • z) - poly (n+1) f x z u
    let d (u : ℝ) := fderiv ℝ f (x+u • z) z - poly n (fderiv ℝ f) x z u z
    have der (u : ℝ) (hu : u ∈ Icc 0 1) : HasDerivWithinAt e (d u) (Icc 0 1) u := by
      have a : HasDerivAt (fun v : ℝ => x+v • z) z u := by
        simpa using! ((hasDerivAt_id' u).smul_const z).const_add x
      have b := (hf.1 _ (S.sub (S.segment hx (hz.trans j.2) hu))).differentiableAt
        (S.openBody.mem_nhds (S.sub (S.segment hx (hz.trans j.2) hu)))
      exact ((b.hasFDerivAt.comp_hasDerivAt u a).sub (poly_deriv n f x z u)).hasDerivWithinAt
    have bd (u : ℝ) (hu : u ∈ Ico 0 1) : ‖d u‖ ≤ ε * ‖z‖^(n+1) := by
      rw [pow_succ,← mul_assoc]
      exact ((fderiv ℝ f (x+u • z) - poly n (fderiv ℝ f) x z u).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (h x hx z hz u (Ico_subset_Icc_self hu)) (norm_nonneg _))
    have b := norm_image_sub_le_of_norm_deriv_le_segment' der bd t ht
    have e₀ : e 0 = 0 := by simp [e,poly_init]
    rw [e₀,sub_zero,sub_zero] at b
    exact b.trans (mul_le_of_le_one_right (by positivity) ht.2)

#print axioms small



end NonLocalLib.Application.P9.Interior

end
