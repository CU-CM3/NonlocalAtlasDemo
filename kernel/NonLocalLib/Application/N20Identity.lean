module

public import NonLocalLib.Application.N20Contraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Xu–Zikatanov identity in the energy inner product. -/

@[expose] public section
noncomputable section
open Real ContinuousLinearMap
open scoped RealInnerProductSpace
namespace NonLocalLib.Application.N20.XZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

/-- The infimum in (4.4), for the vector v. -/
def minimal (l : List (Block E)) (v : E) := sInf {r | Cost l v r}

/-- The supremum of minimal costs on the unit sphere. -/
def c₀ (l : List (Block E)) := sSup {r | ∃ v, ‖v‖ = 1 ∧ minimal l v = r}

/-- Product (I - P₀) ⋯ (I - Pⱼ) as written, acting from the right. -/
def product : List (Block E) → E →L[ℝ] E
  | [] => 1
  | a :: l => Q a ∘L product l

lemma reverse (l : List (Block E)) : adjoint (sweep l) = product l := by
  induction l with
  | nil => simp [sweep,product]
  | cons a l ih => rw [sweep,product,adjoint_comp,self,ih]

lemma optimal (l : List (Block E)) (span : total l = ⊤) (v : E) :
    Cost l v (minimal l v) ∧ ∃ x, ‖sweep l x‖^2 = ‖x-v‖^2 + minimal l v := by
  obtain ⟨x,rfl⟩ := solve l span v
  obtain ⟨c,h,eq⟩ := witness l x
  have m : minimal l (x - adjoint (sweep l) (sweep l x)) = c := by
    apply IsLeast.csInf_eq
    refine ⟨h,?_⟩
    intro t ht
    have b := lower ht x
    rw [sub_sub_cancel] at b
    linarith
  rw [m]
  exact ⟨h,x,by rw [sub_sub_cancel,eq]⟩

lemma cost_bound {l : List (Block E)} (span : total l = ⊤)
    {v : E} (hv : ‖v‖ = 1) :
    minimal l v ≤ ‖sweep l‖^2/(1-‖sweep l‖^2) := by
  obtain ⟨x,e⟩ := (optimal l span v).2
  have g := norm_sub_le_norm_sub_add_norm_sub x v (0:E)
  rw [sub_zero,sub_zero,hv] at g
  have b := (le_opNorm (sweep l) x).trans (mul_le_mul_of_nonneg_left g (norm_nonneg _))
  have h := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow,e] at h
  let q := ‖sweep l‖^2
  have p : 0 < 1-q := sub_pos.mpr (strict l span)
  apply (le_div_iff₀ p).mpr
  change _ ≤ q
  change ‖x-v‖^2 + minimal l v ≤ q * _ at h
  nlinarith only [mul_le_mul_of_nonneg_right h p.le,sq_nonneg ((1-q)*‖x-v‖ - q)]

lemma reverse_bound {l : List (Block E)} (span : total l = ⊤) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, ‖v‖ = 1 → minimal l v ≤ c) :
    ‖sweep l‖^2 ≤ c / (1+c) := by
  apply squared (by positivity)
  intro v hv
  have lo := lower (optimal l span v).1 ((1+c) • v)
  rw [show (1+c) • v - v = c • v by rw [add_smul,one_smul,add_sub_cancel_left],map_smul,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg hc,hv,mul_one,mul_pow] at lo
  have p : 0 < 1+c := by positivity
  apply (le_div_iff₀ p).mpr
  apply le_of_mul_le_mul_left _ p
  nlinarith only [lo,h v hv]

-- claim: N20-t4-1@1
/-- Theorem 4.1. The list consists of closed subspaces, with no
independence, dimensional restriction or prescribed stable splitting.
The value for the trivial space uses the real empty supremum zero. -/
theorem identity (l : List (Block E)) (span : total l = ⊤) :
    ‖product l‖^2 = 1-1/(1+c₀ l) := by
  rw [← reverse,LinearIsometryEquiv.norm_map]
  let R := {r : ℝ | ∃ v, ‖v‖ = 1 ∧ minimal l v = r}
  have up : ‖sweep l‖^2/(1-‖sweep l‖^2) ∈ upperBounds R := by
    rintro _ ⟨v,hv,rfl⟩
    exact cost_bound span hv
  have b : BddAbove R := ⟨_,up⟩
  have bounds : 0 ≤ c₀ l ∧ c₀ l ≤ ‖sweep l‖^2/(1-‖sweep l‖^2) := by
    change 0 ≤ sSup R ∧ sSup R ≤ _
    rcases R.eq_empty_or_nonempty with empty|ne
    · rw [empty,Real.sSup_empty]
      exact ⟨le_rfl,div_nonneg (sq_nonneg _) (sub_nonneg.mpr (strict l span).le)⟩
    have upper := csSup_le ne up
    obtain ⟨r,hr⟩ := ne
    have g := le_csSup b hr
    obtain ⟨v,hv,rfl⟩ := hr
    exact ⟨(nonnegative (optimal l span v).1).trans g,upper⟩
  have p : 0 < 1+c₀ l := by linarith [bounds.1]
  have lo := reverse_bound span bounds.1 (fun v hv => le_csSup b ⟨v,hv,rfl⟩)
  have h := (le_div_iff₀ (sub_pos.mpr (strict l span))).mp bounds.2
  rw [show 1-1/(1+c₀ l) = c₀ l/(1+c₀ l) by field_simp; ring]
  exact le_antisymm lo ((div_le_iff₀ p).mpr (by nlinarith))

#print axioms identity
end NonLocalLib.Application.N20.XZ
