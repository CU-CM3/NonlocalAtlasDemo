module

public import NonLocalLib.Kernel.SineSpan
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith

/-!
# Odd extension to the ordered chamber

Alternating over the permutation group kills repeated coordinates. On an ordered tuple only the original ordering contributes to data supported in the strictly ordered interior.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SineSpan

open Set Filter Topology Equiv


variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev Cube (I : Type*) := ↥(Icc (0 : I → ℝ) (fun _ => Real.pi))

def proj (i : I) : C(Cube I,ℝ) := ⟨fun u => u.1 i,(continuous_apply i).comp continuous_subtypeVal⟩

omit [Fintype I] [DecidableEq I] in
theorem internal (y : Cube I) (i : I) : proj i y ∈ Icc (0:ℝ) Real.pi := ⟨y.2.1 i,y.2.2 i⟩

def atPerm (y : Cube I) (s : Perm I) : Cube I :=
  ⟨y.1 ∘ s,fun i => y.2.1 (s i),fun i => y.2.2 (s i)⟩

def weight (s : Perm I) : ℝ := ((Perm.sign s : ℤ):ℝ)

def alt (g : C(Cube I,ℝ)) (y : Cube I) : ℝ := ∑ s, weight s * g (atPerm y s)

theorem cancel {y : Cube I} {i j : I} (h : i ≠ j) (he : y.1 i = y.1 j)
    (g : C(Cube I,ℝ)) : alt g y = 0 := by
  let r := Equiv.swap i j
  have hp (s : Perm I) : atPerm y (r*s) = atPerm y s := by
    apply Subtype.ext
    funext k
    change y.1 (Equiv.swap i j (s k)) = y.1 (s k)
    rw [Equiv.swap_apply_def]
    split
    · rename_i e; rw [e,he]
    split
    · rename_i e; rw [e,he]
    rfl
  have hn (s : Perm I) : weight (r*s) = -weight s := by
    simp [weight,r,Perm.sign_mul,Perm.sign_swap h]
  have hh := Equiv.sum_comp (Equiv.mulLeft r) (fun s => weight s*g (atPerm y s))
  change ∑ s, weight (r*s)*g (atPerm y (r*s)) = _ at hh
  simp only [hn,hp,neg_mul,Finset.sum_neg_distrib] at hh
  unfold alt
  linarith

theorem recover [LinearOrder I] {y : Cube I} (hy : Monotone y.1)
    {g : C(Cube I,ℝ)} (hg : ∀ z, g z ≠ 0 → StrictMono z.1) : alt g y = g y := by
  rw [alt,Finset.sum_eq_single 1]
  · have h : atPerm y 1 = y := by apply Subtype.ext; rfl
    simp [weight,h]
  · intro s _ hs
    apply mul_eq_zero_of_right
    by_contra hn
    have hm := hg _ hn
    have hh : StrictMono s := fun i j hij => lt_of_not_ge fun h => (hm hij).not_ge (hy h)
    exact hs (Equiv.ext fun i => (show s i = i from hh.apply_eq))
  simp

theorem alt_bound (g h : C(Cube I,ℝ)) (y : Cube I) :
    ‖alt g y - alt h y‖ ≤ (Fintype.card (Perm I):ℝ) * ‖g-h‖ := by
  rw [alt,alt,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hb (s : Perm I) :
      ‖weight s*g (atPerm y s) - weight s*h (atPerm y s)‖ ≤ ‖g-h‖ := by
    have he : ‖weight s‖ = 1 := by
      rcases Int.units_eq_one_or (Perm.sign s) with e|e <;> simp [weight,e]
    rw [← mul_sub,norm_mul,he,one_mul]
    exact ContinuousMap.norm_coe_le_norm (g-h) (atPerm y s)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i)

#print axioms cancel
#print axioms recover
#print axioms alt_bound

end NonLocalLib.Kernel.SineSpan
