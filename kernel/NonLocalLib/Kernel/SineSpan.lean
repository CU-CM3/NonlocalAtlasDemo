module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Approximation by tensor products of sines

The coordinate functions take values in [0,π] and jointly separate points. Multiplication by each cosine preserves the span. Compact support in the open cube makes division by the ground state continuous.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SineSpan

open Set Filter Topology


variable {X I : Type*} [TopologicalSpace X]
    [Fintype I] (a : I → C(X,ℝ))

def wave (k : I → ℤ) : C(X,ℝ) :=
  ⟨fun x => ∏ i, Real.sin (k i * a i x), continuous_finsetProd _ (fun i _ =>
    Real.continuous_sin.comp (continuous_const.mul (a i).continuous))⟩

def cosine (i : I) : C(X,ℝ) :=
  ⟨fun x => Real.cos (a i x),Real.continuous_cos.comp (a i).continuous⟩

def packet := Submodule.span ℝ (Set.range (wave a))

theorem member (k : I → ℤ) : wave a k ∈ packet a := Submodule.subset_span ⟨_,rfl⟩

variable [DecidableEq I]

theorem changed (k : I → ℤ) (j : I) (r : ℤ) (x : X) :
    wave a (Function.update k j r) x =
    Real.sin (r * a j x) * ∏ i ∈ Finset.univ.erase j, Real.sin (k i * a i x) := by
  simp only [wave,ContinuousMap.coe_mk]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

theorem frequency (k : I → ℤ) (j : I) :
    cosine a j * wave a k = (1/2:ℝ) •
      (wave a (Function.update k j (k j+1)) + wave a (Function.update k j (k j-1))) := by
  ext x
  change Real.cos (a j x) * wave a k x = (1/2:ℝ) *
    (wave a (Function.update k j (k j+1)) x + wave a (Function.update k j (k j-1)) x)
  rw [changed,changed]
  have he := changed a k j (k j) x
  rw [Function.update_eq_self] at he
  rw [he,Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,
    Real.sin_add,Real.sin_sub]
  ring

def multipliers : Subalgebra ℝ C(X,ℝ) where
  carrier := {g | ∀ w ∈ packet a, g*w ∈ packet a}
  algebraMap_mem' := by
    intro r w hw
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (packet a).smul_mem _ hw
  add_mem' := by
    intro g r hg hr w hw
    rw [add_mul]
    exact (packet a).add_mem (hg _ hw) (hr _ hw)
  mul_mem' := by
    intro g r hg hr w hw
    rw [mul_assoc]
    exact hg _ (hr _ hw)

theorem cosine_member (j : I) : cosine a j ∈ multipliers a := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩ := hf
    rw [frequency]
    exact (packet a).smul_mem _ ((packet a).add_mem (member a _) (member a _))
  | zero => rw [mul_zero]; exact (packet a).zero_mem
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (packet a).add_mem h₁ h₂
  | smul r _ _ h₁ => rw [mul_smul_comm]; exact (packet a).smul_mem r h₁

theorem approximate [CompactSpace X] [T2Space X] (bounds : ∀ x i, a i x ∈ Icc (0:ℝ) Real.pi)
    (sep : ∀ x y, (∀ i, a i x = a i y) → x = y)
    (f : C(X,ℝ)) (hf : ∀ x ∈ tsupport f, ∀ i, a i x ∈ Ioo (0:ℝ) Real.pi) :
    f ∈ (packet a).topologicalClosure := by
  have hs : (multipliers a).SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := not_forall.mp fun h => hxy (sep x y h)
    exact ⟨cosine a i,⟨_,cosine_member a i,rfl⟩,fun h =>
      hi (Real.strictAntiOn_cos.injOn (bounds x i) (bounds y i) h)⟩
  let u := wave a fun _ => 1
  have hp (x) (h : x ∈ tsupport f) : u x ≠ 0 := by
    change (∏ i, Real.sin ((1:ℤ) * a i x)) ≠ 0
    simp only [Int.cast_one,one_mul]
    exact (Finset.prod_pos (fun i _ => Real.sin_pos_of_mem_Ioo (hf x h i))).ne'
  have hc : Continuous (fun x => f x/u x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ tsupport f
    · exact f.continuous.continuousAt.div u.continuous.continuousAt (hp x h)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy,zero_div]
  let g : C(X,ℝ) := ⟨_,hc⟩
  have he : g*u = f := by
    ext x
    change f x/u x * u x = f x
    by_cases h : x ∈ tsupport f
    · exact div_mul_cancel₀ _ (hp x h)
    rw [image_eq_zero_of_notMem_tsupport h,zero_div,zero_mul]
  have hg : g ∈ (multipliers a).topologicalClosure :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints _ hs g
  rw [← he]
  exact closure_minimal (s := (multipliers a : Set C(X,ℝ)))
    (t := (fun z => z*u) ⁻¹' ((packet a).topologicalClosure : Set C(X,ℝ)))
    (fun z hz => (packet a).le_topologicalClosure (hz _ (member a _)))
    ((packet a).isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)) hg

#print axioms approximate

end NonLocalLib.Kernel.SineSpan
