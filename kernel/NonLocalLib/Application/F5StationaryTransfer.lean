module

public import NonLocalLib.Application.F5StationaryShear
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, transport of the divergence definition of perimeter
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K : Set (Space n)}
  {T T₁ T₂ : Space n → Space n} {M₀ M₁ M₂ : Space n → Space n → Space n}

structure Transfer (b : OrthonormalBasis (Fin n) ℝ X) (Ω K : Set X)
    (T : X → X) (M₀ : X → X → X) : Prop where
  cts : Continuous T
  inj : Function.Injective T
  away : ∀ x ∉ K, T x = x
  pull : ∀ V, Regular Ω V → Regular Ω (fun x => M₀ x (V (T x)))
  flux_eq : ∀ E, MeasurableSet E → ∀ V, Regular Ω V →
    flux b (T '' E) V = flux b E (fun x => M₀ x (V (T x)))

theorem id_transfer (b : OrthonormalBasis (Fin n) ℝ X) (Ω K : Set X) :
    Transfer b Ω K id (fun _ v => v) :=
  ⟨continuous_id,Function.injective_id,fun _ _ => rfl,fun _ h => h,fun _ _ _ _ => by simp⟩

theorem Transfer.comp (h₁ : Transfer b Ω K T₁ M₁) (h₂ : Transfer b Ω K T₂ M₂) :
    Transfer b Ω K (T₂ ∘ T₁) (fun x v => M₁ x (M₂ (T₁ x) v)) := by
  refine ⟨h₂.cts.comp h₁.cts,h₂.inj.comp h₁.inj,?_,fun V hV =>
    h₁.pull _ (h₂.pull V hV),?_⟩
  · intro x hx
    rw [Function.comp_apply,h₁.away x hx,h₂.away x hx]
  intro E he V hV
  have hm := he.image_of_continuousOn_injOn h₁.cts.continuousOn h₁.inj.injOn
  rw [Set.image_comp,h₂.flux_eq _ hm _ hV,h₁.flux_eq _ he _ (h₂.pull _ hV)]
  rfl

theorem Transfer.apply (m : Approx b Ω E) (he : MeasurableSet E)
    (hk : IsCompact K) (hs : K ⊆ Ω) (ht : Transfer b Ω K T M₀)
    (hf : WeightFn f) (hh : ∀ x v, ‖v‖ ≤ 1 → ‖M₀ x v‖ ≤ f x) :
    m.total ≤ m.area f := by
  have hm := he.image_of_continuousOn_injOn ht.cts.continuousOn ht.inj.injOn
  refine m.compare _ hm ⟨K,hk,hs,?_⟩ _ ?_
  · intro x hx
    constructor
    · rintro ⟨y,hy,heq⟩
      have he' := ht.inj (heq.trans (ht.away x hx).symm)
      exact he' ▸ hy
    exact fun hy => ⟨x,hy,ht.away x hx⟩
  intro V hv
  change flux b (T '' E) V ≤ _
  rw [ht.flux_eq _ he _ hv.regular]
  exact m.flux_le hf (ht.pull _ hv.regular) (fun x => hh _ _ (hv.bound _))

theorem shear_fixed (hx : x ∉ tsupport f) (e : X) : shear f e x = x := by
  have he : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  simp [shear,he]

theorem cofactor_fixed (hx : x ∉ tsupport f) (e v : X) : cofactor f e x v = v := by
  have he := (notMem_tsupport_iff_eventuallyEq.mp hx).fderiv_eq (𝕜 := ℝ)
  simp [cofactor,he]

theorem transport_support (f : X → ℝ) (e : X) (V : X → X) :
    tsupport (transport f e V) ⊆ tsupport f ∪ tsupport V := by
  apply closure_minimal _ (isClosed_tsupport _ |>.union (isClosed_tsupport _))
  intro x hx
  by_contra hn
  have h : x ∉ tsupport f ∧ x ∉ tsupport V := ⟨fun hh => hn (.inl hh),fun hh => hn (.inr hh)⟩
  have hh : V x = 0 := (notMem_tsupport_iff_eventuallyEq.mp h.2).eq_of_nhds
  apply hx
  rw [transport,shear_fixed h.1,cofactor_fixed h.1,hh]

theorem shear_transfer (b : OrthonormalBasis (Fin n) ℝ X)
    (hk : IsCompact K) (hs : K ⊆ Ω) (hf : ContDiff ℝ 2 f) (hsub : tsupport f ⊆ K)
    (hi : Function.Injective (shear f e)) (hj : ∀ x, 0 ≤ 1+fderiv ℝ f x e) :
    Transfer b Ω K (shear f e) (cofactor f e) := by
  refine ⟨(shear_smooth hf e).continuous,hi,fun _ hx =>
    shear_fixed (fun hh => hx (hsub hh)) _,?_,?_⟩
  · intro V hv
    have hu := transport_support f e V
    have hh := hu.trans (union_subset_union hsub (Subset.rfl))
    exact ⟨transport_smooth hf hv.smooth _,
      (hk.union hv.compact).of_isClosed_subset (isClosed_tsupport _) hh,
      hh.trans (union_subset hs hv.inside)⟩
  intro E he V hv
  have hd := (shear_smooth hf e).differentiable one_ne_zero
  change (∫ y in shear f e '' E, div b V y) = ∫ x in E, div b (transport f e V) x
  rw [integral_image_eq_integral_abs_det_fderiv_smul vol he
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt) hi.injOn]
  apply integral_congr_ae
  filter_upwards with x
  rw [div_transport b hf hv.smooth,shear_det (hf.differentiable (by norm_num) _),
    abs_of_nonneg (hj x),smul_eq_mul]

#print axioms shear_transfer

end NonLocalLib.Application.F5.ClassicalArea
