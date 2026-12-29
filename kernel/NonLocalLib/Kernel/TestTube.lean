module
public import NonLocalLib.Kernel.CountableFibers
public import NonLocalLib.Kernel.LineProbes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localization by a closed interval strictly inside an open domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

def tube (D : Set E) (e : E) (a b : ℝ) := {z : Screen e | ∀ t ∈ Icc a b, point e z t ∈ D}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tube_open (ho : IsOpen D) (e : E) (a b : ℝ) : IsOpen (tube D e a b) := by
  have hc : Continuous (fun p : Screen e × ℝ => point e p.1 p.2) := by unfold point; fun_prop
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  have hx : ({z} : Set (Screen e)) ×ˢ Icc a b ⊆ (fun p => point e p.1 p.2) ⁻¹' D := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x = z at hx
    subst x
    exact hz t ht
  obtain ⟨U,V,hu,_,hs,ht,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage hc) hx
  exact ⟨U,fun y hy t h' => h (show (y,t) ∈ U ×ˢ V from ⟨hy,ht h'⟩),hu,hs rfl⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rational_tube (ho : IsOpen D) {z : Screen e} {t : ℝ} (ht : t ∈ chord D e z) :
    ∃ a b : ℚ, z ∈ tube D e a b ∧ t ∈ Ioo (a:ℝ) b := by
  have hc : Continuous (point e z) := by unfold point; fun_prop
  obtain ⟨δ,hd,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hc).mem_nhds ht)
  obtain ⟨a,h1,h2⟩ := exists_rat_btwn (sub_lt_self t hd)
  obtain ⟨b,h3,h4⟩ := exists_rat_btwn (lt_add_of_pos_right t hd)
  refine ⟨a,b,?_,h2,h3⟩
  intro x hx
  apply hs
  rw [mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hx.1,hx.2]

def cylinder (e : E) (v : Screen e → ℝ) (f : ℝ → ℝ) (x : E) :=
  v (screenMap e x) * f ⟪e,x⟫

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_val (he : ‖e‖ = 1) (v : Screen e → ℝ) (f : ℝ → ℝ) (z : Screen e) (t : ℝ) :
    cylinder e v f (point e z t) = v z * f t := by
  rw [cylinder,screen_point,height he]

theorem cylinder_support (he : ‖e‖ = 1) (q : Test (Icc a b))
    {v : Screen e → ℝ} (hc : HasCompactSupport v) (hs : tsupport v ⊆ tube D e a b) :
    HasCompactSupport (cylinder e v q.φ) ∧ tsupport (cylinder e v q.φ) ⊆ D := by
  let F (p : Screen e × ℝ) := point e p.1 p.2
  have hm : IsCompact (F '' (tsupport v ×ˢ Icc a b)) :=
    (hc.prod isCompact_Icc).image (show Continuous F by unfold F point; fun_prop)
  have hsub : tsupport (cylinder e v q.φ) ⊆ F '' (tsupport v ×ˢ Icc a b) := by
    apply closure_minimal _ hm.isClosed
    intro x hx
    obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective x
    change cylinder e v q.φ (frame he (t,z)) ≠ 0 at hx
    rw [frame_apply,cylinder_val he] at hx
    rw [frame_apply]
    exact ⟨(z,t),⟨subset_closure (show z ∈ Function.support v from left_ne_zero_of_mul hx),
      q.inside (q.support (right_ne_zero_of_mul hx))⟩,rfl⟩
  refine ⟨hm.of_isClosed_subset (isClosed_tsupport _) hsub,hsub.trans ?_⟩
  rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
  exact hs hz t ht

#print axioms tube_open
#print axioms rational_tube
#print axioms cylinder_val
#print axioms cylinder_support

end NonLocalLib.Kernel.Slicing
