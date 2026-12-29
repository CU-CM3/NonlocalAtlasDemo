module
public import NonLocalLib.Kernel.LineEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite line ends and absence of punctures
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
variable {D : Set ℝ}

def unpunctured (D : Set ℝ) : Prop :=
  ∀ x y r : ℝ, x < r → r < y → Ioo x r ⊆ D → Ioo r y ⊆ D → r ∈ D

theorem short_of_finite (hD : IsOpen D) (hf : (ends D).Finite) (hu : unpunctured D) :
    shortSegments D := by
  filter_upwards [ends_separate hf] with s hs
  intro x hx hy z hz
  by_contra hz'
  have hclosed : IsCompact (Icc x (x+s) ∩ Dᶜ) := isCompact_Icc.inter_right hD.isClosed_compl
  have hne : (Icc x (x+s) ∩ Dᶜ).Nonempty := ⟨z,hz,hz'⟩
  obtain ⟨r,hr,hl⟩ := hclosed.exists_isLeast hne
  obtain ⟨t,ht,hg⟩ := hclosed.exists_isGreatest hne
  have hxr := lt_of_le_of_ne hr.1.1 (fun h => hr.2 (h ▸ hx))
  have hty := lt_of_le_of_ne ht.1.2 (fun h => ht.2 (h.symm ▸ hy))
  have h₁ : Ioo x r ⊆ D := by
    intro u h
    by_contra h'
    exact h.2.not_ge (hl (show u ∈ Icc x (x+s) ∩ Dᶜ from
      ⟨⟨h.1.le,h.2.le.trans hr.1.2⟩,h'⟩))
  have h₂ : Ioo t (x+s) ⊆ D := by
    intro u h
    by_contra h'
    exact h.1.not_ge (hg (show u ∈ Icc x (x+s) ∩ Dᶜ from
      ⟨⟨ht.1.1.trans h.1.le,h.2.le⟩,h'⟩))
  have he : t = r := by
    by_contra hn
    have h := hs t (.inr ⟨ht.2,_,hty,h₂⟩) r (.inl ⟨hr.2,_,hxr,h₁⟩) hn
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hl ht))] at h
    linarith [hl ht]
  subst t
  exact hr.2 (hu x _ r hxr hty h₁ h₂)

#print axioms short_of_finite

end NonLocalLib.Kernel.SliceLimit
