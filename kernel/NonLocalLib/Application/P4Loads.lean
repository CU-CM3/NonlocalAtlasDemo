module

public import NonLocalLib.Application.P4Constraints
import Mathlib.Tactic.Ring

/-!
# P4 · External work and the two compatibility conditions

Volume data and body data are paired on separate sets. Zero torque
is tested against the skew generators in coordinates. Compatibility
is equivalent to vanishing on all rigid motions.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ}

variable {I Ω : Set V}

/-- Work of a distributed load on a specified part of the body. -/
def loadOn (Ω : Set V) (b : V → V) (v : Fields s) := ∫ x in Ω, ⟪b x, v x⟫

def testable (Ω : Set V) (b : V → V) (v : Fields s) :=
  Integrable (fun x => ⟪b x, v x⟫) (dom Ω)

theorem load_add (hΩ : Ω ⊆ s) (b : V → V) {u v : Fields s}
    (hu : testable Ω b u) (hv : testable Ω b v) :
    loadOn Ω b (u + v) = loadOn Ω b u + loadOn Ω b v := by
  unfold loadOn
  rw [← integral_add hu hv]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_add u v).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hΩ))] with x hx
  rw [hx, Pi.add_apply, inner_add_right]

theorem load_scale (hΩ : Ω ⊆ s) (b : V → V) (t : ℝ) (v : Fields s) :
    loadOn Ω b (t • v) = t * loadOn Ω b v := by
  unfold loadOn
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_smul t v).filter_mono
    (ae_mono (Measure.restrict_mono_set _ hΩ))] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_right]

/-- The work in (24), with body and interaction loads b and g respectively. -/
def freeLoad (I : Set V) (b g : V → V) (v : Fields s) :=
  loadOn (s \ I) b v + loadOn I g v

/-- Existence of the two integrals on the test fields. -/
structure FreeData (s I : Set V) (b g : V → V) : Prop where
  subset : I ⊆ s
  body : ∀ v : Fields s, testable (s \ I) b v
  boundary : ∀ v : Fields s, testable I g v

variable {b g : V → V}

def FreeData.linear (d : FreeData s I b g) : Fields s →ₗ[ℝ] ℝ where
  toFun := freeLoad I b g
  map_add' u v := by
    simp only [freeLoad, load_add sdiff_subset b (d.body u) (d.body v),
      load_add d.subset g (d.boundary u) (d.boundary v)]
    ring
  map_smul' t u := by
    change freeLoad I b g (t • u) = t * freeLoad I b g u
    rw [freeLoad, freeLoad, load_scale sdiff_subset, load_scale d.subset, mul_add]

/-- Translation and rotation moments of the physical data. The second
family has three independent components, written as a skew tensor. -/
def compatible (s I : Set V) (b g : V → V) : Prop :=
  (∀ i : Axis, (∫ x in s \ I, b x i) + (∫ x in I, g x i) = 0) ∧
  (∀ i j : Axis, (∫ x in s \ I, x j * b x i - x i * b x j) +
    (∫ x in I, x j * g x i - x i * g x j) = 0)

theorem load_generator (hb : Bornology.IsBounded s) (hΩ : Ω ⊆ s)
    (b : V → V) (i : Gen) :
    loadOn Ω b (rigidMap hb (Pi.single i 1)) = ∫ x in Ω, ⟪b x, rigidTest i x⟫ := by
  apply integral_congr_ae
  have he := (rigid_mem hb (Pi.single i 1)).coeFn_toLp
  change (rigidMap hb (Pi.single i 1) : V → V) =ᵐ[dom s] rigidField (Pi.single i 1) at he
  rw [rigid_single] at he
  filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono_set _ hΩ))] with x hx
  rw [hx]

theorem forces_components (hb : Bornology.IsBounded s) (hi : I ⊆ s) (b g : V → V) :
    compatible s I b g ↔ ∀ i : Gen, freeLoad I b g (rigidMap hb (Pi.single i 1)) = 0 := by
  simp only [compatible, freeLoad, load_generator hb sdiff_subset, load_generator hb hi]
  constructor
  · rintro ⟨f, m⟩ (i | ⟨i, j⟩)
    · simpa only [rigidTest, inner_axis] using f i
    · simpa only [rigidTest, inner_sub_right, real_inner_smul_right, inner_axis] using m i j
  intro h
  constructor
  · intro i
    simpa only [rigidTest, inner_axis] using h (.inl i)
  · intro i j
    simpa only [rigidTest, inner_sub_right, real_inner_smul_right, inner_axis] using
      h (.inr (i, j))

/-- Compatibility in (24) is exactly the condition for work to descend
through the rigid-motion quotient. -/
theorem compatible_iff (hb : Bornology.IsBounded s) (d : FreeData s I b g) :
    compatible s I b g ↔ ∀ a : Params, freeLoad I b g (rigidMap hb a) = 0 := by
  rw [forces_components hb d.subset]
  refine ⟨?_, fun h i => h (Pi.single i 1)⟩
  intro h a
  change d.linear (rigidMap hb a) = 0
  rw [rigid_span, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  change a i * freeLoad I b g (rigidMap hb (Pi.single i 1)) = 0
  rw [h, mul_zero]

/-- Even before solving, testing equilibrium with rigid translations
and rotations shows the necessity of both conditions. -/
theorem necessary_balance (H : Coefficients s w κ η) (hs : IsConnected s)
    (d : FreeData s I b g) {u : Fields s}
    (solution : ∀ v, work18 w κ η u v = freeLoad I b g v) :
    compatible s I b g := by
  rw [compatible_iff H.rows.bounded d]
  intro a
  rw [← solution, rigid_work H hs]

#print axioms forces_components
#print axioms compatible_iff
#print axioms necessary_balance

end NonLocalLib.Application.P4.Body
