module
public import NonLocalLib.Application.P19SectionBorel
public import NonLocalLib.Kernel.SectionNull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · All singular variation is confined to carriers of the sectional jumps
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}

theorem tensor_zero (T : Body d →ₗ[ℝ] Body d →ₗ[ℝ] ℝ)
    (hs : ∀ p q, T p q = T q p)
    (B : Module.Basis (Fin d) ℝ (Body d))
    (h : ∀ i j, B i+B j ≠ 0 → T (B i+B j) (B i+B j) = 0) : T = 0 := by
  have he (i j) : T (B i) (B i) + T (B i) (B j) +
      (T (B j) (B i) + T (B j) (B j)) = 0 := by
    rw [← map_add (T (B i)),← map_add (T (B j)),← T.map_add₂]
    by_cases hh : B i+B j = 0
    · rw [hh,map_zero]
    exact h i j hh
  apply B.ext
  intro i
  apply B.ext
  intro j
  change T (B i) (B j) = 0
  linarith [he i i,he j j,he i j,hs (B i) (B j)]

abbrev unitRay (ξ : Body d) := ‖ξ‖⁻¹ • ξ

def Carries (U : Set (Body d)) (w : Body d → Body d)
    (B : Module.Basis (Fin d) ℝ (Body d)) (J : Set (Body d)) : Prop :=
  ∀ i j, B i + B j ≠ 0 →
    LandsIn U (fun x => ⟪w x,unitRay (B i + B j)⟫) (unitRay (B i + B j)) J

/-- On the complement of J there is no singular variation at all. -/
def Concentrated (h : BD U w) (J : Set (Body d)) : Prop :=
  ∀ p q A, MeasurableSet A → volume A = 0 → Disjoint A J →
    (h.entry p q).totalVariation A = 0

theorem BD.on_null (h : BD U w) (ho : IsOpen U)
    (hs : BasisData U w B) (hj : Carries U w B J)
    (ha : MeasurableSet A) (hz : volume A = 0) (hd : Disjoint A J) :
    h.tensor ho ha = 0 := by
  apply tensor_zero _ (h.tensor_symm ho ha) B
  intro i j hn
  obtain ⟨F,hF⟩ := basis_disintegrate ho h.1 B hs i j hn
  change (bd_of_basis ho h.1 B hs).entry (B i+B j) (B i+B j) A = 0
  rw [(hF A ha).2]
  have hh := F.no_residual (normalized_norm hn) hz (hj i j hn) hd
  exact mul_eq_zero_of_right _ (integral_eq_zero_of_ae hh)

-- claim: P19-t6-8@1
/-- Every carrier of the genuine one-sided sectional jumps captures
all the singular variation. This separates the analytic argument from
the geometric task of proving the inclusion into the ambient jump set. -/
theorem basis_concentration (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (hj : Carries U w B J) :
    Concentrated (bd_of_basis ho hi B hs) J := by
  intro p q A hA hz hd
  rw [SignedMeasure.totalVariation_eq_variation,VectorMeasure.variation_apply_eq_zero hA]
  intro t ht htm
  let h := bd_of_basis ho hi B hs
  have hh := h.on_null ho hs hj htm (measure_mono_null ht hz) (Disjoint.mono_left ht hd)
  change h.tensor ho htm p q = 0
  rw [hh]
  rfl

#print axioms tensor_zero
#print axioms BD.on_null
#print axioms basis_concentration

end NonLocalLib.Application.P19.BoundedDeformation
