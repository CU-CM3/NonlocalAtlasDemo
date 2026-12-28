module

public import NonLocalLib.Application.I6FifthTravel
public import NonLocalLib.Application.I6FifthBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform comparison between shell volume and ray averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

namespace Hub
variable (P : Hub T)

variable {δ K : ℝ}

def floorWt (d : ℕ) := weight d (1/2)

theorem floor_pos (d : ℕ) [NeZero d] : 0 < floorWt d := by
  unfold floorWt weight
  have hd : 0 < d := NeZero.pos d
  positivity

theorem wt_range (d : ℕ) (hδ : δ ∈ Ioc (0:ℝ) 1) {r : ℝ} (hr : r ∈ shell δ) :
    weight d r ∈ Icc (floorWt d) (d:ℝ) := by
  have hs : 1/2 ≤ r := by linarith only [hδ.2,hr.1]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hs _) (Nat.cast_nonneg _),
    mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ ((in_shell hδ hr).1) hr.2)⟩

theorem lower_fibre [NeZero d] {g : Plane d → ℝ} (hg : Continuous g)
    (hp : ∀ x, 0 ≤ g x) (hδ : δ ∈ Ioc (0:ℝ) 1) (z : Plane d) :
    δ * sample g (P.ray δ z) ≤ (2/floorWt d) * P.fibre g z := by
  have hc := hg.comp (P.line z)
  have hi : IntegrableOn (fun r : ℝ => weight d r * g (P.expand r z)) (Icc (0:ℝ) 1) :=
    ((wt_cont d).mul hc).continuousOn.integrableOn_Icc
  have hm : (∫ r in shell δ, weight d r * g (P.expand r z)) ≤ P.fibre g z := by
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall (in_shell hδ))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (wt_nn d ht.1) (hp _)
  have he : floorWt d * (δ/2 * sample g (P.ray δ z)) ≤ P.fibre g z := by
    rw [P.travel g hδ.1,← integral_const_mul]
    apply le_trans _ hm
    apply integral_mono_ae (hc.continuousOn.integrableOn_Icc.const_mul _) (hi.mono_set
      (in_shell hδ))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_right (wt_range d hδ ht).1 (hp _)
  rw [div_mul_eq_mul_div,le_div_iff₀ (floor_pos d)]
  linarith only [he]

theorem upper_fibre {g : Plane d → ℝ} (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (b : Band P K δ) {z : Plane d} (hz : z ∈ frontier (body T)) :
    P.fibre (fun x => mask b.p δ x * g x) z ≤
      ((d:ℝ)*K/2)*δ*sample g (P.ray δ z) := by
  let f := fun r => weight d r * (mask b.p δ (P.expand r z) * g (P.expand r z))
  have hc := hg.comp (P.line z)
  have hf : Continuous f :=
    (wt_cont d).mul (((mask_cont b.p δ).comp (P.line z)).mul hc)
  change (∫ r in Icc (0:ℝ) 1, f r) ≤ _
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (in_shell hδ)
    (f := f) ?_]
  · rw [show (d:ℝ)*K/2*δ*sample g (P.ray δ z) = d*K*(δ/2*sample g (P.ray δ z)) by ring,
      P.travel g hδ.1,← integral_const_mul]
    apply integral_mono_ae hf.continuousOn.integrableOn_Icc
      (hc.continuousOn.integrableOn_Icc.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (wt_range d hδ ht).2 (b.cost _)
      (mask_nn _ _ _) (Nat.cast_nonneg _)) (hp _)
  rintro r ⟨hr,hn⟩
  have hs : r ≤ 1-δ/2 := le_of_not_ge fun ht => hn ⟨ht,hr.2⟩
  have hu : P.radius (P.expand r z) ≤ 1-δ/2 := by
    rw [P.radius_expand hr.1,(P.edge z).mpr hz,mul_one]
    exact hs
  unfold f
  rw [b.zero _ hu,zero_mul,mul_zero]

#print axioms lower_fibre
#print axioms upper_fibre

end Hub

end NonLocalLib.Application.I6.Graded.Fifth
