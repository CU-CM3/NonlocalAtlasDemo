module
public import NonLocalLib.Kernel.ChainDiscrepancy
public import NonLocalLib.Kernel.ChordLength
public import NonLocalLib.Kernel.ChordError
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong local convergence of suitable averages of bond stresses
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)
variable [IsFiniteMeasure μ] [IsFiniteMeasure (volume.restrict U)]
variable {G E : Pair d → ℝ} {W : ℕ → Pair d → ℝ}

theorem chain_strong (H : Law f p a b)
    (hd : ∀ n, 0 < δ n) (hw : ∀ n, Measurable (z n))
    (he : Bound P μ f δ z C) (hr : ∀ᵐ ξ ∂μ, radius ξ ≤ 1)
    (hi : Integrable (fun ξ => (radius ξ)⁻¹) μ)
    (hw' : Measurable w) (ht : Tendsto δ atTop (𝓝 0))
    (hu : ∀ n, Integrable (fun x => ‖z n x - w x‖))
    (hl : Tendsto (fun n => ∫ x, ‖z n x-w x‖) atTop (𝓝 0))
    (hg : MemLp G 2 (μ.prod (volume.restrict U)))
    (hfix : ∀ l : ℕ → ℝ, (∀ n, 0 < l n) → Tendsto l atTop (𝓝 0) →
      Small (μ.prod (volume.restrict U)) (fun n y => chord P (l n) w y - G y)) :
    ∃ mseq : ℕ → ℕ, (∀ n, 0 < mseq n) ∧
      Tendsto (fun n => (mseq n:ℝ)*δ n) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ y, |chainAverage (mseq n) (δ n) (forceAt P p (δ n) (z n)) y -
        2*a*G y| ∂μ.prod (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨mseq,hm,hmt,herr⟩ := choose_length hd ht
    (fun n => integral_nonneg fun x => norm_nonneg _) hl
  have hpos (n : ℕ) : 0 < (mseq n:ℝ)*δ n := mul_pos (by exact_mod_cast hm n) (hd n)
  have ha := chain_small P (U := U) H hd hw he hr hm hmt
  have hc := chord_small P (U := U) hi hw' hw hpos hu herr
  have hs := ha.add ((hc.add (hfix _ hpos hmt)).scale (2*a))
  have hle : μ.prod (volume.restrict U) ≤ μ.prod volume := Measure.prod_mono le_rfl Measure.restrict_le_self
  refine ⟨mseq,hm,hmt,Quadratic.l1
    (fun n => quadratic_mono (quadratic_chain P H hd hw he (hm n) n) hle)
    (hg.const_mul (2*a)) ?_⟩
  exact hs.rewrite (fun n y => by ring)

#print axioms chain_strong

end NonLocalLib.Kernel.BondPassage
