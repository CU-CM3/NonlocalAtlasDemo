module
public import NonLocalLib.Kernel.RecoverLine
public import NonLocalLib.Kernel.TransversePieces
public import NonLocalLib.Kernel.NullOnGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half-ball traces at almost every transversely flat point of any set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {L K σ δ η ε t s u : ℝ} {P : Set E} {z y : Screen e}

variable {k : ℕ} {v : E → ℝ} {M : ℝ}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide)
def lineValues (D : Set E) (v : E → ℝ) (e : E) (z : Screen e) :=
  ∀ t ∈ chord D e z, ∃ l b : ℝ,
    Tendsto (v ∘ point e z) (leftSide t) (𝓝 l) ∧
    Tendsto (v ∘ point e z) (rightSide t) (𝓝 b)

theorem on_graph (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hg : graphControl J e L) (hL : 0 < L)
    (hv : Measurable v) (hi : Integrable v volume) (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, ‖v y‖ ≤ M)
    (hl : ∀ᵐ z ∂volume, lineValues D v e z) :
    ∀ᵐ x ∂surface k E, x ∈ J → x ∈ D → ∀ n, flatAt J x n → ⟪n,e⟫ ≠ 0 →
      ∃ c, capTrace v x n c := by
  have hh := graph_lift_ae hd he hg hL (hl.and
    ((recover_line he hg hL (Or.inl rfl) hv hi hM hb).and
      (recover_line he hg hL (Or.inr rfl) hv hi hM hb)))
  filter_upwards [hh] with x hx hJ hD n hf hn
  obtain ⟨⟨t,z⟩,rfl⟩ := (frame he).surjective x
  rw [frame_apply] at hx hJ hD hf ⊢
  rw [screen_point] at hx
  obtain ⟨h0,hp,hm⟩ := hx hJ
  obtain ⟨l,b,h1,h2⟩ := h0 t hD
  rcases hn.lt_or_gt with hn | hn
  · refine ⟨l,hm t hJ n hf (by linarith) l ?_⟩
    rw [sideAt,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)]; exact h1
  · refine ⟨b,hp t hJ n hf (by linarith) b ?_⟩
    rw [sideAt,ite_eq_left rfl]; exact h2

theorem recover_on_set (J : Set E) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hv : Measurable v) (hi : Integrable v volume) (hM : 0 ≤ M)
    (hb : ∀ᵐ y ∂volume, ‖v y‖ ≤ M)
    (hl : ∀ᵐ z ∂volume, lineValues D v e z) :
    ∀ᵐ x ∂surface k E, x ∈ J → x ∈ D → ∀ n, ‖n‖ = 1 → flatAt J x n →
      ⟪n,e⟫ ≠ 0 → ∃ c, capTrace v x n c := by
  have hh := ae_all_iff.mpr fun i =>
    on_graph hd he (inverse_control J e i) (by positivity) hv hi hM hb hl
  filter_upwards [hh] with x hx hJ hD n hn hf ht
  obtain ⟨i,hi⟩ := on_piece he hn ht hf hJ
  apply hx i hi hD n _ ht
  intro δ hδ
  obtain ⟨ρ,hρ,hf⟩ := hf _ hδ
  exact ⟨ρ,hρ,fun y hy => hf y hy.1⟩

#print axioms on_graph
#print axioms recover_on_set

end NonLocalLib.Kernel.Slicing
