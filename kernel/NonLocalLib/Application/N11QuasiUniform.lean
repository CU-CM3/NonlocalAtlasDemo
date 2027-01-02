module

public import NonLocalLib.Application.N11LowerRatios
public import NonLocalLib.Application.N11SpectralOrders
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — a sufficient global hypothesis for two-sided orders

Bound the global ratio of mesh diameters and the volume of the domain.
On fine meshes, require reproduction of constants on an interior ball
of a fixed radius. The center may depend on the mesh. Both bounds use
the assembled matrices and constants chosen before the mesh.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Slicing

variable {d : ℕ} [NeZero d] {s C R Q V : ℝ}

-- claim: N11-t5@2
/-- Matching lower and upper orders in (25)–(26) under explicit extra
hypotheses. The ball condition is only needed when the maximum mesh
diameter is at most R. This works on both sides of s = 1/2. -/
theorem two_sided (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hC : 1 ≤ C)
    (hr : 0 < R) (hq : 0 < Q) (hv : 0 < V) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ),
      ∀ (ι σ : Type) [Fintype ι] [Nonempty ι] [Fintype σ] [LinearOrder σ]
        (hmin h : ℝ) (φ : ι → Space d → ℝ) (m : Triangulation φ (2*s) C hmin h)
        (W : ∀ i, Walls (m.T i) σ) (em : Walls.Matching W),
        h ≤ Q*hmin → volume.real m.body ≤ V → (h ≤ R → ∃ z, Reproduces φ z R) →
        let N := (Fintype.card ι:ℝ)^(2*s/d)
        let H := (h/hmin)^((d:ℝ)-2*s)
        spectralRatio (m.paperMatrix em.interfaces) ∈ Icc (a*H*N) (B*H*N) ∧
        spectralRatio (m.rowScaled em.interfaces) ∈ Icc (a*N) (B*N) := by
  obtain ⟨B,hB,hU⟩ := uniform_ratio_upper hp hs hl hC
  let L := lowerGain d (2*s) C R Q V
  have he : 0 < L := lowerGain_pos d (2*s) (zero_lt_one.trans_le hC) hr hq hv
  let a := L / (1+Q^((d:ℝ)-2*s))
  have ha : 0 < a := by unfold a; positivity
  have hf : a * (1+Q^((d:ℝ)-2*s)) = L := div_mul_cancel₀ _ (by positivity)
  refine ⟨a,ha,B,hB,?_⟩
  intro ι σ _ _ _ _ hmin h φ m W em hQ hV hu N H
  obtain ⟨h₁,h₂⟩ := hU ι σ hmin h φ m W em
  have hc := half_pos (normalizer_pos (d:=d) hp hl)
  obtain ⟨hv₁,hv₂⟩ := m.lower_ratios hp hs hl hc hr hq hv hQ hV hu
  have hn : 0 < N := by
    have h : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
    unfold N
    positivity
  obtain ⟨hm,hm'⟩ := m.identify em.interfaces hp hl
  have hh := m.first.trans_le ((m.bounds (m.select (Classical.arbitrary ι))).1.trans
    (m.bounds _).2)
  have hH : H ≤ Q^((d:ℝ)-2*s) :=
    rpow_le_rpow (div_nonneg hh.le m.first.le) ((div_le_iff₀ m.first).mpr hQ)
      (sub_nonneg.mpr hs.le)
  refine ⟨⟨?_,h₁⟩,⟨?_,h₂⟩⟩
  · rw [hm]
    apply le_trans _ hv₁
    apply mul_le_mul_of_nonneg_right _ hn.le
    exact (mul_le_mul_of_nonneg_left (hH.trans (le_add_of_nonneg_left zero_le_one)) ha.le).trans_eq hf
  unfold spectralRatio
  rw [m.row_spectrum em.interfaces hp hs hl,paperScaled,hm,hm']
  apply le_trans _ hv₂
  apply mul_le_mul_of_nonneg_right _ hn.le
  exact (le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (by positivity))).trans_eq hf

#print axioms two_sided

end NonLocalLib.Application.N11.Critical.Triangulation
