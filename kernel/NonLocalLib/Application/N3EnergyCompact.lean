module

public import NonLocalLib.Application.N3EnergyBonds
public import NonLocalLib.Application.N3EnergySobolev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Relative compactness in L²((0,1))

Tao, Tian and Du (2017), pp. 286–287, Lemma 3.4.
The fixed profile includes the normalizing constant c in
(6). The proof uses the one-dimensional monotone profile and
a finite common energy bound as specified by the Atlas.
The uniform Poincaré estimate is derived from the profile.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


variable {k : ℝ → ℝ}

/-- The local space (18), using the same primitive convention
as the local variational Neumann equation. -/
def LocalMember (u : Y) : Prop :=
  (∫ x in J, u x) = 0 ∧ ∃ d : ℝ → ℝ, Sobolev u d

theorem norm_identity (u : Y) : ‖u‖^2 = ∫ x in J, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

theorem onBar_limit (u : Y) (h : FirstOrder J (extend u))
    (z : (∫ x in J, extend u x) = 0) : LocalMember u := by
  obtain ⟨d,hd⟩ := first_sobolev h
  obtain ⟨c,hc⟩ := hd.representative
  exact ⟨(integral_congr_ae (extend_on u)).symm.trans z, d, hd.derivative,
    c, (extend_on u).symm.trans hc⟩

-- claim: N3-l3-2@1
/-- Lemma 3.2 in restricted L². The estimate holds for all
positive horizons up to one. -/
theorem uniform_poincare (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 1 < C ∧ ∀ δ ∈ Ioc (0:ℝ) 1, ∀ u : Y, Member k δ u →
      ‖u‖ ^ 2 ≤ C * bilinear J k δ u u := by
  obtain ⟨C,hc,h⟩ := meanPoincare p mono
  refine ⟨C,hc,fun δ hd u hu => ?_⟩
  have t := (trial_cut p hd.1 u).mpr hu
  rw [norm_identity, ← cut_form, ← integral_congr_ae
    (show (fun x => cut u x ^ 2) =ᵐ[μ] (fun x => u x ^ 2) from
      (cut_ae u).mono (fun _ hx => congrArg (fun y : ℝ => y^2) hx))]
  exact h _ hd _ t.square t.outside t.zero t.finite

-- claim: N3-l3-4@1
/-- Lemma 3.4, p. 287. For the one-dimensional scaled profile
(6) and positive horizons tending to zero, a sequence of
mean-zero finite-energy classes with a common finite upper
bound has compact closure in L²((0,1)). Every cluster point
belongs to the local space S₀, including a representative that
is a constant plus the primitive of an L² derivative. The
finite bound follows the Atlas reading of the printed ≤∞. -/
theorem relative_compactness (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (δ : ℕ → ℝ) (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    (u : ℕ → Y) (hu : ∀ n, Member k (δ n) (u n))
    (bound : BddAbove (range (fun n => bilinear J k (δ n) (u n) (u n)))) :
    IsCompact (closure (range u)) ∧
      ∀ v, MapClusterPt v atTop u → LocalMember v := by
  obtain ⟨M,hM⟩ := bound
  have h (n : ℕ) := (trial_cut p (pos n) (u n)).mpr (hu n)
  have ub (n : ℕ) : form J J (cut (u n)) k (δ n) ≤ M := by
    rw [cut_form]
    exact hM ⟨n,rfl⟩
  obtain ⟨compact,cluster⟩ := meanCompact p mono δ pos lim (fun n => cut (u n))
    (fun n => (h n).square) (fun n => (h n).outside) (fun n => (h n).zero)
    (fun n => (h n).finite) ub
  refine ⟨compact_on_bar u compact, fun v hv => ?_⟩
  have ht := hv.continuousAt_comp extend_isometry.continuous.continuousAt
  obtain ⟨derivative,zero,_⟩ := cluster (extend v) ht
  exact onBar_limit v derivative zero

#print axioms uniform_poincare
#print axioms relative_compactness

end NonLocalLib.Application.N3.Energy
