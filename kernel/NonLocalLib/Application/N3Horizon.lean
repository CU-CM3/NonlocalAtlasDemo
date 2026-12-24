module

public import NonLocalLib.Application.N3

/-!
# N3 · Convergence as the real horizon decreases to zero

The real filter permits arbitrary data away from the interval of small
positive horizons. Zero extension identifies the open-interval L² norm
with the norm on the whole line. Functions represent classes up to
Lebesgue-null sets.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory NonLocalLib.Kernel
open Neumann BondScale Set Isotropic

namespace NonLocalLib.Application.N3

local notation "J" => Ioo (0 : ℝ) 1
local notation "H" => Lp ℝ 2 (volume : Measure ℝ)

variable {k f u₀ : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {U : ℝ → H}

/-- Reduce convergence through all positive real horizons to the
mean-zero compactness theorem, allowing loads that vary with the horizon. -/
theorem throughPositive (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (i : MemLp f 2 (volume.restrict J)) (target : LocalSolution f u₀)
    (loads : ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
       ∃ j : ∀ n, MemLp (F (δ n)) 2 (volume.restrict J),
         Tendsto (fun n => (j n).toLp _) atTop (𝓝 (i.toLp f)))
    (sol : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u, ∃ a : Solution k h (F h) u,
      U h = a.square.asLp) :
    Tendsto U (𝓝[>] (0:ℝ)) (𝓝 target.square.asLp) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro δ hδ
  obtain ⟨lim,hpos⟩ := tendsto_nhdsWithin_iff.mp hδ
  have sm := lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((hδ.eventually sol).and (hpos.and sm))
  let τ := fun n : ℕ => δ (n+N)
  have ht (n : ℕ) := hn (n+N) (Nat.le_add_left N n)
  have pos : ∀ n, τ n ∈ Ioc (0:ℝ) 1 := fun n => ⟨(ht n).2.1,(ht n).2.2.le⟩
  have l : Tendsto τ atTop (𝓝 0) := (tendsto_add_atTop_iff_nat N).mpr lim
  choose u a hv using fun n => (ht n).1
  obtain ⟨j,loads'⟩ := loads τ (fun n => (pos n).1) l
  apply (tendsto_add_atTop_iff_nat N).mp
  exact (intervalLimit p mono pos l a target j i loads').congr
    (fun n => (hv n).symm)

#print axioms throughPositive

-- claim: N3-t3-5@1
/-- Theorem 3.5, pp. 287–288. For any given local weak solution of (17)
and any family solving (10) for all sufficiently small positive horizons,
the entire family converges strongly in L². The data are fixed and compatible.
Each nonlocal pair in the energy is inside the interval. -/
theorem fixedLoadLimit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (i : MemLp f 2 (volume.restrict J)) (_zero : (∫ x in J, f x) = 0)
    (target : LocalSolution f u₀)
    (sol : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u, ∃ a : Solution k h f u,
      U h = a.square.asLp) :
    Tendsto U (𝓝[>] (0:ℝ)) (𝓝 target.square.asLp) :=
  throughPositive (F := fun _ => f) p mono i target
    (fun _ _ _ => ⟨fun _ => i,tendsto_const_nhds⟩) sol

#print axioms fixedLoadLimit

-- claim: N3-c3-6@1
/-- Corollary 3.6, pp. 288–289. Substitute the two reflected integrals
of (15) and prove (16) converges to the local weak solution of (17).
The corrected loads converge by the reflection estimate, with no
smoothness condition on the compatible L² right hand side. -/
theorem reflectedHorizonLimit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (i : MemLp f 2 (volume.restrict J)) (zero : (∫ x in J, f x) = 0)
    (target : LocalSolution f u₀)
    (sol : ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ u, ∃ a : Solution k h (ReflectedLoad.corrected k h f) u,
      U h = a.square.asLp) :
    Tendsto U (𝓝[>] (0:ℝ)) (𝓝 target.square.asLp) := by
  refine throughPositive (F := fun h => ReflectedLoad.corrected k h f) p mono i target ?_ sol
  intro δ pos lim
  obtain ⟨j,_,loads⟩ := corrected_sequence p i zero pos lim
  exact ⟨j,loads⟩

#print axioms reflectedHorizonLimit

end NonLocalLib.Application.N3
