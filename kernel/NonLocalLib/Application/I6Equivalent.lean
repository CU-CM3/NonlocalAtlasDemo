module

public import NonLocalLib.Application.I6Conormal

/-!
# Equality of the fractional and extended optimizers

Use the mixed boundary equation (1.6)–(1.8), with the spectral
realization of its interior equation from Section 2.3. Test the normal
condition against the eigenfunctions to recover the original equation.
For the converse construct a competitor on the entire half-cylinder.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open Set Filter Topology MeasureTheory NonLocalLib.Kernel.Extension
open NonLocalLib.Application.N19.Spectral NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {b : HilbertBasis ℕ ℝ H} {e : ℕ → ℝ} {s : ℝ} {u f : H} {U : ℝ → H}

def Mixed (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (f u : H) (U : ℝ → H) : Prop :=
  HarmonicLift b e s u U ∧ NonLocalLib.Kernel.Extension.Finite s e (coord b u) ∧
  ∀ v : H, NonLocalLib.Kernel.Extension.Finite s e (coord b v) →
    Tendsto (normal s U v) (𝓝[>] 0) (𝓝 (constant s * ⟪f,v⟫))

theorem coeff_basis (b : HilbertBasis ℕ ℝ H) (i n : ℕ) :
    coord b (b i) n = if n = i then 1 else 0 := by
  exact (orthonormal_iff_ite.mp b.orthonormal n i)

theorem finite_basis (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    NonLocalLib.Kernel.Extension.Finite s e (coord b (b i)) := by
  apply summable_of_ne_finset_zero (s := {i})
  intro n hn
  simp only [Finset.mem_singleton] at hn
  simp [coeff_basis, hn]

theorem Mixed.trace (h : Mixed b e s f u U) (hs : s ∈ Ioo (0 : ℝ) 1)
    (he : ∀ n, 0 < e n) : fractional b e s f u := by
  refine ⟨h.2.1, funext fun i => ?_⟩
  have finite := finite_basis b e s i
  have lim := (((normal_identity hs he h.2.1).2.2 U h.1).2.2 (b i) finite).2
  have eq := mul_left_cancel₀ (constant_pos hs).ne'
    (tendsto_nhds_unique lim (h.2.2 _ finite))
  rw [spectralPair, tsum_eq_single i, coeff_basis, ite_eq_left rfl, mul_one,
    real_inner_comm (b i) f] at eq
  · exact eq
  · intro n hn
    simp [coeff_basis, hn]

theorem fractional.lift (h : fractional b e s f u) (hs : s ∈ Ioo (0 : ℝ) 1)
    (he : ∀ n, 0 < e n) : ∃ U, U 0 = u ∧ Mixed b e s f u U := by
  obtain ⟨U, hU, h0⟩ := exists_lift b hs he u
  refine ⟨U, h0, hU, h.1, ?_⟩
  intro v hv
  have pairing : spectralPair b e s u v = ⟪f,v⟫ := by
    rw [spectralPair, h.2, ← b.tsum_inner_mul_inner f v]
    apply tsum_congr
    intro n
    rw [coord, coord, real_inner_comm (b n) f]
  have lim := (((normal_identity hs he h.1).2.2 U hU).2.2 v hv).2
  rwa [pairing] at lim

def MixedOptimal (b : HilbertBasis ℕ ℝ H) (e : ℕ → ℝ) (s : ℝ) (K : Set H)
    (t : H) (μ : ℝ) (U : ℝ → H) (q : H) : Prop :=
  q ∈ K ∧ Mixed b e s q (U 0) U ∧
  ∀ r ∈ K, ∀ V, Mixed b e s r (V 0) V →
    objective t μ (U 0) q ≤ objective t μ (V 0) r

-- claim: I6-t3-12@1
/-- Theorem 3.12, pp. 2, 5–6 and 9. Start from optimal pairs for
the fractional problem and the infinite cylinder with mixed conditions
(1.6)–(1.8), in the Dirichlet eigenbasis of (2.1). The conormal
identity and the constructed lift give equality of feasible traces
for each control. Uniqueness then identifies the controls and states.
No equality of the two solution maps is assumed. -/
theorem identical_optimizers {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)} (hs : s ∈ Ioo (0 : ℝ) 1)
    (pos : 0 < e 0) (first : ∀ n, e 0 ≤ e n)
    {lo hi : Lp ℝ 2 ν} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x)
    {t u z q : Lp ℝ 2 ν} {U : ℝ → Lp ℝ 2 ν} {μ : ℝ} (hμ : 0 < μ)
    (orig : Optimal (fractional b e s) (ContinuousLinearMap.id ℝ _) (boxOf ν lo hi) t μ u z)
    (ext : MixedOptimal b e s (boxOf ν lo hi) t μ U q) :
    z = q ∧ U 0 = u := by
  have he (n : ℕ) := pos.trans_le (first n)
  have also : Optimal (fractional b e s) (ContinuousLinearMap.id ℝ _) (boxOf ν lo hi)
      t μ (U 0) q := by
    refine ⟨ext.1, ext.2.1.trace hs he, ?_⟩
    intro r hr v hv
    obtain ⟨V, hv0, eq⟩ := hv.lift hs he
    have cmp := ext.2.2 r hr V (by rwa [hv0])
    rw [hv0] at cmp
    exact cmp
  have uniq := (spectral_optimum b hs pos first hab t hμ).1
  have eq : (u,z) = (U 0,q) := uniq.unique orig also
  exact ⟨congrArg Prod.snd eq, (congrArg Prod.fst eq).symm⟩

#print axioms identical_optimizers

end NonLocalLib.Application.I6
