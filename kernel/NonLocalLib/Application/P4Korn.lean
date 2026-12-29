module

public import NonLocalLib.Application.P4Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · The volume constraint and the quotient by zero modes

Du, Gunzburger, Lehoucq and Zhou (2013), pp. 201, 213 and 215–216.
The main statements are body_korn (Lemma 6) and body_equivalence
(Lemma 7). Both use the original tensor form (18) and only body
coefficients. A global projection realizes the quotient norm.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Zero modes are represented by global rigid displacements -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

-- claim: P4-result-5@1
/-- The short-bond argument eliminates all remaining modes after a
single rigid displacement has been subtracted on an interior ball. -/
theorem zero_is_rigid (H : Material s w κ η) (hs : IsConnected s)
    (hz : u ∈ zeroModes s w κ η) :
    ∃ a : Params, u =ᵐ[dom s] rigidField a := by
  obtain ⟨x,hx⟩ := hs.nonempty
  obtain ⟨d,hd,hw⟩ := Metric.isOpen_iff.mp H.rows.opened x hx
  let t := min d (H.r/2)
  have ht : 0 < t := lt_min hd (half_pos H.rows.range_pos)
  have h : Metric.ball x t ⊆ s := (ball_subset_ball (min_le_left ..)).trans hw
  have hl : ∀ y ∈ Metric.ball x t, ∀ z ∈ Metric.ball x t, dist y z ≤ H.r := by
    intro y hy z hz
    have hy' := (mem_ball.mp hy).trans_le (min_le_right d (H.r/2))
    have hz' := (mem_ball.mp hz).trans_le (min_le_right d (H.r/2))
    linarith [dist_triangle_right y z x]
  have hb := H.rows.bounded.subset h
  have hu := energy_memLp H hs.nonempty hz.1
  obtain ⟨a,ha⟩ := choose_gauge hb (hu.mono_measure (Measure.restrict_mono_set _ h))
  have hp := patch_control H h isOpen_ball hl
  have hg := global_control H hs.isPreconnected hp isOpen_ball ⟨x,mem_ball_self ht⟩
  obtain ⟨C,_,hc⟩ := to_energy H hs.nonempty hg
  have hr := rigid_in_kernel H hs.nonempty a
  have hi := hu.sub (rigid_mem H.rows.bounded a)
  have he := (hc _ ha ((energy_iff H hs.nonempty _).mpr hi)).2
  have h₀ : energy s w κ η u = 0 := (Real.sqrt_eq_zero (energy_nonneg H hs.nonempty hz.1)).mp hz.2
  rw [energy_shift H hs.nonempty hr,h₀,mul_zero] at he
  have hzero : L2size s (u-rigidField a) = 0 := Real.sqrt_eq_zero_of_nonpos he
  rw [norm_L2 hi,norm_eq_zero,MemLp.toLp_sub hu (rigid_mem H.rows.bounded a),
    sub_eq_zero,Lp.ext_iff] at hzero
  exact ⟨a,hu.coeFn_toLp.symm.trans (hzero.trans (rigid_mem H.rows.bounded a).coeFn_toLp)⟩

theorem L2_sub (hu : MemLp u 2 (dom s)) (hv : MemLp v 2 (dom s)) :
    L2size s (u-v) = ‖hu.toLp u - hv.toLp v‖ := by
  rw [norm_L2 (hu.sub hv),MemLp.toLp_sub hu hv]

/-- The quotient distance is attained by an orthogonal representative
of the class in the physical L² space. -/
theorem best_rigid (H : Material s w κ η) (hs : IsConnected s)
    (hu : MemLp u 2 (dom s)) :
    ∃ a : Params, quotientNorm s w κ η u = L2size s (u-rigidField a) ∧
      ∀ z ∈ zeroModes s w κ η, L2size s (u-rigidField a) ≤ L2size s (u-z) := by
  let K := (rigidMap H.rows.bounded).range
  have : FiniteDimensional ℝ K := Module.Finite.range _
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let x := hu.toLp u
  have hk : K.starProjection x ∈ K := (K.orthogonalProjectionOnto x).property
  obtain ⟨a,ha⟩ := hk
  have h : ∀ z ∈ zeroModes s w κ η, L2size s (u-rigidField a) ≤ L2size s (u-z) := by
    intro z hz
    have hm := energy_memLp H hs.nonempty hz.1
    obtain ⟨b,hb⟩ := zero_is_rigid H hs hz
    have hz' : hm.toLp z ∈ K := ⟨b,(MemLp.toLp_congr hm (rigid_mem H.rows.bounded b) hb).symm⟩
    rw [L2_sub hu (rigid_mem H.rows.bounded a),L2_sub hu hm]
    change ‖x - rigidMap H.rows.bounded a‖ ≤ ‖x - hm.toLp z‖
    rw [ha,Submodule.starProjection_minimal]
    let f : K → ℝ := fun a => ‖x - (a : Fields s)‖
    have hb' : BddBelow (Set.range f) := by
      refine ⟨0,?_⟩
      rintro _ ⟨a,rfl⟩
      exact norm_nonneg (x - (a : Fields s))
    have he : iInf f ≤ f ⟨hm.toLp z,hz'⟩ := ciInf_le hb' _
    exact he
  have ha' := rigid_in_kernel H hs.nonempty a
  refine ⟨a,le_antisymm (quotient_le u ha') ?_,h⟩
  unfold quotientNorm
  refine le_csInf ⟨L2size s (u-rigidField a),_,ha',rfl⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  exact h z hz

#print axioms zero_is_rigid
#print axioms L2_sub
#print axioms best_rigid

end

/-! ## Realization of the quotient norm for (18) -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

/-- The full set Z from p. 201, with finiteness of (18) explicit. -/
def Z18 (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) : Set (V → V) :=
  {z | PhysicalSpace s w κ η z ∧ norm18 s w κ η z = 0}

/-- Quotient L² norm for the zero-energy space of (18). -/
def quotient18 (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) :=
  sInf {d | ∃ z ∈ Z18 s w κ η, d = L2size s (u-z)}

theorem norm18_cut (H : Coefficients s w κ η) (hs : s.Nonempty)
    (hu : MemLp u 2 (dom s)) :
    norm18 s w κ η u = elasticNorm s (cut s w) κ η u := by
  rw [cut_norm H.rows.opened.measurableSet,norm18_eq H hs hu]

theorem Z18_eq (H : Coefficients s w κ η) (hs : s.Nonempty) :
    Z18 s w κ η = zeroModes s (cut s w) κ η := by
  ext z
  change PhysicalSpace s w κ η z ∧ norm18 s w κ η z = 0 ↔
    EnergyClass s (cut s w) κ η z ∧ elasticNorm s (cut s w) κ η z = 0
  rw [physical_iff H hs,energy_iff H.extend hs]
  exact and_congr_right fun hz => by rw [norm18_cut H hs hz]

theorem quotient18_eq (H : Coefficients s w κ η) (hs : s.Nonempty) :
    quotient18 s w κ η = quotientNorm s (cut s w) κ η := by
  unfold quotient18 quotientNorm
  rw [Z18_eq H hs]

-- claim: P4-result-6@1
/-- Every class has a representative of least L² norm obtained by
subtracting a rigid field. This representative has the same (18) norm. -/
theorem orthogonal_representative (H : Coefficients s w κ η) (hs : IsConnected s)
    (hu : PhysicalSpace s w κ η u) :
    ∃ z ∈ Z18 s w κ η, (∃ a, z = rigidField a) ∧
      PhysicalSpace s w κ η (u-z) ∧ norm18 s w κ η (u-z) = norm18 s w κ η u ∧
      quotient18 s w κ η u = L2size s (u-z) ∧
      ∀ v ∈ Z18 s w κ η, L2size s (u-z) ≤ L2size s (u-v) := by
  have h := (physical_iff H hs.nonempty u).mp hu
  obtain ⟨a,ha,hb⟩ := best_rigid H.extend hs h
  have hr := rigid_in_kernel H.extend hs.nonempty a
  have hi := h.sub (rigid_mem H.rows.bounded a)
  rw [Z18_eq H hs.nonempty,quotient18_eq H hs.nonempty]
  refine ⟨_,hr,⟨a,rfl⟩,(physical_iff H hs.nonempty _).mpr hi,?_,ha,hb⟩
  rw [norm18_cut H hs.nonempty hi,norm18_cut H hs.nonempty h,elasticNorm,elasticNorm,
    energy_shift H.extend hs.nonempty hr]

#print axioms norm18_cut
#print axioms Z18_eq
#print axioms quotient18_eq
#print axioms orthogonal_representative

end

/-! ## Volume and quotient estimates for the two-term form -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

-- claim: P4-result-5@1
/-- Appendix A.2, Lemma 6, p. 213. Inequality (31) uses the matrix
adjoints (7b) and (8b) in the actual form (18). The constant on the
fixed space can depend on the interaction region. The quotient
statement needs no restriction on the size of that region. -/
theorem body_korn (H : Coefficients s w κ η) (hs : IsConnected s) :
    (∀ I, I ⊆ s → (interior I).Nonempty →
      ∃ c > 0, ∀ u, fixedOn I u → PhysicalSpace s w κ η u →
        c * L2size s u ≤ norm18 s w κ η u) ∧
    (∃ c > 0, ∀ u, PhysicalSpace s w κ η u →
        c * quotient18 s w κ η u ≤ norm18 s w κ η u) := by
  constructor
  · intro I hi ho
    obtain ⟨c,hc,h⟩ := korn_fixed H.extend hs I hi ho
    refine ⟨c,hc,fun u hf hu => ?_⟩
    have hx := (physical_iff H hs.nonempty u).mp hu
    rw [norm18_cut H hs.nonempty hx]
    exact h u hf ((energy_iff H.extend hs.nonempty u).mpr hx)
  obtain ⟨c,hc,h⟩ := korn_quotient H.extend hs
  refine ⟨c,hc,fun u hu => ?_⟩
  have hx := (physical_iff H hs.nonempty u).mp hu
  rw [norm18_cut H hs.nonempty hx,quotient18_eq H hs.nonempty]
  exact h u ((energy_iff H.extend hs.nonempty u).mpr hx)

-- claim: P4-result-6@1
/-- An upper bound on all of L², with a single constant valid both
before and after passing to the quotient. -/
theorem body_upper (H : Coefficients s w κ η) (hs : IsConnected s) :
    ∃ C > 0, ∀ u, MemLp u 2 (dom s) →
      norm18 s w κ η u ≤ C * L2size s u ∧
      norm18 s w κ η u ≤ C * quotient18 s w κ η u := by
  obtain ⟨C,hC,h⟩ := upper_norm H.extend hs.nonempty
  have hall : ∀ u, MemLp u 2 (dom s) → norm18 s w κ η u ≤ C * L2size s u :=
    fun u hu => (norm18_cut H hs.nonempty hu).trans_le (h u hu)
  refine ⟨C,hC,fun u hu => ⟨hall u hu,?_⟩⟩
  obtain ⟨z,_,_,hz,he,hq,_⟩ := orthogonal_representative H hs
    ((physical_iff H hs.nonempty u).mpr hu)
  rw [hq,← he]
  exact hall _ ((physical_iff H hs.nonempty _).mp hz)

-- claim: P4-result-6@1
/-- Appendix A.2, Lemma 7, pp. 215–216. The unfixed estimate (33)
is one-sided. Both inequalities hold on the zero-volume-data space
and on the quotient by the entire zero space Z of (18). -/
theorem body_equivalence (H : Coefficients s w κ η) (hs : IsConnected s) :
    (∀ u, PhysicalSpace s w κ η u ↔ MemLp u 2 (dom s)) ∧
    ∃ C > 0, (∀ u, MemLp u 2 (dom s) → norm18 s w κ η u ≤ C * L2size s u) ∧
      (∀ I, I ⊆ s → (interior I).Nonempty →
        ∃ c > 0, ∀ u, fixedOn I u → PhysicalSpace s w κ η u →
          c * L2size s u ≤ norm18 s w κ η u ∧ norm18 s w κ η u ≤ C * L2size s u) ∧
      ∃ c > 0, ∀ u, PhysicalSpace s w κ η u →
        c * quotient18 s w κ η u ≤ norm18 s w κ η u ∧
        norm18 s w κ η u ≤ C * quotient18 s w κ η u := by
  obtain ⟨C,hC,h⟩ := body_upper H hs
  obtain ⟨hf,c,hc,hq⟩ := body_korn H hs
  refine ⟨physical_iff H hs.nonempty,C,hC,fun u hu => (h u hu).1,?_,c,hc,fun u hu =>
    ⟨hq u hu,(h u ((physical_iff H hs.nonempty _).mp hu)).2⟩⟩
  intro I hi ho
  obtain ⟨d,hd,hl⟩ := hf I hi ho
  exact ⟨d,hd,fun u hz hu => ⟨hl u hz hu,(h u ((physical_iff H hs.nonempty _).mp hu)).1⟩⟩

#print axioms body_korn
#print axioms body_upper
#print axioms body_equivalence

end

end NonLocalLib.Application.P4.Body
