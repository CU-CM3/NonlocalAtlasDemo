module

public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Sequential Γ-convergence and approximate minimization

Nonnegative extended energies keep hard constraints in the common state
space. The lower bound is quantified over subsequences. Neither compactness
of the entire space nor existence of exact minimizers at finite n is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Gamma
open Filter Set Topology
open scoped ENNReal

variable {X : Type*} [TopologicalSpace X]

structure Limit (F : ℕ → X → ℝ≥0∞) (G : X → ℝ≥0∞) : Prop where
  lower : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℕ → X) (x : X),
    Tendsto v atTop (𝓝 x) → G x ≤ liminf (fun i => F (φ i) (v i)) atTop
  recovery : ∀ x : X, ∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧
    limsup (fun n => F n (v n)) atTop ≤ G x

def Precompact (u : ℕ → X) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∃ (x : X) (ψ : ℕ → ℕ),
    StrictMono ψ ∧ Tendsto (u ∘ φ ∘ ψ) atTop (𝓝 x)

def Cluster (u : ℕ → X) (x : X) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

def value (F : ℕ → X → ℝ≥0∞) (n : ℕ) := ⨅ x, F n x

structure Approx (F : ℕ → X → ℝ≥0∞) (u : ℕ → X) (ε : ℕ → ℝ≥0∞) : Prop where
  error : Tendsto ε atTop (𝓝 0)
  optimal : ∀ n, F n (u n) ≤ value F n + ε n

variable {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞} {u : ℕ → X} {ε : ℕ → ℝ≥0∞}

theorem from_compact [FirstCountableTopology X] {K : Set X} (hc : IsCompact K)
    (h : ∀ n, u n ∈ K) : Precompact u := by
  intro φ _
  obtain ⟨x,_,ψ,hψ,ht⟩ := hc.tendsto_subseq (x := u ∘ φ) (fun n => h _)
  exact ⟨x,ψ,hψ,ht⟩

theorem Precompact.cluster (h : Precompact u) : ∃ x, Cluster u x := by
  obtain ⟨x,ψ,hψ,ht⟩ := h id strictMono_id
  exact ⟨x,ψ,hψ,ht⟩

theorem Precompact.unique (h : Precompact u) (x : X)
    (only : ∀ y, Cluster u y → y = x) : Tendsto u atTop (𝓝 x) := by
  intro s hs
  by_contra hn
  have bad : ∃ᶠ n in atTop, u n ∉ s := not_eventually.mp hn
  obtain ⟨φ,hφ,hb⟩ := extraction_of_frequently_atTop bad
  obtain ⟨y,ψ,hψ,ht⟩ := h φ hφ
  have he := only y ⟨φ ∘ ψ, hφ.comp hψ, ht⟩
  subst y
  obtain ⟨n,hn⟩ := (ht.eventually (show ∀ᶠ z in 𝓝 x, z ∈ s from hs)).exists
  exact hb (ψ n) hn

theorem Approx.upper (a : Approx F u ε) (h : Limit F G) {x : X} {b : ℝ≥0∞}
    (hx : G x < b) : ∀ᶠ n in atTop, F n (u n) < b := by
  obtain ⟨v,_,hr⟩ := h.recovery x
  obtain ⟨c,hc,hb⟩ := exists_between hx
  have lt := eventually_lt_of_limsup_lt (hr.trans_lt hc)
  have ha : Tendsto (fun n => c + ε n) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.add (a := c) a.error
  filter_upwards [lt, ha.eventually (gt_mem_nhds hb)] with n hn hn'
  exact (a.optimal n).trans_lt ((add_le_add_left
    ((iInf_le (F n) (v n)).trans hn.le) _).trans_lt hn')

theorem minimizer (h : Limit F G) (a : Approx F u ε) {x : X} (c : Cluster u x) (y : X) :
    G x ≤ G y := by
  obtain ⟨φ,hφ,ht⟩ := c
  by_contra! hn
  obtain ⟨b,hb,hx⟩ := exists_between hn
  have l := h.lower φ hφ _ _ ht
  have low := eventually_lt_of_lt_liminf (hx.trans_le l)
  obtain ⟨i,hi,hi'⟩ := (low.and (hφ.tendsto_atTop.eventually (a.upper h hb))).exists
  exact hi.not_ge hi'.le

theorem values (h : Limit F G) (a : Approx F u ε) (k : Precompact u)
    {x : X} (c : Cluster u x) : Tendsto (value F) atTop (𝓝 (G x)) := by
  refine tendsto_order.mpr ⟨?_, fun b hb =>
    (a.upper h hb).mono fun n hn => (iInf_le (F n) _).trans_lt hn⟩
  intro b hb
  by_contra hn
  obtain ⟨φ,hφ,hb'⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨y,ψ,hψ,ht⟩ := k φ hφ
  obtain ⟨d,hbd,hd⟩ := exists_between hb
  have l := h.lower (φ ∘ ψ) (hφ.comp hψ) _ _ ht
  have low := eventually_lt_of_lt_liminf (hd.trans_le ((minimizer h a c y).trans l))
  have err : Tendsto (fun n => b + ε n) atTop (𝓝 b) := by
    simpa using tendsto_const_nhds.add (a := b) a.error
  obtain ⟨i,hi,he⟩ := (low.and ((hφ.comp hψ).tendsto_atTop.eventually
    (err.eventually (gt_mem_nhds hbd)))).exists
  exact hi.not_ge ((a.optimal _).trans ((add_le_add_left (le_of_not_gt (hb' (ψ i))) _).trans he.le))

/-- Standard Γ lower bounds stated only on full sequences suffice.
Insert the limit point at every missing index before applying the bound. -/
theorem of_sequences
    (lower : ∀ (w : ℕ → X) (x : X), Tendsto w atTop (𝓝 x) →
      G x ≤ liminf (fun n => F n (w n)) atTop)
    (recovery : ∀ x, ∃ w : ℕ → X, Tendsto w atTop (𝓝 x) ∧
      limsup (fun n => F n (w n)) atTop ≤ G x) : Limit F G := by
  classical
  refine ⟨?_, recovery⟩
  intro φ mono v x hv
  let w := fun m => if h : ∃ i, φ i = m then v h.choose else x
  have eq (n : ℕ) : w (φ n) = v n := by
    have he : ∃ i, φ i = φ n := ⟨n, rfl⟩
    simp only [w, dite_eq_left he, mono.injective he.choose_spec]
  have hw : Tendsto w atTop (𝓝 x) := by
    intro s hs
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hv.eventually
      (show ∀ᶠ y in 𝓝 x, y ∈ s from hs))
    apply eventually_atTop.2
    refine ⟨φ N, fun m hm => ?_⟩
    by_cases h : ∃ i, φ i = m
    · obtain ⟨i, rfl⟩ := h
      rw [eq]
      exact hN i (mono.le_iff_le.mp hm)
    · simp only [w, dite_eq_right h]
      exact mem_of_mem_nhds hs
  have h := (lower w x hw).trans mono.tendsto_atTop.liminf_le_liminf_comp
  simpa only [Function.comp_def, eq] using h

end NonLocalLib.Kernel.Gamma
