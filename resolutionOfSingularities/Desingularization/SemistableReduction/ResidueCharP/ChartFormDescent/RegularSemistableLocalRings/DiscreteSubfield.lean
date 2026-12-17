import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb}

def SubfieldCompositum.restrictToSubfield (L : DiscreteSubfieldOver g B') (E : Subfield g.Eb) (hB : B ≤ E)
    (hfin : ∃ s : Finset g.Eb, E = Subfield.closure ((B : Set g.Eb) ∪ (s : Set g.Eb))) (hπ : g.π ∈ E) (hϖ : L.ϖ ∈ E)
    (hE : E ≤ L.E) : DiscreteSubfieldOver g B where
  E := E
  le := hB
  fin := hfin
  pim := hπ
  ϖ := L.ϖ
  mem := hϖ
  ne := L.ne
  lt := L.lt
  unif := fun x hx h => by
    obtain ⟨y, -, hy1, rfl⟩ := L.unif x (hE hx) h
    refine ⟨y, ?_, hy1, rfl⟩
    have : y = L.ϖ⁻¹ * (L.ϖ * y) := by rw [inv_mul_cancel_left₀ L.ne]
    rw [this]
    exact E.mul_mem (E.inv_mem hϖ) hx

theorem SubfieldCompositum.exists_valuation_eq_uniformizer_pow_of_pow_lt (L : DiscreteSubfieldOver g B) : ∀ (N : ℕ), ∀ x ∈ L.E, x ≠ 0 → g.vE x ≤ 1 → g.vE L.ϖ ^ N < g.vE x →
    ∃ k : ℕ, g.vE x = g.vE L.ϖ ^ k := by
  intro N
  induction N with
  | zero => intro x _ _ h1 h; rw [pow_zero] at h; exact absurd h (not_lt.mpr h1)
  | succ N ih =>
    intro x hx h0 h1 h
    rcases eq_or_lt_of_le h1 with h1 | h1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    · obtain ⟨y, hy, hy1, rfl⟩ := L.unif x hx h1
      have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
      have hW : 0 < g.vE L.ϖ := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr L.ne)
      rw [map_mul, pow_succ'] at h
      obtain ⟨k, hk⟩ := ih y hy hy0 hy1 (lt_of_mul_lt_mul_left' h)
      exact ⟨k + 1, by rw [map_mul, hk, pow_succ']⟩

theorem SubfieldCompositum.exists_valuation_eq_uniformizer_pow (L : DiscreteSubfieldOver g B) (x : g.Eb) (hx : x ∈ L.E) (h0 : x ≠ 0) (h1 : g.vE x ≤ 1) :
    ∃ k : ℕ, g.vE x = g.vE L.ϖ ^ k := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff g.vE).mpr h0)) L.lt
  exact SubfieldCompositum.exists_valuation_eq_uniformizer_pow_of_pow_lt L N x hx h0 h1 hN

theorem SubfieldCompositum.exists_valuation_pow_eq_uniformizer_pow_of_aeval_eq_zero (L : DiscreteSubfieldOver g B) (x : g.Eb) (h0 : x ≠ 0) (h1 : g.vE x ≤ 1) (P : Polynomial L.E) (hP : P ≠ 0)
    (hPx : Polynomial.aeval x P = 0) : ∃ t : ℕ, 0 < t ∧ t ≤ P.natDegree ∧ ∃ k : ℕ, g.vE x ^ t = g.vE L.ϖ ^ k := by
  classical
  set f : ℕ → g.Eb := fun i => ((P.coeff i : L.E) : g.Eb) * x ^ i with hf
  have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), f i = 0 := by
    rw [← hPx, Polynomial.aeval_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => rfl
  have main : ∀ i j : ℕ, i < j → j ≤ P.natDegree → g.vE (f i) = g.vE (f j) → g.vE (f j) ≠ 0 →
      ∃ t : ℕ, 0 < t ∧ t ≤ P.natDegree ∧ ∃ k : ℕ, g.vE x ^ t = g.vE L.ϖ ^ k := by
    intro i j hij hj he hne
    have hxv : g.vE x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    have hfj : f j ≠ 0 := (Valuation.ne_zero_iff _).mp hne
    have hfi : f i ≠ 0 := (Valuation.ne_zero_iff _).mp (he ▸ hne)
    have haj : ((P.coeff j : L.E) : g.Eb) ≠ 0 := left_ne_zero_of_mul hfj
    have hai : ((P.coeff i : L.E) : g.Eb) ≠ 0 := left_ne_zero_of_mul hfi
    have hval : g.vE (((P.coeff i : L.E) : g.Eb) / ((P.coeff j : L.E) : g.Eb)) = g.vE x ^ (j - i) := by
      have hj' : j = (j - i) + i := by omega
      simp only [hf, map_mul, map_pow] at he
      rw [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).mpr haj)]
      have h3 : g.vE x ^ j = g.vE x ^ (j - i) * g.vE x ^ i := by rw [← pow_add, ← hj']
      rw [h3, ← mul_assoc] at he
      rw [mul_right_cancel₀ (pow_ne_zero i hxv) he, mul_comm]
    obtain ⟨k, hk⟩ := SubfieldCompositum.exists_valuation_eq_uniformizer_pow L _ (div_mem (P.coeff i).2 (P.coeff j).2) (div_ne_zero hai haj)
      (by rw [hval]; exact pow_le_one₀ zero_le' h1)
    exact ⟨j - i, by omega, by omega, k, by rw [← hval, hk]⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range (P.natDegree + 1)) (fun i => g.vE (f i))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hlead : g.vE (f P.natDegree) ≠ 0 := by
    refine (Valuation.ne_zero_iff _).mpr (mul_ne_zero ?_ (pow_ne_zero _ h0))
    have : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    exact fun h => this (Subtype.ext h)
  have hjne : g.vE (f j) ≠ 0 := by
    have h := hmax P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
    exact fun h' => hlead (le_antisymm (h' ▸ h) zero_le')
  by_contra hcon
  have hlt : ∀ i ∈ Finset.range (P.natDegree + 1) \ {j}, g.vE (f i) < g.vE (f j) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.mp hi
    have hij : i ≠ j := fun h => hi2 (Finset.mem_singleton.mpr h)
    refine lt_of_le_of_ne (hmax i hi1) fun he => hcon ?_
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi1)
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases lt_or_gt_of_ne hij with h | h
    · exact main i j h hj' he hjne
    · exact main j i h hi' he.symm (he ▸ hjne)
  have h := Valuation.map_sum_eq_of_lt g.vE hj hlt
  rw [hsum, map_zero] at h
  exact hjne h.symm

theorem SubfieldCompositum.exists_discreteSubfieldOver_ge_and_mem (halg : ∀ x : g.Eb, IsAlgebraic B x) (L : DiscreteSubfieldOver g B) (c : g.Eb) :
    ∃ L' : DiscreteSubfieldOver g B, L.E ≤ L'.E ∧ c ∈ L'.E := by
  classical
  obtain ⟨s, hs⟩ := L.fin
  set E' : Subfield g.Eb := Subfield.closure ((B : Set g.Eb) ∪ ((insert c s : Finset g.Eb) : Set g.Eb)) with hE'
  have hEE' : L.E ≤ E' := le_of_eq_of_le hs (Subfield.closure_mono
    (Set.union_subset_union_right _ (by rw [Finset.coe_insert]; exact Set.subset_insert _ _)))
  have hcE' : c ∈ E' := Subfield.subset_closure (Or.inr (by simp))
  have hcalg : IsIntegral L.E c := by
    obtain ⟨P, hP0, hP⟩ := halg c
    refine IsAlgebraic.isIntegral ⟨P.map (Subfield.inclusion L.le), ?_, ?_⟩
    · exact (Polynomial.map_ne_zero_iff (Subfield.inclusion L.le).injective).mpr hP0
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      exact hP
  set F : IntermediateField L.E g.Eb := IntermediateField.adjoin L.E {c} with hF
  haveI : FiniteDimensional L.E F := IntermediateField.adjoin.finiteDimensional hcalg
  haveI : Module.Free L.E F := Module.Free.of_divisionRing L.E F
  have hcF : c ∈ F := IntermediateField.mem_adjoin_simple_self L.E c
  have hEF : ∀ x (hx : x ∈ L.E), x ∈ F := fun x hx => F.algebraMap_mem (⟨x, hx⟩ : L.E)
  have hsE : ∀ x ∈ s, x ∈ L.E := fun x hx => by
    rw [hs]; exact Subfield.subset_closure (Or.inr hx)
  have hE'F : ∀ x ∈ E', x ∈ F := by
    have h : E' ≤ F.toSubfield := by
      refine Subfield.closure_le.mpr ?_
      intro x hx
      show x ∈ F
      rcases hx with hx | hx
      · exact hEF x (L.le hx)
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hx | hx
        · rw [hx]; exact hcF
        · exact hEF x (hsE x hx)
    exact fun x hx => h hx
  set M : ℕ := (Module.finrank L.E F).factorial with hM
  have hM0 : M ≠ 0 := Nat.factorial_ne_zero _
  have hval : ∀ x ∈ E', x ≠ 0 → g.vE x ≤ 1 → ∃ k : ℕ, g.vE x ^ M = g.vE L.ϖ ^ k := by
    intro x hx h0 h1
    have hint : IsIntegral L.E (⟨x, hE'F x hx⟩ : F) := IsIntegral.of_finite L.E _
    have ha : Polynomial.aeval x (minpoly L.E (⟨x, hE'F x hx⟩ : F)) = 0 := by
      have h := Polynomial.aeval_algebraMap_apply g.Eb (⟨x, hE'F x hx⟩ : F) (minpoly L.E (⟨x, hE'F x hx⟩ : F))
      rw [minpoly.aeval, map_zero] at h
      exact h
    obtain ⟨t, ht0, ht, k, hk⟩ := SubfieldCompositum.exists_valuation_pow_eq_uniformizer_pow_of_aeval_eq_zero L x h0 h1 _ (minpoly.ne_zero hint) ha
    obtain ⟨q, hq⟩ := Nat.dvd_factorial ht0 (ht.trans (minpoly.natDegree_le _))
    exact ⟨k * q, by rw [hM, hq, pow_mul, hk, pow_mul]⟩
  have hex : ∃ k : ℕ, ∃ x ∈ E', x ≠ 0 ∧ g.vE x < 1 ∧ g.vE x ^ M = g.vE L.ϖ ^ k := ⟨M, L.ϖ, hEE' L.mem, L.ne, L.lt, rfl⟩
  obtain ⟨x₀, hx₀, hx₀0, hx₀1, hx₀k⟩ := Nat.find_spec hex
  refine ⟨⟨E', L.le.trans hEE', ⟨insert c s, rfl⟩, hEE' L.pim, x₀, hx₀, hx₀0, hx₀1, ?_⟩, hEE', hcE'⟩
  intro x hx hx1
  by_cases h0 : x = 0
  · exact ⟨0, E'.zero_mem, by simp, by rw [h0, mul_zero]⟩
  obtain ⟨k, hk⟩ := hval x hx h0 hx1.le
  have hkk : Nat.find hex ≤ k := Nat.find_min' hex ⟨x, hx, h0, hx1, hk⟩
  have hle : g.vE x ≤ g.vE x₀ := by
    refine (pow_le_pow_iff_left₀ zero_le' zero_le' hM0).mp ?_
    rw [hk, hx₀k]
    exact pow_le_pow_of_le_one zero_le' L.lt.le hkk
  refine ⟨x₀⁻¹ * x, mul_mem (inv_mem hx₀) hx, ?_, by rw [mul_inv_cancel_left₀ hx₀0]⟩
  rw [map_mul, map_inv₀]
  have hv0 : g.vE x₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr hx₀0
  rw [inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hv0), mul_one]
  exact hle

theorem SubfieldCompositum.exists_discreteSubfieldOver_ge_and_forall_mem_finset (halg : ∀ x : g.Eb, IsAlgebraic B x) (L : DiscreteSubfieldOver g B) (t : Finset g.Eb) :
    ∃ L' : DiscreteSubfieldOver g B, L.E ≤ L'.E ∧ ∀ c ∈ t, c ∈ L'.E := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert a t _ ih =>
    obtain ⟨L₁, h1, h2⟩ := ih
    obtain ⟨L₂, h3, h4⟩ := SubfieldCompositum.exists_discreteSubfieldOver_ge_and_mem halg L₁ a
    refine ⟨L₂, h1.trans h3, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact h4
    · exact h3 (h2 c hc)

theorem SubfieldCompositum.exists_discreteSubfield_ge (F : DiscreteSubfieldOver g g.F₀) : ∃ M : DiscreteSubfield g, F.E ≤ M.E := by
  obtain ⟨s, hs⟩ := F.fin
  obtain ⟨M, -, hM⟩ := SubfieldCompositum.exists_discreteSubfieldOver_ge_and_forall_mem_finset g.isAlgebraic_discreteSubfield (DiscreteSubfield.bot g) s
  refine ⟨M, ?_⟩
  rw [hs]
  refine Subfield.closure_le.mpr ?_
  rintro x (hx | hx)
  · exact M.le (g.le₀ hx)
  · exact hM x hx

end Desingularization.SemistableReduction.LevelIdeals
