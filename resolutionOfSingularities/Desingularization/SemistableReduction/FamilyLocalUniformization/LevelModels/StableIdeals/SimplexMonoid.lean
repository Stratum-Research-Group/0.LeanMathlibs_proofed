import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.SimplexChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdjoinTermsFG
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem rootUniformizer_pow (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {n : ℕ} (hn : 0 < n) : ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L n : g.Ebˣ) : g.Eb) ^ n = L.ϖ := by
  haveI := g.ground.1
  have h : ∃ z : g.Ebˣ, (z : g.Eb) ^ n = L.ϖ := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq L.ϖ hn
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact L.ne hz.symm
    exact ⟨Units.mk0 z hz0, hz⟩
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot
  rw [dif_pos h]
  exact h.choose_spec

theorem rootUniformizer_one (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L 1 : g.Ebˣ) : g.Eb) = L.ϖ := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rootUniformizer_pow L (n := 1) one_pos
  rwa [pow_one] at this

theorem valuation_rootUniformizer_le_one (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {n : ℕ} (hn : 0 < n) : g.vE ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L n : g.Ebˣ) : g.Eb) ≤ 1 := by
  by_contra h
  have h1 := one_lt_pow₀ (not_le.1 h) hn.ne'
  rw [← map_pow, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rootUniformizer_pow L hn] at h1
  exact absurd L.lt (not_lt.2 h1.le)

theorem mem_simplexMonoid_iff (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {ρ : ℕ} (a : Fin ρ → ℕ) (i₁ : Fin ρ) (q : g.Eb × (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → ℤ)) :
    q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L a i₁ ↔ g.vE q.1 ≤ 1 ∧ ∀ j, g.vE (q.1 * ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) : g.Ebˣ) : g.Eb) ^ q.2 j) ≤ 1 := by
  classical
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid
  rw [Set.mem_setOf_eq, Fin.forall_fin_succ]
  refine and_congr ?_ (forall_congr' fun j => ?_)
  · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexVertices]
  · have : (∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexVertices L a i₁ j.succ i ^ q.2 i : g.Ebˣ) = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) ^ q.2 j := by
      rw [Finset.prod_eq_single j]
      · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexVertices]
      · intro b _ hb; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexVertices, Function.update_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this, Units.val_zpow_eq_zpow_val]

theorem isOMonoid_simplexMonoid (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {ρ : ℕ} (a : Fin ρ → ℕ) (i₁ : Fin ρ) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsPolytopeMonoid g.vE (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L a i₁) :=
  ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexVertices L a i₁, fun h => absurd h (Nat.succ_ne_zero _), rfl⟩

theorem exists_skipIndex_eq_of_ne {ρ : ℕ} (i₁ : Fin ρ) {i : Fin ρ} (h : i ≠ i₁) : ∃ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j = i :=
  ⟨Fintype.equivFin {i : Fin ρ // i ≠ i₁} ⟨i, h⟩, by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex]⟩

theorem prod_eq_mul_prod_ne {M : Type*} [CommMonoid M] {ρ : ℕ} (i₁ : Fin ρ) (f : Fin ρ → M) :
    ∏ i, f i = f i₁ * ∏ j, f (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) := by
  classical
  rw [Fintype.prod_eq_mul_prod_subtype_ne f i₁]
  congr 1
  exact (Fintype.prod_equiv (Fintype.equivFin {i : Fin ρ // i ≠ i₁}).symm (fun j => f (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) (fun i => f i.1)
    (fun j => rfl)).symm

theorem coe_simplexUnits_apply (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ρ : ℕ} (x : Fin ρ → L.formFieldˣ) (i₁ : Fin ρ) (j : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁)) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁ j : K) = L.incl (x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) := rfl

theorem embedding_coord_eq_term (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ρ : ℕ} (x : Fin ρ → L.formFieldˣ) (a : Fin ρ → ℕ) (i₁ : Fin ρ) (ha : a i₁ = 1)
    (hpi : L.formUniformizer = ∏ i, (x i : L.formField) ^ a i) :
    L.incl (x i₁) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (L.ϖ, fun j => -(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) := by
  have h := congrArg L.incl hpi
  rw [L.embedding_formUniformizer_eq_uniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_eq_mul_prod_ne i₁, ha, pow_one, map_mul, map_prod] at h
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm
  have h2 : ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁ j ^ (-(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) : Kˣ) : K) =
      (∏ j, L.incl ((x (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : L.formField) ^ a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)))⁻¹ := by
    rw [Units.coe_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_pow, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_simplexUnits_apply]
  show _ = algebraMap g.Eb K L.ϖ * ((∏ j, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁ j ^ (-(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) : Kˣ) : K)
  rw [h, h2, mul_assoc, mul_inv_cancel₀, mul_one]
  exact Finset.prod_ne_zero_iff.2 fun j _ => (map_ne_zero L.incl).2 (pow_ne_zero _ (x _).ne_zero)

theorem monomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (b : Fin r → ℤ) (n : ℕ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (n • b) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e b ^ n := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem monomial_mem_of_nonneg {r : ℕ} {T : Subalgebra g.vE.integer K} (e : Fin r → Kˣ) (he : ∀ j, (e j : K) ∈ T) (n : Fin r → ℤ)
    (hn : ∀ j, 0 ≤ n j) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e n ∈ T := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
  rw [Units.coe_prod]
  refine Subalgebra.prod_mem _ fun j _ => ?_
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hn j)
  rw [hm, zpow_natCast, Units.val_pow_eq_pow_val]
  exact pow_mem (he j) _

theorem term_eq_algebraMap_mul_monomial {r : ℕ} (e : Fin r → Kˣ) (q : g.Eb × (Fin r → ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = algebraMap g.Eb K q.1 * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e q.2 := rfl

theorem algebraMap_ground_mem_of_valuation_le_one (T : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ T :=
  T.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem exists_pow_term_mem_of_mem_simplexMonoid (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ρ : ℕ} (x : Fin ρ → L.formFieldˣ) (a : Fin ρ → ℕ) (i₁ : Fin ρ) (ha : a i₁ = 1)
    (hpos : ∀ i, 0 < a i) (hpi : L.formUniformizer = ∏ i, (x i : L.formField) ^ a i) (T : Subalgebra g.vE.integer K)
    (hT : ∀ i, L.incl (x i) ∈ T) (q : g.Eb × (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → ℤ)) (hq : q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L.toDiscretelyValuedSubfield a i₁) :
    ∃ N : ℕ, 0 < N ∧ ((∀ i, a i = 1) → N = 1) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) q ^ N ∈ T := by
  classical
  obtain ⟨hc, hv⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_simplexMonoid_iff _ _ _ _).1 hq
  have heT : ∀ j, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁ j : K) ∈ T := fun j => hT _
  by_cases hne : Nonempty (Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁))
  · obtain ⟨js, -, hjs⟩ := Finset.exists_max_image Finset.univ
      (fun j => (((-(q.2 j)).toNat : ℕ) : ℚ) / (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℚ)) ⟨hne.some, Finset.mem_univ _⟩
    set N := a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ js) with hN
    set M := (-(q.2 js)).toNat with hM
    have hNpos : 0 < N := hpos _
    have key : ∀ j, (-(q.2 j)).toNat * N ≤ M * a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) := by
      intro j
      have h := hjs j (Finset.mem_univ _)
      rw [div_le_div_iff₀ (by exact_mod_cast hpos _) (by exact_mod_cast hNpos)] at h
      exact_mod_cast h
    have hexp : ∀ j, 0 ≤ (N : ℤ) * q.2 j + (M : ℤ) * (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ) := by
      intro j
      have h1 : -(q.2 j) ≤ ((-(q.2 j)).toNat : ℤ) := Int.self_le_toNat _
      have h2 : (((-(q.2 j)).toNat : ℤ)) * (N : ℤ) ≤ (M : ℤ) * (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ) := by exact_mod_cast key j
      have h3 : (0 : ℤ) ≤ N := Int.natCast_nonneg _
      nlinarith
    have hval : g.vE (q.1 ^ N) ≤ g.vE (L.ϖ ^ M) := by
      rcases le_or_gt 0 (q.2 js) with h0 | h0
      · have : M = 0 := by rw [hM]; exact Int.toNat_eq_zero.2 (by omega)
        rw [this, pow_zero, map_one, map_pow]
        exact pow_le_one₀ zero_le hc
      · have hb : q.2 js = -(M : ℤ) := by rw [hM, Int.toNat_of_nonneg (by omega)]; ring
        have h1 := hv js
        rw [hb, zpow_neg, zpow_natCast, map_mul, map_inv₀, map_pow] at h1
        have hz0 : g.vE ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L.toDiscretelyValuedSubfield (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ js)) : g.Ebˣ) : g.Eb) ^ M ≠ 0 :=
          pow_ne_zero _ ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))
        have h2 : g.vE q.1 ≤ g.vE ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L.toDiscretelyValuedSubfield (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ js)) : g.Ebˣ) : g.Eb) ^ M := by
          have := mul_le_mul_left h1 (g.vE ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L.toDiscretelyValuedSubfield (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ js)) : g.Ebˣ) : g.Eb) ^ M)
          rwa [mul_assoc, inv_mul_cancel₀ hz0, mul_one, one_mul] at this
        calc g.vE (q.1 ^ N) = g.vE q.1 ^ N := map_pow _ _ _
          _ ≤ (g.vE ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L.toDiscretelyValuedSubfield (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ js)) : g.Ebˣ) : g.Eb) ^ M) ^ N := pow_le_pow_left₀ zero_le h2 _
          _ = g.vE (L.ϖ ^ M) := by
            rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hN, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rootUniformizer_pow L.toDiscretelyValuedSubfield (hpos _), map_pow]
    have hϖM : L.ϖ ^ M ≠ 0 := pow_ne_zero _ L.ne
    have hc' : g.vE (q.1 ^ N / L.ϖ ^ M) ≤ 1 := by
      rw [map_div₀]
      exact div_le_one_of_le₀ hval zero_le
    refine ⟨N, hNpos, fun h => h _, ?_⟩
    have hid : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) q ^ N = algebraMap g.Eb K (q.1 ^ N / L.ϖ ^ M) * L.incl (x i₁) ^ M *
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (fun j => (N : ℤ) * q.2 j + (M : ℤ) * (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) := by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_coord_eq_term L x a i₁ ha hpi, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.term_eq_algebraMap_mul_monomial, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.term_eq_algebraMap_mul_monomial, mul_pow, mul_pow, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomial_nsmul, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomial_nsmul, ← map_pow,
        ← map_pow]
      have e1 : (fun j => (N : ℤ) * q.2 j + (M : ℤ) * (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) =
          N • q.2 + M • (fun j => (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) := by
        funext j; simp
      have e2 : (M • fun j => -(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) = -(M • fun j => (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) := by
        funext j; simp
      show _ = algebraMap g.Eb K (q.1 ^ N / L.ϖ ^ M) * (algebraMap g.Eb K (L.ϖ ^ M) *
        Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (M • fun j => -(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ))) * _
      rw [e1, e2, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hϖM, mul_assoc, ← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.laurentMonomial_add]
      congr 2
      abel
    rw [hid]
    exact T.mul_mem (T.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_ground_mem_of_valuation_le_one T hc') (pow_mem (hT _) _)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomial_mem_of_nonneg _ heT _ hexp)
  · refine ⟨1, one_pos, fun _ => rfl, ?_⟩
    rw [pow_one, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.term_eq_algebraMap_mul_monomial]
    refine T.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_ground_mem_of_valuation_le_one T hc) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomial_mem_of_nonneg _ heT _ fun j => (hne ⟨j⟩).elim)

theorem single_mem_simplexMonoid (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {ρ : ℕ} (a : Fin ρ → ℕ) (hpos : ∀ i, 0 < a i) (i₁ : Fin ρ) (j : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁)) :
    ((1 : g.Eb), (Pi.single j 1 : Fin (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCard i₁) → ℤ)) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L a i₁ := by
  classical
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_simplexMonoid_iff]
  refine ⟨by simp, fun j' => ?_⟩
  by_cases h : j' = j
  · subst h; simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_rootUniformizer_le_one L (hpos _)
  · simp [Pi.single_eq_of_ne h]

theorem uniformizer_neg_exponents_mem_simplexMonoid (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {ρ : ℕ} (a : Fin ρ → ℕ) (hpos : ∀ i, 0 < a i) (i₁ : Fin ρ) :
    (L.ϖ, fun j => -(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ)) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L a i₁ := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_simplexMonoid_iff]
  refine ⟨L.lt.le, fun j => ?_⟩
  show g.vE (L.ϖ * ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerRoot L (a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j)) : g.Ebˣ) : g.Eb) ^ (-(a (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementIndex i₁ j) : ℤ))) ≤ 1
  rw [zpow_neg, zpow_natCast, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rootUniformizer_pow L (hpos _), mul_inv_cancel₀ L.ne, map_one]

theorem exists_uniformizer_pow_div_mem_oMonoid {r m : ℕ} (t : Fin m → Fin r → g.Ebˣ) {ϖ : g.Eb} (hϖ1 : g.vE ϖ < 1) (q : g.Eb × (Fin r → ℤ)) :
    ∃ n : ℕ, ((ϖ ^ n / q.1, n • (0 : Fin r → ℤ) - q.2) : g.Eb × (Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t := by
  obtain ⟨B, hBpos, hB⟩ : ∃ B : NNReal, 0 < B ∧ ∀ s, g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)) ≤ B :=
    ⟨∑ s, g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)) + 1, add_pos_of_nonneg_of_pos zero_le zero_lt_one,
      fun s => (Finset.single_le_sum (f := fun s => g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)))
        (fun _ _ => zero_le) (Finset.mem_univ s)).trans le_self_add⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hBpos) hϖ1
  refine ⟨n, fun s => ?_⟩
  show g.vE (ϖ ^ n / q.1 * ((∏ i, t s i ^ (n • (0 : Fin r → ℤ) - q.2) i : g.Ebˣ) : g.Eb)) ≤ 1
  rw [smul_zero, zero_sub, div_eq_mul_inv, mul_assoc, map_mul, map_pow]
  calc g.vE ϖ ^ n * g.vE (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb)) ≤ B⁻¹ * B := mul_le_mul' hn.le (hB s)
    _ = 1 := inv_mul_cancel₀ hBpos.ne'

theorem IsLevelChart.coord_mem_chartAlgebra {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {S A' : Subalgebra kk L.formField} {ρ c d : ℕ} {x : Fin ρ → L.formFieldˣ}
    {Q₀ : AddSubmonoid (Fin ρ → ℤ)} {y : Fin c → L.formField} {W : Fin d → L.formField} {a : Fin ρ → ℕ} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i : Fin ρ) :
    (x i : L.formField) ∈ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) x Q₀ y W := by
  classical
  refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨Pi.single i 1, (h.nn _).2 fun i' => ?_, ?_⟩))
  · by_cases hi : i' = i
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  · unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hh; exact absurd (Finset.mem_univ _) hh
end

theorem simplexChartAlgebraEqLiftOfExponentsEqOne {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SimplexChartAlgebraEqLiftOfExponentsEqOne g := by
  intro K _ _ X L S A' ρ c d x Q₀ y W a i₁ h h1
  obtain ⟨hPA, -⟩ := h.et
  have hxu : ∀ i, L.incl (x i) ∈ L.baseChangeSubalgebra A' := fun i => Algebra.subset_adjoin ⟨_, hPA (h.coord_mem_chartAlgebra i), rfl⟩
  have heq : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ = L.baseChangeSubalgebra A' := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono Set.subset_union_left)
    rintro z (hz | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin hz
    · obtain ⟨N, -, hN, hm⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_term_mem_of_mem_simplexMonoid L x a i₁ (h1 _) h.pos h.pi (L.baseChangeSubalgebra A') hxu q hq
      rw [hN h1, pow_one] at hm
      exact hm
  refine ⟨heq, ?_⟩
  rw [heq]
  obtain ⟨p, -, hS⟩ := h.pt
  have hAS : A' ≤ S := by
    rw [hS]; exact fun z hz => Algebra.subset_adjoin (Or.inl hz)
  exact le_trans (Algebra.adjoin_mono (Set.image_mono hAS)) (fun z hz => Desingularization.SemistableReduction.LevelSubrings.mem_localizationAt_of_mem_subalgebra _ hz)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
