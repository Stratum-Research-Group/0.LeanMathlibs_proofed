import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.WildInertia
open scoped NNReal
open IntermediateField
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers

variable {K M : Type*} [Field K] [Field M] [Algebra K M] {v : Valuation M ℝ≥0}

theorem valuation_zeta_sub_one {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1) {n : ℕ} (hn : ¬ p ∣ n) {ζ : M} (h1 : ζ ^ n = 1)
    (hne : ζ ≠ 1) : v (ζ - 1) = 1 := by
  have hζ : v ζ = 1 := by
    have hn0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
    have : v ζ ^ n = 1 := by rw [← map_pow, h1, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hn0).1 this
  have hle : v (ζ - 1) ≤ 1 := (Valuation.map_sub v _ _).trans (by rw [hζ, map_one, max_self])
  by_contra hc
  have hlt : v (ζ - 1) < 1 := lt_of_le_of_ne hle hc
  have hpow : ∀ i : ℕ, v (ζ ^ i - 1) < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have e : ζ ^ (i + 1) - 1 = (ζ ^ i - 1) * ζ + (ζ - 1) := by ring
      rw [e]
      exact Valuation.map_add_lt v (by rw [map_mul, hζ, mul_one]; exact ih) hlt
  have hgeom : ∑ i ∈ Finset.range n, ζ ^ i = 0 := by
    have := mul_neg_geom_sum ζ n
    rw [h1, sub_self] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h
  have e : (n : M) = - ∑ i ∈ Finset.range n, (ζ ^ i - 1) := by
    rw [Finset.sum_sub_distrib, hgeom]; simp
  have h2 : v (∑ i ∈ Finset.range n, (ζ ^ i - 1)) < 1 :=
    Valuation.map_sum_lt v one_ne_zero fun i _ => hpow i
  have h3 := Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.valuation_natCast_eq_one v hp hp1 hn
  rw [e, Valuation.map_neg] at h3
  exact h2.ne h3

theorem abs_root_eq_of_prime_degree [FiniteDimensional K M] [IsGalois K M] {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1)
    (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x)
    (hI : ∀ (σ : M ≃ₐ[K] M) (x : M), v x ≤ 1 → v (σ x - x) < 1)
    (hζ : ∀ n : ℕ, n.Prime → (primitiveRoots n K).Nonempty) (hnt : Nontrivial (M ≃ₐ[K] M)) :
    ∃ (n : ℕ) (b : M), n.Prime ∧ b ^ n ∈ Set.range (algebraMap K M) ∧ b ∉ Set.range (algebraMap K M) ∧
      (∃ ε : ℝ≥0, 0 < ε ∧ ∀ h : K, ε ≤ v (b - algebraMap K M h)) ∧
      (n ≠ p → ∀ c : K, v (algebraMap K M c) ≠ v b) := by
  have := isSolvable_inertia hp hp1 hD hI
  obtain ⟨N, hN, hpr⟩ := isSolvable_of_prime_index (M ≃ₐ[K] M)
  set F := fixedField N with hF
  have hfr : Module.finrank K F = N.index := by
    rw [finrank_eq_fixingSubgroup_index, hF, fixingSubgroup_fixedField]
  have hfp : Fact (N.index).Prime := ⟨hpr⟩
  have hcyc : IsCyclic (F ≃ₐ[K] F) :=
    isCyclic_of_prime_card (p := N.index) (by rw [IsGalois.card_aut_eq_finrank, hfr])
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K F (by rw [hfr]; exact hζ _ hpr)
  rw [hfr] at ha
  have hb : (α : M) ∉ Set.range (algebraMap K M) := by
    rintro ⟨c, hc⟩
    have hαc : α = algebraMap K F c := Subtype.ext hc.symm
    have : K⟮α⟯ = ⊥ := by rw [hαc]; exact adjoin_simple_eq_bot_iff.2 (IntermediateField.algebraMap_mem _ c)
    rw [hα] at this
    have h1 : Module.finrank K F = 1 := by
      rw [← finrank_top', this, IntermediateField.finrank_bot]
    rw [hfr] at h1
    exact hpr.one_lt.ne' h1
  obtain ⟨σ, hσ⟩ : ∃ σ : M ≃ₐ[K] M, σ (α : M) ≠ α := by
    by_contra hc
    push Not at hc
    exact hb ((IsGalois.mem_range_algebraMap_iff_fixed (α : M)).2 hc)
  have hb0 : (α : M) ≠ 0 := fun h => hb ⟨0, by rw [map_zero, h]⟩
  have hpow : (α : M) ^ N.index = algebraMap K M a := by
    have := congrArg (fun y : F => (y : M)) ha
    simpa using this.symm
  refine ⟨N.index, (α : M), hpr, ⟨a, hpow.symm⟩, hb, ⟨v (σ (α : M) - α), ?_, ?_⟩, ?_⟩
  · exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 (sub_ne_zero.2 hσ))
  · intro h
    have e : σ (α : M) - α = σ ((α : M) - algebraMap K M h) - ((α : M) - algebraMap K M h) := by
      rw [map_sub, AlgEquiv.commutes]; ring
    rw [e]
    exact (Valuation.map_sub v _ _).trans (by rw [hD, max_self])
  · intro hnp c hc
    have hc0 : algebraMap K M c ≠ 0 := by
      intro h; rw [h, map_zero] at hc
      exact hb0 ((Valuation.zero_iff v).1 hc.symm)
    set u := (α : M) / algebraMap K M c with hu
    have hvu : v u = 1 := by
      rw [hu, map_div₀, hc, div_self ((Valuation.ne_zero_iff v).2 hb0)]
    set ζ := σ (α : M) / α with hz
    have hz1 : ζ ^ N.index = 1 := by
      rw [hz, div_pow, ← map_pow, hpow, AlgEquiv.commutes, div_self]
      rw [← hpow]; exact pow_ne_zero _ hb0
    have hzne : ζ ≠ 1 := by
      intro h; rw [hz, div_eq_one_iff_eq hb0] at h; exact hσ h
    have hnd : ¬ p ∣ N.index := fun h => hnp ((Nat.prime_dvd_prime_iff_eq hp hpr).1 h).symm
    have h1 := valuation_zeta_sub_one hp hp1 hnd hz1 hzne
    have e : σ u - u = (ζ - 1) * u := by
      rw [hu, map_div₀, AlgEquiv.commutes, hz]; field_simp
    have h2 := hI σ u hvu.le
    rw [e, map_mul, h1, hvu, one_mul] at h2
    exact lt_irrefl _ h2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
