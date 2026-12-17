import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.PrimitiveElementSeparable
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.CloseRootApproximation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.AlgebraicallyClosedValuedField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem exists_valuation_lt {α : Type*} (S : Finset α) (f : α → ℝ≥0) (h : ∀ a ∈ S, 0 < f a) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ a ∈ S, ε ≤ f a := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hS
    exact ⟨f a, h a ha, hmin⟩

variable {k Ω : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

theorem mem_adjoin_simple_iff {KK : IntermediateField k Ω} {θ a : Ω} : a ∈ KK ⊔ k⟮θ⟯ ↔ a ∈ adjoin KK {θ} := by
  rw [← restrictScalars_adjoin_eq_sup, mem_restrictScalars]

theorem exists_primitiveElement_of_finite (p : ℕ) [Fact p.Prime] [CharP k p] (hw : ValuedFieldExtensions.trivialValuation k Ω w) {Fb KK LL : IntermediateField k Ω}
    (hFK : Fb ≤ KK) (hKL : KK ≤ LL) (hdense : ∀ z ∈ KK, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ Fb, w (z - y) < ε)
    (hclosed : ∀ z, (∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ KK, w (z - y) < ε) → z ∈ KK)
    (hfin : ∃ m : ℕ, ∀ x : Fin (m + 1) → Ω, (∀ i, x i ∈ LL) →
      ∃ c : Fin (m + 1) → Ω, (∀ i, c i ∈ KK) ∧ c ≠ 0 ∧ ∑ i, c i * x i = 0)
    {ι : Type*} [Fintype ι] (mo : ι → Ω) (hmo : ∀ a, mo a ∈ KK)
    (hgen : ∀ z ∈ LL, ∃ c : ι → Ω, (∀ a, c a ∈ LL) ∧ z = ∑ a, c a ^ p * mo a) :
    ∃ θ ∈ LL, IsSeparable Fb θ ∧ ∀ z ∈ LL, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ Fb ⊔ k⟮θ⟯, w (z - y) < ε := by
  have := finite_of_algDependent hKL hfin
  have := isSeparable_of_powerBasis p hKL mo hmo hgen
  obtain ⟨θ₀, hθ₀⟩ := exists_primitiveElement hKL
  have hθ₀L : θ₀ ∈ LL := by
    have : θ₀ ∈ extendScalars hKL := hθ₀ ▸ mem_adjoin_simple_self KK θ₀
    exact this
  have hsepE : ∀ z ∈ LL, IsSeparable KK z := by
    intro z hz
    have h1 := Algebra.IsSeparable.isSeparable KK (⟨z, hz⟩ : extendScalars hKL)
    unfold IsSeparable at h1 ⊢
    rwa [IntermediateField.minpoly_eq] at h1
  set g := minpoly KK θ₀ with hg
  have hgm : g.Monic := minpoly.monic (hsepE θ₀ hθ₀L).isIntegral
  classical
  obtain ⟨ε₀, hε₀, hε₀r⟩ := exists_valuation_lt ((g.aroots Ω).toFinset.erase θ₀) (fun a => w (θ₀ - a)) (by
    intro a ha
    rw [Finset.mem_erase] at ha
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (sub_ne_zero.2 (Ne.symm ha.1))))
  have hB : 0 < (max 1 (w θ₀)) ^ g.natDegree := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  obtain ⟨t, ht0, ht⟩ := exists_between (pow_pos hε₀ g.natDegree)
  obtain ⟨G, hGm, hGd, hGx⟩ := exists_approx_monic hdense g hgm (div_pos ht0 hB)
  have h1 := hGx θ₀
  rw [hg, minpoly.aeval, sub_zero, ← hg, div_mul_cancel₀ _ hB.ne'] at h1
  obtain ⟨θ, hθr, hθc⟩ := exists_close_root w (G.map (algebraMap Fb Ω)) (hGm.map _) θ₀ ε₀ (by
    rw [eval_map_algebraMap, natDegree_map, hGd]; exact lt_of_le_of_lt h1 ht)
  rw [eval_map_algebraMap] at hθr
  set GK : KK[X] := G.map (inclusion hFK).toRingHom with hGK
  have hGKm : GK.Monic := hGm.map _
  have hGKd : GK.natDegree = g.natDegree := by rw [hGK, natDegree_map, hGd]
  have hGKr : aeval θ GK = 0 := by
    rw [hGK, aeval_def, eval₂_map]
    exact hθr
  have hθint : IsIntegral KK θ := ⟨GK, hGKm, hGKr⟩
  have hIsoK : LocalUniformization.HasIsomorphicValueGroup w KK := ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_of_ringEquiv p hw KK KK (by
    ext a
    constructor
    · intro ha
      exact ⟨isSeparable_algebraMap (⟨a, ha⟩ : KK), fun ε hε => ⟨a, ha, by simpa using hε⟩⟩
    · intro ha
      exact hclosed a ha.2)
  have hIsoL : LocalUniformization.HasIsomorphicValueGroup w (KK ⊔ k⟮θ⟯) := ((ValuedFieldExtensions.AlgebraicallyClosedValuedField.ringEquiv_lift hw) KK hIsoK).2 _ le_sup_left (by
    intro a ha
    rw [mem_adjoin_simple_iff] at ha
    have : Algebra.IsAlgebraic KK (adjoin KK {θ}) := isAlgebraic_adjoin (by
      intro x hx; rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hθint)
    exact IntermediateField.isIntegral_iff.1 (Algebra.IsIntegral.isIntegral (⟨a, ha⟩ : adjoin KK {θ})))
  have hkr := ValuedFieldExtensions.AlgebraicallyClosedValuedField.krasner_lemma hw KK (KK ⊔ k⟮θ⟯) θ₀ θ le_sup_left hIsoL (hsepE θ₀ hθ₀L)
    ((le_sup_right : k⟮θ⟯ ≤ KK ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ)) (by
      intro a' ha' hne
      refine lt_of_lt_of_le hθc (hε₀r a' ?_)
      rw [Finset.mem_erase, Multiset.mem_toFinset, mem_aroots']
      exact ⟨hne, (hgm.map _).ne_zero, ha'⟩)
  rw [mem_adjoin_simple_iff] at hkr
  have hle : adjoin KK {θ₀} ≤ adjoin KK {θ} := adjoin_simple_le_iff.2 hkr
  have : FiniteDimensional KK (adjoin KK {θ}) := adjoin.finiteDimensional hθint
  have hmin_le : (minpoly KK θ).natDegree ≤ g.natDegree := by
    rw [← hGKd]; exact natDegree_le_of_dvd (minpoly.dvd KK θ hGKr) hGKm.ne_zero
  have heq : adjoin KK {θ₀} = adjoin KK {θ} := eq_of_le_of_finrank_le hle (by
    rw [adjoin.finrank hθint, adjoin.finrank (hsepE θ₀ hθ₀L).isIntegral]; exact hmin_le)
  have hLθ : ∀ z, z ∈ LL ↔ z ∈ adjoin KK {θ} := by
    intro z
    rw [← heq, hθ₀, mem_extendScalars]
  have hθL : θ ∈ LL := (hLθ θ).2 (mem_adjoin_simple_self KK θ)
  have hdeg_eq : (minpoly KK θ).natDegree = g.natDegree := by
    rw [← adjoin.finrank hθint, ← heq, adjoin.finrank (hsepE θ₀ hθ₀L).isIntegral]
  have hGKeq : GK = minpoly KK θ :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθint) hGKm (minpoly.dvd KK θ hGKr) (by rw [hGKd, hdeg_eq])
  have hGsep : G.Separable := by
    have h2 : GK.Separable := by rw [hGKeq]; exact hsepE θ hθL
    exact (separable_map _).1 h2
  refine ⟨θ, hθL, hGsep.of_dvd (minpoly.dvd Fb θ hθr), fun z hz ε hε => ?_⟩
  have hz' : z ∈ (adjoin KK {θ}).toSubalgebra := (hLθ z).1 hz
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨P, rfl⟩ := hz'
  have hB' : 0 < (max 1 (w θ)) ^ P.natDegree := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  choose f hf hfε using fun i : ℕ => hdense (P.coeff i) (P.coeff i).2 _ (div_pos hε hB')
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), f i * θ ^ i, sum_mem fun i _ => mul_mem
    ((le_sup_left : Fb ≤ Fb ⊔ k⟮θ⟯) (hf i))
    (pow_mem ((le_sup_right : k⟮θ⟯ ≤ Fb ⊔ k⟮θ⟯) (mem_adjoin_simple_self k θ)) i), ?_⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine w.map_sum_lt hε.ne' fun i hi => ?_
  have h3 : P.coeff i • θ ^ i - f i * θ ^ i = ((P.coeff i : Ω) - f i) * θ ^ i := by
    rw [Algebra.smul_def, sub_mul]; rfl
  rw [h3, map_mul, map_pow]
  have h4 : w θ ^ i ≤ (max 1 (w θ)) ^ P.natDegree :=
    (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  calc w ((P.coeff i : Ω) - f i) * w θ ^ i ≤ w ((P.coeff i : Ω) - f i) * (max 1 (w θ)) ^ P.natDegree := by gcongr
    _ < ε / (max 1 (w θ)) ^ P.natDegree * (max 1 (w θ)) ^ P.natDegree := by
        exact mul_lt_mul_of_pos_right (hfε i) hB'
    _ = ε := div_mul_cancel₀ _ hB'.ne'

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
