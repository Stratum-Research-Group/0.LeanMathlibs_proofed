import Desingularization.SemistableReduction.AbhyankarInequality.NestedEvaluation
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_adjoin_of_trdeg_le_card {K : IntermediateField k Ω} {n : ℕ} (hn : Algebra.trdeg k K = n) {ι : Type} [Fintype ι]
    (t : ι → Ω) (htK : ∀ i, t i ∈ K) (ht : AlgebraicIndependent k t) (hcard : n ≤ Fintype.card ι) :
    ∀ a ∈ K, IsIntegral (adjoin k (Set.range t)) a := by
  intro a haK
  by_contra hint
  have htr : Transcendental (Algebra.adjoin k (Set.range t)) a := by
    intro halg
    exact hint ((isAlgebraic_adjoin_iff.2 halg).isIntegral)
  have h1 : AlgebraicIndependent k (fun o : Option ι => o.elim a t) :=
    AlgebraicIndependent.option_iff.2 ⟨ht, htr⟩
  let f : Option ι → K := fun o => ⟨o.elim a t, by cases o <;> simp [haK, htK]⟩
  have h2 : AlgebraicIndependent k f := AlgebraicIndependent.of_comp K.val (by
    convert h1 using 1; funext o; cases o <;> rfl)
  have h3 := h2.lift_cardinalMk_le_trdeg
  rw [hn] at h3
  simp [Cardinal.mk_fintype] at h3
  norm_cast at h3
  omega

theorem exists_trdeg_le_of_not_hasPosCorank (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K]
    (hc : ¬ LocalMonomialization.HasPosCorank w K) :
    ∃ (n R S : ℕ) (x : Fin R → Ω) (W : Fin S → Ω), Algebra.trdeg k K = n ∧ n ≤ R + S ∧
      (∀ i, x i ∈ K) ∧ Desingularization.MultiplicativelyIndependentValues w x ∧ (∀ l, W l ∈ K) ∧ Desingularization.AlgebraicIndependentResidues k w W := by
  obtain ⟨n, hn⟩ := AbhyankarIndependence.exists_trdeg_eq_nat K
  obtain ⟨x, hxK, hx⟩ := AbhyankarIndependence.exists_multiplicativelyIndependentValues_of_mem hw K
  obtain ⟨W, hWK, hW⟩ := AbhyankarIndependence.exists_algebraicIndependentResidues_of_mem hw K
  refine ⟨n, _, _, x, W, hn, ?_, hxK, hx, hWK, hW⟩
  unfold LocalMonomialization.HasPosCorank at hc
  rw [not_lt, hn] at hc
  exact_mod_cast hc

theorem exists_finiteDimensional_of_isIntegral {K K₀ : IntermediateField k Ω} [Algebra.EssFiniteType k K]
    (hint : ∀ a ∈ K, IsIntegral K₀ a) :
    ∃ K₁ : IntermediateField K₀ Ω, FiniteDimensional K₀ K₁ ∧ ∀ a ∈ K, a ∈ K₁ := by
  obtain ⟨s, hs⟩ := IntermediateField.essFiniteType_iff.1 ‹Algebra.EssFiniteType k K›
  refine ⟨adjoin K₀ (s : Set Ω), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun a ha =>
      hint a (by rw [← hs]; exact subset_adjoin k _ ha)
  · intro a ha
    rw [← hs] at ha
    have : adjoin k (s : Set Ω) ≤ (adjoin K₀ (s : Set Ω)).restrictScalars k :=
      adjoin_le_iff.2 (fun z hz => subset_adjoin K₀ _ hz)
    exact this ha

theorem eq_zero_of_mem_adjoin_of_evalNested_independent {R S : ℕ} (x : Fin R → Ω) (W : Fin S → Ω) {m : ℕ} (a : Fin m → Ω)
    (horth : ∀ P : Fin m → MvPolynomial (Fin R) (MvPolynomial (Fin S) k),
      ∑ i, evalNested x W (P i) * a i = 0 → ∀ i, P i = 0)
    (b : Fin m → Ω) (hb : ∀ i, b i ∈ adjoin k (Set.range (Sum.elim x W)))
    (h : ∑ i, b i * a i = 0) : ∀ i, b i = 0 := by
  refine eq_zero_of_sum_mul_eq_zero_of_mem_intermediateFieldAdjoin a (fun c hc hs => ?_) b hb h
  choose P hP using fun i => exists_evalNested_of_mem_adjoin (k := k) x W (hc i)
  have := horth P (by simp only [← hP]; exact hs)
  intro i; rw [hP i, this i]; simp [evalNested]

def HasIndependenceBound {R S : ℕ} (x : Fin R → Ω) (W : Fin S → Ω) (K : IntermediateField k Ω) (D : ℕ) : Prop :=
  ∀ (m : ℕ) (a : Fin m → Ω), (∀ i, a i ∈ K) →
    (∀ P : Fin m → MvPolynomial (Fin R) (MvPolynomial (Fin S) k),
      ∑ i, evalNested x W (P i) * a i = 0 → ∀ i, P i = 0) → m ≤ D

theorem exists_hasIndependenceBound_of_not_hasPosCorank (hw : IsTrivialOnBase k Ω w) (K : IntermediateField k Ω) [Algebra.EssFiniteType k K]
    (hc : ¬ LocalMonomialization.HasPosCorank w K) :
    ∃ (R S : ℕ) (x : Fin R → Ω) (W : Fin S → Ω) (D : ℕ), Algebra.trdeg k K = (R + S : ℕ) ∧
      (∀ i, x i ∈ K) ∧ Desingularization.MultiplicativelyIndependentValues w x ∧ (∀ l, W l ∈ K) ∧ Desingularization.AlgebraicIndependentResidues k w W ∧ HasIndependenceBound x W K D := by
  obtain ⟨n, R, S, x, W, hn, hle, hxK, hx, hWK, hW⟩ := exists_trdeg_le_of_not_hasPosCorank hw K hc
  have hRS : R + S ≤ n := by
    let x' : Fin R → K := fun i => ⟨x i, hxK i⟩
    let W' : Fin S → K := fun i => ⟨W i, hWK i⟩
    exact AbhyankarIndependence.add_le_trdeg_of_independent hn ((AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff x').2 hx)
      ((AbhyankarIndependence.algebraicIndependentResidues_restrict_iff W').2 hW)
  have hint := isIntegral_adjoin_of_trdeg_le_card hn (Sum.elim x W) (fun i => by cases i <;> simp [hxK, hWK])
    (AbhyankarIndependence.algebraicIndependent_sumElim hx hW) (by simpa using hle)
  obtain ⟨K₁, hfd, hK₁⟩ := exists_finiteDimensional_of_isIntegral (K := K) hint
  refine ⟨R, S, x, W, Module.finrank (adjoin k (Set.range (Sum.elim x W))) K₁,
    by rw [hn]; congr 1; omega, hxK, hx, hWK, hW, ?_⟩
  intro m a haK horth
  exact le_finrank_of_linearIndependent K₁ a (fun i => hK₁ _ (haK i)) (eq_zero_of_mem_adjoin_of_evalNested_independent x W a horth)

theorem pow_sub_eq_div_of_pow_mul_eq {A X Y : ℝ≥0} {i j : ℕ} (hij : i < j) (hA : A ≠ 0) (hY : Y ≠ 0)
    (e : A ^ i * X = A ^ j * Y) : A ^ (j - i) = X / Y := by
  rw [eq_div_iff hY]
  have : A ^ j = A ^ i * A ^ (j - i) := by rw [← pow_add]; congr 1; omega
  rw [this, mul_assoc] at e
  exact (mul_left_cancel₀ (pow_ne_zero _ hA) e).symm

theorem prod_pow_div_prod_pow_eq_prod_zpow_sub {R : ℕ} {x : Fin R → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) (d d' : Fin R →₀ ℕ) :
    (∏ l, w (x l) ^ d l) / (∏ l, w (x l) ^ d' l) = ∏ l, w (x l) ^ ((d l : ℤ) - d' l) := by
  have hne : ∀ l, w (x l) ≠ 0 := fun l => by simpa using hx.1 l
  simp_rw [zpow_sub₀ (hne _), zpow_natCast]
  rw [Finset.prod_div_distrib]

theorem exists_pow_valuation_eq_prod_of_hasIndependenceBound {R S : ℕ} {x : Fin R → Ω} {W : Fin S → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x) (hW : Desingularization.AlgebraicIndependentResidues k w W)
    {K : IntermediateField k Ω} {D : ℕ} (hbound : HasIndependenceBound x W K D) (a : Ω) (haK : a ∈ K)
    (ha : a ≠ 0) : ∃ j, 0 < j ∧ j ≤ D ∧ ∃ γ : Fin R → ℤ, w a ^ j = ∏ l, w (x l) ^ γ l := by
  by_contra hcon
  push Not at hcon
  have hwa : w a ≠ 0 := by simpa using ha
  have := hbound (D+1) (fun i => a ^ (i : ℕ)) (fun i => pow_mem haK _)
    (eq_zero_of_sum_evalNested_mul_of_values_distinct hx hW _ (fun i => pow_ne_zero _ ha) (fun i j d d' e => by
      by_contra hij
      simp only [map_pow] at e
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact hcon (j - i) (by omega) (by omega) (fun l => (d l : ℤ) - d' l)
          (by rw [pow_sub_eq_div_of_pow_mul_eq h hwa (prod_valuation_pow_ne_zero hx _) e, prod_pow_div_prod_pow_eq_prod_zpow_sub hx])
      · exact hcon (i - j) (by omega) (by omega) (fun l => (d' l : ℤ) - d l)
          (by rw [pow_sub_eq_div_of_pow_mul_eq h hwa (prod_valuation_pow_ne_zero hx _) e.symm, prod_pow_div_prod_pow_eq_prod_zpow_sub hx])))
  omega

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
