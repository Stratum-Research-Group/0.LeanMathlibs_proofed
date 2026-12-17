import Desingularization.FunctorialResolution.NormalizedChartIdeals.ReesRestriction
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartIdeals

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

section

variable {k C C' : Type u} [Field k] [CommRing C] [CommRing C'] [Algebra k C] [Algebra k C']

theorem fitting_idempotent_facts_of_localization (χ : C →+* C') (hχk : ∀ a : k, χ (algebraMap k C a) = algebraMap k C' a)
    (T ε : C) (T' : C') (hT : χ T = T') (hχε : χ ε = 1) (hidem : IsIdempotentElem ε)
    (hTnzd : T ∈ nonZeroDivisors C) [IsReduced C]
    (hloc : letI := χ.toAlgebra; IsLocalization.Away ε C')
    (hfg : letI := polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] C) (D : ℕ)
    (hrel : letI := polynomialAlgebraOf (k := k) T'; ∀ P : PrimeSpectrum (Localization.Away T'),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away T') P.asIdeal.ResidueField
        (KaehlerDifferential k[X] (Localization.Away T'))) = D) :
    letI := polynomialAlgebraOf (k := k) T;
    (∀ j < D, ∀ x ∈ fittingIdeal C (KaehlerDifferential k[X] C) j, ε * x = 0) ∧
      (∀ j, D ≤ j → ∃ N : ℕ, ε * T ^ N ∈ fittingIdeal C (KaehlerDifferential k[X] C) j) := by
  letI iC : Algebra k[X] C := polynomialAlgebraOf (k := k) T
  letI iC' : Algebra k[X] C' := polynomialAlgebraOf (k := k) T'
  letI iCC : Algebra C C' := χ.toAlgebra
  haveI : IsLocalization.Away ε C' := hloc
  haveI : Algebra.FiniteType k[X] C := hfg
  have hχ : (χ.comp (algebraMap k C)) = algebraMap k C' := RingHom.ext hχk
  haveI : IsScalarTower k[X] C C' := IsScalarTower.of_algebraMap_eq fun p => by
    show Polynomial.aeval T' p = χ (Polynomial.aeval T p)
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hχ, hT]
  have hfg' : Algebra.FiniteType k[X] C' :=
    KaehlerLocalization.finiteType_of_localization (R := k[X]) (B := C) (B' := C') ε
  have hmap : ∀ j, fittingIdeal C' (KaehlerDifferential k[X] C') j =
      (fittingIdeal C (KaehlerDifferential k[X] C) j).map (algebraMap C C') := fun j =>
    KaehlerLocalization.fittingIdeal_kaehler_map (R := k[X]) (B := C) (B' := C') ε j
  have hker : ∀ c : C, algebraMap C C' c = 0 → ε * c = 0 := by
    intro c hc
    obtain ⟨⟨m, hm⟩, hmc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers ε) C' c).1 hc
    obtain ⟨a, rfl⟩ := hm
    have hmc' : ε ^ a * c = 0 := hmc
    calc ε * c = ε ^ (a + 1) * c := by rw [hidem.pow_succ_eq]
      _ = ε * (ε ^ a * c) := by ring
      _ = 0 := by rw [hmc', mul_zero]
  refine ⟨fun j hj x hx => ?_, fun j hj => ?_⟩
  · have hx' : algebraMap C C' x ∈ fittingIdeal C' (KaehlerDifferential k[X] C') j := by
      rw [hmap]; exact Ideal.mem_map_of_mem _ hx
    obtain ⟨h, n, hn⟩ := isNilpotent_of_mem_fittingIdeal_of_lt_fiberRank (k := k) T' hj hfg' hrel _ hx'
    have h0 : ε * (T ^ h * x ^ n) = 0 := by
      apply hker
      rw [map_mul, map_pow, map_pow]
      exact (congrArg (fun y => y ^ h * algebraMap C C' x ^ n) hT).trans hn
    have h1 : ε * x ^ n = 0 := by
      have h2 : T ^ h * (ε * x ^ n) = 0 := by rw [← h0]; ring
      exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hTnzd h)).1 h2
    have hnil : IsNilpotent (ε * x) := ⟨n + 1, by
      calc (ε * x) ^ (n + 1) = (ε * x ^ n) * (ε ^ n * x) := by ring
        _ = 0 := by rw [h1, zero_mul]⟩
    exact hnil.eq_zero
  · obtain ⟨h, hh⟩ := exists_pow_mem_fittingIdeal_of_fiberRank_le (k := k) T' hj hfg' hrel
    rw [hmap] at hh
    obtain ⟨⟨y, ⟨m, hm⟩⟩, hy⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers ε) C').1 hh
    obtain ⟨a, rfl⟩ := hm
    refine ⟨h, ?_⟩
    have hεa : algebraMap C C' (ε ^ a) = 1 := by
      show χ (ε ^ a) = 1
      rw [map_pow, hχε, one_pow]
    have hy' : T' ^ h = algebraMap C C' (y : C) := by
      have := hy
      simp only [hεa, mul_one] at this
      exact this
    have hz : algebraMap C C' (T ^ h - y) = 0 := by
      rw [map_sub, map_pow]
      show χ T ^ h - algebraMap C C' (y : C) = 0
      rw [hT, hy', sub_self]
    have hz' := hker _ hz
    have he : ε * T ^ h = ε * (y : C) := by linear_combination hz'
    rw [he]
    exact Ideal.mul_mem_left _ _ y.2

end

section

variable (k : Type u) [Field k] [PerfectField k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  [IsLocalization (nonZeroDivisors A) K]

theorem degreeZeroElem_eq_elem {Q : BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) : Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q x = Q.generator hx := by
  unfold Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement
  exact dif_pos hx

theorem isIdempotentElem_elem {Q : BigradedData A K} {x : K} (hx : x ∈ Q.piece 0) (hidem : IsIdempotentElem x) : IsIdempotentElem (Q.generator hx) := by
  apply Subtype.ext
  show bigradedMonomial 0 x * bigradedMonomial 0 x = bigradedMonomial 0 x
  rw [bigradedMonomial, AddMonoidAlgebra.single_mul_single, add_zero, hidem.eq]

theorem sum_degreeZeroElem_eq_one {Q : BigradedData A K} {s : Finset ℕ} {e : ℕ → K} (hD : Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) :
    ∑ D ∈ s, Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) = 1 := by
  obtain ⟨hmem, -, hsum, -⟩ := hD
  apply Subtype.ext
  calc ((∑ D ∈ s, Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D) : Q.bigradedAlgebra) :
          AddMonoidAlgebra K (ℕ × ℕ))
        = ∑ D ∈ s, AddMonoidAlgebra.single (0 : ℕ × ℕ) (e D) := by
          rw [AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun D hDs => ?_
          rw [degreeZeroElem_eq_elem (hmem D hDs).1]
          rfl
      _ = AddMonoidAlgebra.single (0 : ℕ × ℕ) (∑ D ∈ s, e D) := by
          first
            | exact (map_sum (AddMonoidAlgebra.singleAddHom (0 : ℕ × ℕ)) e s).symm
            | exact (Finsupp.single_finsetSum _ _ _).symm
            | simp [AddMonoidAlgebra.single_finsetSum]
      _ = ((1 : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) := by
          rw [hsum]
          rfl

private lemma chart_finiteType_over_parameter {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (k : Type u) [Field k]
    [Algebra k A] [Algebra.FiniteType k A] (Q : BigradedData A K) (hFG : Q.bigradedAlgebra.FG) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    Algebra.FiniteType k[X] (Q.Chart h₁ h₂) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  have hA : (algebraMap k A).FiniteType := RingHom.finiteType_algebraMap.2 inferInstance
  have hB : (algebraMap A Q.bigradedAlgebra).FiniteType :=
    RingHom.finiteType_algebraMap.2 ((Subalgebra.fg_iff_finiteType _).1 hFG)
  have hC : (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)).FiniteType :=
    haveI := IsLocalization.Away.finitePresentation (Q.generator h₁ * Q.generator h₂) (S := Q.Chart h₁ h₂)
    RingHom.finiteType_algebraMap.2 inferInstance
  have hk : ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).FiniteType := by
    rw [IsScalarTower.algebraMap_eq A Q.bigradedAlgebra (Q.Chart h₁ h₂)]
    exact (hC.comp hB).comp hA
  have hcomp : (algebraMap k[X] (Q.Chart h₁ h₂)).comp Polynomial.C =
      (algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A) := by
    ext a
    show Polynomial.aeval (Q.chartParameter h₁ h₂) (Polynomial.C a) = _
    rw [Polynomial.aeval_C]
    rfl
  rw [← hcomp] at hk
  exact RingHom.finiteType_algebraMap.1 (RingHom.FiniteType.of_comp_finiteType hk)

theorem chartFittingIdeal_idempotent_facts (hft : Algebra.FiniteType k A) (hred : IsReduced A) (𝔠 IS : Ideal A) (Q : BigradedData A K)
    (hR : IsReesData Q 𝔠 IS) (s : Finset ℕ) (e : ℕ → K) (hD : Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s e) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    ∀ D ∈ s, (∀ j < D, ∀ x ∈ chartFittingIdeal k Q h₁ h₂ j,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * x = 0) ∧
      (∀ j, D ≤ j → ∃ N : ℕ,
        algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Desingularization.FunctorialResolution.ChainConstruction.degreeZeroElement Q (e D)) * Q.chartParameter h₁ h₂ ^ N ∈ chartFittingIdeal k Q h₁ h₂ j) := by
  intro D hDs
  haveI := hft
  haveI := hred
  have hFG : Q.bigradedAlgebra.FG := normalBirees_fg k A K 𝔠 IS Q hR
  obtain ⟨hmem, hidem⟩ := hD.1 D hDs
  rw [degreeZeroElem_eq_elem hmem]
  haveI : IsReduced (Q.Chart h₁ h₂) := ChartEmbedding.isReduced_chart Q h₁ h₂
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI : Algebra k ((restrictAway Q (e D)).Chart (algebraMap_mem_restrictAway Q (e D) h₁)
      (algebraMap_mem_restrictAway Q (e D) h₂)) :=
    ((algebraMap A _).comp (algebraMap k A)).toAlgebra
  have hrel := ((hD.2.2.2 D hDs (restrictAway Q (e D)) (restrictAway_isRestriction Q (e D)))
    n n' _ _ (algebraMap_mem_restrictAway Q (e D) h₁) (algebraMap_mem_restrictAway Q (e D) h₂)).2
  exact fitting_idempotent_facts_of_localization (k := k) (restrictChart Q (e D) h₁ h₂)
    (fun a => restrictChart_algebraMap_base Q (e D) h₁ h₂ (algebraMap k A a))
    (Q.chartParameter h₁ h₂) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hmem)) _
    (restrictChart_chartParameter Q (e D) h₁ h₂) (restrictChart_elem_idempotent Q h₁ h₂ hmem hidem)
    ((isIdempotentElem_elem hmem hidem).map _) (rees_chart_exceptionalGenerator_mem_nonZeroDivisors h₁ h₂)
    (restrictChart_isLocalization Q h₁ h₂ hmem hidem) (chart_finiteType_over_parameter k Q hFG h₁ h₂) D hrel

end

end Desingularization.FunctorialResolution.NormalizedChartIdeals
