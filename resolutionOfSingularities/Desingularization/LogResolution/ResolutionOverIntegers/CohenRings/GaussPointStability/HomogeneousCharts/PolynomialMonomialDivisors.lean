import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.AdjoinedVariablesPrimeElements
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.LaurentMonomialUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeNearness
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.PolynomialMonomialPrimes
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def toAdjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') : D →ₐ[k] adjoinVars D v :=
  ((IsScalarTower.toAlgHom k K K').comp D.val).codRestrict (adjoinVars D v) (fun a =>
    Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨a, a.2, by simp⟩)))

theorem coe_toAdjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (a : D) :
    ((toAdjoinVars D v a : adjoinVars D v) : K') = algebraMap K K' (a : K) := rfl

theorem var_isUnitIn_or_isPrimeElementIn_localizationAt (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (Q : Ideal (adjoinVars D v)) (hQ : Q.IsPrime) (j : Fin l) :
    IsUnitIn (localizationAt (adjoinVars D v) Q) (v j) ∨ IsPrimeElementIn (localizationAt (adjoinVars D v) Q) (v j) := by
  set vb : adjoinVars D v := ⟨v j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩
  by_cases h : vb ∈ Q
  · right
    exact isPrimeElementIn_localizationAt_of_le (adjoinVars D v) (adjoinVars D v) Q hQ vb h le_rfl (le_localizationAt _ Q)
      (fun z hz => ⟨1, one_mem_primeComplement _ Q hQ, by rwa [one_mul]⟩) (isPrimeElementIn_adjoinVars_var D v hv j)
  · left
    exact isUnitIn_localizationAt _ Q ⟨vb, h, rfl⟩

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K} {U : PointSpace k K}

theorem coordinate_isUnitIn_or_isPrimeElementIn_localizationAt (hPF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogCoordIsUnitOrPrime k) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (Q : Ideal (adjoinVars c.A v)) (hQ : Q.IsPrime) (i : Fin c.n) (hα : c.C.α i ≠ 0) :
    IsUnitIn (localizationAt (adjoinVars c.A v) Q) (algebraMap K K' ((c.xA i : c.A) : K)) ∨
      IsPrimeElementIn (localizationAt (adjoinVars c.A v) Q) (algebraMap K K' ((c.xA i : c.A) : K)) := by
  set ι := toAdjoinVars c.A v
  set p₀ : Ideal c.A := Q.comap ι with hp₀def
  have := hQ
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime ι Q
  set R₀ := localizationAt c.A p₀ with hR₀def
  have hR₀ : R₀ ∈ spec c.A := ⟨p₀, hp₀, rfl⟩
  have hoff : ∀ b : c.A, b ∉ p₀ → algebraMap K K' (b : K) ∈ primeComplement (adjoinVars c.A v) Q := fun b hb => ⟨ι b, hb, rfl⟩
  have hR₀R : ∀ z ∈ R₀, algebraMap K K' z ∈ localizationAt (adjoinVars c.A v) Q := by
    have hle : R₀ ≤ (localizationAt (adjoinVars c.A v) Q).comap (IsScalarTower.toAlgHom k K K') := by
      refine Algebra.adjoin_le ?_
      rintro z (hz | ⟨b, hb, rfl⟩)
      · exact le_localizationAt (adjoinVars c.A v) Q (ι ⟨z, hz⟩).2
      · show algebraMap K K' (b : K)⁻¹ ∈ localizationAt (adjoinVars c.A v) Q
        rw [map_inv₀]
        exact inv_mem_localizationAt (adjoinVars c.A v) Q (hoff b hb)
    exact fun z hz => hle hz
  rcases hPF K p π U c R₀ hR₀ i hα with hU | hP
  · left
    refine ⟨hR₀R _ hU.1, (map_ne_zero _).2 hU.2.1, ?_⟩
    rw [← map_inv₀]; exact hR₀R _ hU.2.2
  · set xb : (adjoinVars c.A v) := ι (c.xA i)
    by_cases hxQ : xb ∈ Q
    · right
      have hAR₀ : c.A ≤ R₀ := fun a ha => Algebra.subset_adjoin (Or.inl ha)
      have hBD : (adjoinVars c.A v) ≤ adjoinVars R₀ v := by
        refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
        intro z hz
        obtain ⟨d, hd, rfl⟩ := mem_mapToExtensionField.1 hz
        exact mem_mapToExtensionField.2 ⟨d, hAR₀ hd, rfl⟩
      have hDR : adjoinVars R₀ v ≤ localizationAt (adjoinVars c.A v) Q := by
        refine Algebra.adjoin_le ?_
        rintro z (hz | ⟨j, rfl⟩)
        · obtain ⟨d, hd, rfl⟩ := mem_mapToExtensionField.1 hz
          exact hR₀R d hd
        · exact le_localizationAt (adjoinVars c.A v) Q (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
      have hD : ∀ z ∈ adjoinVars R₀ v, ∃ s ∈ primeComplement (adjoinVars c.A v) Q, s * z ∈ (adjoinVars c.A v) := by
        refine exists_mul_mem_of_mem_adjoin (adjoinVars c.A v) (primeComplement (adjoinVars c.A v) Q) (one_mem_primeComplement (adjoinVars c.A v) Q hQ) (mul_mem_primeComplement (adjoinVars c.A v) Q hQ) (primeComplement_subset (adjoinVars c.A v) Q) _ ?_
        rintro z (hz | ⟨j, rfl⟩)
        · obtain ⟨d, hd, rfl⟩ := mem_mapToExtensionField.1 hz
          obtain ⟨_, ⟨s, hs, rfl⟩, hsd⟩ := exists_mul_mem_of_mem_localizationAt c.A p₀ hp₀ d hd
          refine ⟨_, hoff s hs, ?_⟩
          rw [← map_mul]
          exact (ι ⟨_, hsd⟩).2
        · exact ⟨1, one_mem_primeComplement (adjoinVars c.A v) Q hQ, by rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩
      exact isPrimeElementIn_localizationAt_of_le (adjoinVars c.A v) (adjoinVars R₀ v) Q hQ xb hxQ hBD hDR hD (isPrimeElementIn_adjoinVars_algebraMap R₀ v hv _ hP)
    · left
      exact isUnitIn_localizationAt (adjoinVars c.A v) Q ⟨xb, hxQ, rfl⟩

end

theorem prod_map_flatMap_replicate {ι M : Type*} [CommMonoid M] (f : ι → M) (e : ι → ℕ) (l0 : List ι) :
    ((l0.flatMap (fun a => List.replicate (e a) a)).map f).prod = (l0.map (fun a => f a ^ e a)).prod := by
  induction l0 with
  | nil => simp
  | cons a l0 ih => simp [List.flatMap_cons, List.map_append, List.prod_append, List.prod_replicate, ih]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.PolynomialMonomialPrimes

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.PolynomialMonomialPrimes
universe u

theorem divisorOfMonomialEqUnitMulMonomial_of_isUnitOrPrime (k : Type u) [CommRing k] [IsNoetherianRing k] (hPF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogCoordIsUnitOrPrime k) :
    LaurentMonomialUnits.DivisorOfMonomialEqUnitMulMonomial k := by
  intro K K' _ _ _ _ _ _ _ _ p _ π U c l v hv _ R hR _ m hmR hm0 hdiv
  obtain ⟨N, hN⟩ := hdiv
  letI : BEq (Fin c.n ⊕ Fin l) := instBEqOfDecidableEq
  obtain ⟨Q, hQ, rfl⟩ := hR
  set x' : Fin c.n → K' := fun i => algebraMap K K' ((c.xA i : c.A) : K) with hx'
  set f : Fin c.n ⊕ Fin l → K' := Sum.elim x' v with hf
  set e : Fin c.n ⊕ Fin l → ℕ := Sum.elim (fun i => N * c.C.α i) (fun _ => N) with he
  set L := (Finset.univ : Finset (Fin c.n ⊕ Fin l)).toList.flatMap (fun a => List.replicate (e a) a) with hL
  have hBR : ∀ z ∈ adjoinVars c.A v, z ∈ localizationAt (adjoinVars c.A v) Q := fun z hz => le_localizationAt _ Q hz
  have hfR : ∀ a, f a ∈ localizationAt (adjoinVars c.A v) Q := by
    rintro (i | j)
    · exact hBR _ (toAdjoinVars c.A v (c.xA i)).2
    · exact hBR _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  have hmemL : ∀ a ∈ L, e a ≠ 0 := by
    intro a ha
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 ha
    obtain ⟨hne, rfl⟩ := List.mem_replicate.1 hb
    exact hne
  have hαL : ∀ i, Sum.inl i ∈ L → c.C.α i ≠ 0 := fun i hi h => hmemL _ hi (by simp [he, h])
  have huop : ∀ a ∈ L, IsUnitIn (localizationAt (adjoinVars c.A v) Q) (f a) ∨ IsPrimeElementIn (localizationAt (adjoinVars c.A v) Q) (f a) := by
    rintro (i | j) ha
    · exact coordinate_isUnitIn_or_isPrimeElementIn_localizationAt hPF c v hv Q hQ i (hαL i ha)
    · exact var_isUnitIn_or_isPrimeElementIn_localizationAt c.A v hv Q hQ j
  have hprod : (L.map f).prod =
      (algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) * ∏ j, v j) ^ N := by
    rw [hL, prod_map_flatMap_replicate, Finset.prod_map_toList, Fintype.prod_sum_type]
    simp only [hf, he, Sum.elim_inl, Sum.elim_inr, hx', mul_pow, ← Finset.prod_pow]
    congr 1
    simp only [map_prod, map_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, ← Finset.prod_pow, ← pow_mul]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [mul_comm]
  have hrm : ((algebraMap K K' (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) * ∏ j, v j) ^ N / m) * m =
      (L.map f).prod := by
    rw [div_mul_cancel₀ _ hm0, hprod]
  obtain ⟨u, hu, L', hL'L, hmeq⟩ := exists_eq_unit_mul_sublist_prod_of_dvd f hfR L huop m hmR hm0 _ hN hrm
  refine ⟨fun i => @List.count _ instBEqOfDecidableEq (Sum.inl i) L',
    fun j => @List.count _ instBEqOfDecidableEq (Sum.inr j) L', u, ?_, hu, ?_⟩
  · intro i hi
    refine List.count_eq_zero_of_not_mem (fun h => hαL i (hL'L _ h) (c.C.α_zero i hi))
  · rw [hmeq, Finset.prod_list_map_count, mul_assoc]
    congr 1
    rw [Finset.prod_subset (Finset.subset_univ _) (fun a _ ha => by
      rw [List.count_eq_zero_of_not_mem (fun h => ha (List.mem_toFinset.2 h)), pow_zero]),
      Fintype.prod_sum_type]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
