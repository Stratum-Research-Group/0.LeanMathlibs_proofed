import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.MonomialDivisorCondition
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.UnitOrPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.AdjoinedVariablesPrimeElements
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.MonomialDivisors
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.toAdjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') : D →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v :=
  ((IsScalarTower.toAlgHom k K K').comp D.val).codRestrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v) (fun a =>
    Algebra.subset_adjoin (Or.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.mem_mapToExtensionField.2 ⟨a, a.2, by simp⟩)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.coe_toAdjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (a : D) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.toAdjoinVars D v a : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v) : K') = algebraMap K K' (a : K) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.var_isUnitIn_or_isPrimeElementIn_localizationAt (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v)) (hQ : Q.IsPrime) (j : Fin l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v) Q) (v j) ∨ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v) Q) (v j) := by
  set vb : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v := ⟨v j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩
  by_cases h : vb ∈ Q
  · right
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.isPrimeElementIn_localizationAt_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars D v) Q hQ vb h le_rfl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.le_localizationAt _ Q)
      (fun z hz => ⟨1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.one_mem_primeComplement _ Q hQ, by rwa [one_mul]⟩) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.isPrimeElementIn_adjoinVars_var D v hv j)
  · left
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.isUnitIn_localizationAt _ Q ⟨vb, h, rfl⟩

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.coordinate_isUnitIn_or_isPrimeElementIn_localizationAt (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v)) (hQ : Q.IsPrime) (i : Fin c.n) (hα : c.C.α i ≠ 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q) (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) ∨
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q) (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) := by
  set ι := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.toAdjoinVars c.A v
  set p₀ : Ideal c.A := Q.comap ι with hp₀def
  have := hQ
  have hp₀ : p₀.IsPrime := Ideal.comap_isPrime ι Q
  set R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt c.A p₀ with hR₀def
  have hR₀ : R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A := ⟨p₀, hp₀, rfl⟩
  have hoff : ∀ b : c.A, b ∉ p₀ → algebraMap K K' (b : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.primeComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q :=
    fun b hb => ⟨ι b, hb, rfl⟩
  have hR₀R : ∀ z ∈ R₀, algebraMap K K' z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q := by
    have hle : R₀ ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q).comap (IsScalarTower.toAlgHom k K K') := by
      refine Algebra.adjoin_le ?_
      rintro z (hz | ⟨b, hb, rfl⟩)
      · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.le_localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q (ι ⟨z, hz⟩).2
      · show algebraMap K K' (b : K)⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q
        rw [map_inv₀]
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.inv_mem_localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q (hoff b hb)
    exact fun z hz => hle hz
  rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartCoordIsUnitOrPrime k K p π U c R₀ hR₀ i hα with hU | hP
  · left
    refine ⟨hR₀R _ hU.1, (map_ne_zero _).2 hU.2.1, ?_⟩
    rw [← map_inv₀]; exact hR₀R _ hU.2.2
  · set xb : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) := ι (c.σ (c.C.coord i))
    by_cases hxQ : xb ∈ Q
    · right
      have hAR₀ : c.A ≤ R₀ := fun a ha => Algebra.subset_adjoin (Or.inl ha)
      have hBD : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars R₀ v := by
        refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
        intro z hz
        obtain ⟨d, hd, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.mem_mapToExtensionField.1 hz
        exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.mem_mapToExtensionField.2 ⟨d, hAR₀ hd, rfl⟩
      have hDR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars R₀ v ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q := by
        refine Algebra.adjoin_le ?_
        rintro z (hz | ⟨j, rfl⟩)
        · obtain ⟨d, hd, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.mem_mapToExtensionField.1 hz
          exact hR₀R d hd
        · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.le_localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
      have hD : ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars R₀ v, ∃ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.primeComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q, s * z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) := by
        refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.exists_mul_mem_of_mem_adjoin (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.primeComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.one_mem_primeComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q hQ)
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.mul_mem_primeComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q hQ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.primeComplement_subset (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q) _ ?_
        rintro z (hz | ⟨j, rfl⟩)
        · obtain ⟨d, hd, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.mem_mapToExtensionField.1 hz
          obtain ⟨_, ⟨s, hs, rfl⟩, hsd⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.exists_mul_mem_of_mem_localizationAt c.A p₀ hp₀ d hd
          refine ⟨_, hoff s hs, ?_⟩
          rw [← map_mul]
          exact (ι ⟨_, hsd⟩).2
        · exact ⟨1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.one_mem_primeComplement (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q hQ, by
            rw [one_mul]; exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.isPrimeElementIn_localizationAt_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars R₀ v) Q hQ xb hxQ hBD hDR hD
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.isPrimeElementIn_adjoinVars_algebraMap R₀ v hv _ hP)
    · left
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.isUnitIn_localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q ⟨xb, hxQ, rfl⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.prod_map_flatMap_replicate {ι M : Type*} [CommMonoid M] (f : ι → M) (e : ι → ℕ) (l0 : List ι) :
    ((l0.flatMap (fun a => List.replicate (e a) a)).map f).prod =
      (l0.map (fun a => f a ^ e a)).prod := by
  induction l0 with
  | nil => simp
  | cons a l0 ih =>
    simp [List.flatMap_cons, List.map_append, List.prod_append, List.prod_replicate, ih]

end

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.divisorOfMonomialEqUnitMulMonomial (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime.DivisorOfMonomialEqUnitMulMonomial k := by
  intro K K' _ _ _ _ _ _ _ _ p _ π U c l v hv _ R hR _ m hmR hm0 hdiv
  obtain ⟨N, hN⟩ := hdiv
  letI : BEq (Fin c.n ⊕ Fin l) := instBEqOfDecidableEq
  obtain ⟨Q, hQ, rfl⟩ := hR
  set x' : Fin c.n → K' := fun i => algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K) with hx'
  set f : Fin c.n ⊕ Fin l → K' := Sum.elim x' v with hf
  set e : Fin c.n ⊕ Fin l → ℕ := Sum.elim (fun i => N * c.C.α i) (fun _ => N) with he
  set L := (Finset.univ : Finset (Fin c.n ⊕ Fin l)).toList.flatMap
    (fun a => List.replicate (e a) a) with hL
  have hBR : ∀ z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v, z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q := fun z hz => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.le_localizationAt _ Q hz
  have hfR : ∀ a, f a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q := by
    rintro (i | j)
    · exact hBR _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.toAdjoinVars c.A v (c.σ (c.C.coord i))).2
    · exact hBR _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩))
  have hmemL : ∀ a ∈ L, e a ≠ 0 := by
    intro a ha
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 ha
    obtain ⟨hne, rfl⟩ := List.mem_replicate.1 hb
    exact hne
  have hαL : ∀ i, Sum.inl i ∈ L → c.C.α i ≠ 0 := fun i hi h => hmemL _ hi (by simp [he, h])
  have huop : ∀ a ∈ L, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q) (f a) ∨ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.adjoinVars c.A v) Q) (f a) := by
    rintro (i | j) ha
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.coordinate_isUnitIn_or_isPrimeElementIn_localizationAt c v hv Q hQ i (hαL i ha)
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.var_isUnitIn_or_isPrimeElementIn_localizationAt c.A v hv Q hQ j
  have hprod : (L.map f).prod =
      (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) * ∏ j, v j) ^ N := by
    rw [hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.prod_map_flatMap_replicate, Finset.prod_map_toList, Fintype.prod_sum_type]
    simp only [hf, he, Sum.elim_inl, Sum.elim_inr, hx', mul_pow, ← Finset.prod_pow]
    congr 1
    simp only [map_prod, map_pow, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow,
      ← Finset.prod_pow, ← pow_mul]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [mul_comm]
  have hrm : ((algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K) * ∏ j, v j) ^ N / m) * m =
      (L.map f).prod := by
    rw [div_mul_cancel₀ _ hm0, hprod]
  obtain ⟨u, hu, L', hL'L, hmeq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.exists_eq_unit_mul_sublist_prod_of_dvd f hfR L huop m hmR hm0 _ hN hrm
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

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin.MonomialDivisors
