import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
universe u

section

open AlgebraicGeometry

section

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
  (φ : K →+* K') (B : Set K')

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.single_zero_mem_of_mem_adjoin_image (T : Set K) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r))
    (hT : ∀ x ∈ T, AddMonoidAlgebra.single 0 (φ x) ∈ S) (hB : ∀ b ∈ B, AddMonoidAlgebra.single 0 b ∈ S)
    {y : K'} (hy : y ∈ Algebra.adjoin k ((φ '' T) ∪ B)) : AddMonoidAlgebra.single 0 y ∈ S := by
  have hy' : y ∈ (Algebra.adjoin k ((φ '' T) ∪ B)).toSubring := hy
  rw [Algebra.adjoin_eq_ring_closure] at hy'
  refine (Subring.closure_le (t := S.toSubring.comap AddMonoidAlgebra.singleZeroRingHom)).mpr ?_ hy'
  rintro _ (⟨c, rfl⟩ | (⟨x, hx, rfl⟩ | hb))
  · exact S.algebraMap_mem c
  · exact hT x hx
  · exact hB _ hb

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoinLaurentChart (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (O : Subalgebra k K) (l : Fin r → K) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) = _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart (Algebra.adjoin k ((φ '' (O : Set K)) ∪ B)) (fun D => φ (l D)) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin φ B hkφ]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ (⟨x, (((⟨y, hy, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩), rfl⟩ | ⟨b, hb, rfl⟩)
    · refine Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨φ y, Algebra.subset_adjoin (Or.inl ⟨y, hy, rfl⟩), ?_⟩)))
      rw [AddMonoidAlgebra.mapRingHom_single]
    · refine Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, ?_⟩)))
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, AddMonoidAlgebra.mapRingHom_single, map_one, map_inv₀]
    · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, ?_⟩))
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, AddMonoidAlgebra.mapRingHom_single, map_one, map_inv₀]
    · refine Algebra.subset_adjoin (Or.inr ⟨D, ?_⟩)
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, AddMonoidAlgebra.mapRingHom_single, map_one, map_inv₀]
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨b, Algebra.subset_adjoin (Or.inr hb), rfl⟩)))
  · rintro _ (((⟨y, hy, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩)
    · refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.single_zero_mem_of_mem_adjoin_image φ B (O : Set K) _ (fun x hx => ?_) (fun b hb => ?_) hy
      · refine Algebra.subset_adjoin (Or.inl ⟨AddMonoidAlgebra.single 0 x, Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)), ?_⟩)
        rw [AddMonoidAlgebra.mapRingHom_single]
      · exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    · refine Algebra.subset_adjoin (Or.inl ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, Or.inl (Or.inl (Or.inr ⟨D, rfl⟩)), ?_⟩)
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, AddMonoidAlgebra.mapRingHom_single, map_one, map_inv₀]
    · refine Algebra.subset_adjoin (Or.inl ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹, Or.inl (Or.inr ⟨D, rfl⟩), ?_⟩)
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, AddMonoidAlgebra.mapRingHom_single, map_one, map_inv₀]
    · refine Algebra.subset_adjoin (Or.inl ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D), Or.inr ⟨D, rfl⟩, ?_⟩)
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial, AddMonoidAlgebra.mapRingHom_single, map_one, map_inv₀]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedLaurentChart (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (O : Subalgebra k K) (l : Fin r → K)
    (hIcl : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B ((integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k) =
        (integralClosure (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)).restrictScalars k) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) = _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart (Algebra.adjoin k ((φ '' (O : Set K)) ∪ B)) (fun D => φ (l D)) := by
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B ((integralClosure (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k) = _
  rw [hIcl, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoinLaurentChart φ B hkφ]
  rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_iteratedNormalizedBlowupChart (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (O : Subalgebra k K) (l : Fin r → K)
    (hIcl : ∀ R'' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l ≤ R'' →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B ((integralClosure R'' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k) =
        (integralClosure (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R'') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)).restrictScalars k)
    (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart (Algebra.adjoin k ((φ '' (O : Set K)) ∪ B)) (fun D => φ (l D))
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' Gn) (φ cn) nn
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' GJ) (φ cJ) nJ := by
  have hY : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun x hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))
  have hN : ∀ (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ), R ≤ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n :=
    fun R G c n x hx => isIntegral_algebraMap (x := (⟨x, Algebra.subset_adjoin (Or.inl hx)⟩ :
      Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)))
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart
  rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedGradedBlowup φ B hkφ _ (fun R'' h => hIcl R'' (hY.trans ((hN _ _ _ _).trans h))),
    _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedGradedBlowup φ B hkφ _ (fun R'' h => hIcl R'' (hY.trans h)), _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedLaurentChart φ B hkφ O l (hIcl _ le_rfl)]

end

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeBlowup : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
    (∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) →
    ∀ (a : Γ(Y.variety.X, ⊤)), a ≠ 0 → ∀ (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)),
    (∀ x : Γ(W.variety.X, ⊤), AddMonoidAlgebra.single 0 (algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x) ∈ R) →
    ∀ (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) (c : FractionRing Γ(W.variety.X, ⊤)) (n : Fin r → ℤ),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) R)
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' G) (φ c) n

def _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeIteratedChart : Prop :=
  ∀ (k : Type u) [Field k] (s : ℕ) (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] [IsDomain Γ(W.variety.X, ⊤)]
    [IsAffine Y.variety.X] [IsDomain Γ(Y.variety.X, ⊤)] (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W)
    (φ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
    (∀ x, φ (algebraMap _ _ x) = algebraMap _ _ (b.morphism.appTop.hom x)) →
    ∀ (a : Γ(Y.variety.X, ⊤)), a ≠ 0 → ∀ (r : ℕ) (O : Subalgebra k (FractionRing Γ(W.variety.X, ⊤))),
    (∀ x : Γ(W.variety.X, ⊤), algebraMap _ (FractionRing Γ(W.variety.X, ⊤)) x ∈ O) →
    ∀ (l : Fin r → FractionRing Γ(W.variety.X, ⊤)) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
      (cn : FractionRing Γ(W.variety.X, ⊤)) (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
      (cJ : FractionRing Γ(W.variety.X, ⊤)) (nJ : Fin r → ℤ),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
        {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹}) (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart (Algebra.adjoin k ((φ '' (O : Set (FractionRing Γ(W.variety.X, ⊤)))) ∪
          (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
            {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹})))
        (fun D => φ (l D)) (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' Gn) (φ cn) nn
        (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' GJ) (φ cJ) nJ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_normalizedGradedBlowup : _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeBlowup.{u} := by
  intro k _ s W Y _ _ _ _ b φ hφ a ha r R hR G c n
  refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedGradedBlowup φ _ (fun c => Or.inl ⟨_, (hφ _).symm⟩) R (fun R'' h => ?_) G c n
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b φ hφ a ha r R'' (fun x => h (hR x))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_iteratedNormalizedBlowupChart : _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.LaurentChartBaseChangeIteratedChart.{u} := by
  intro k _ s W Y _ _ _ _ b φ hφ a ha r O hO l Gn cn nn GJ cJ nJ
  refine _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_iteratedNormalizedBlowupChart φ _ (fun c => Or.inl ⟨_, (hφ _).symm⟩) O l (fun R'' h => ?_) Gn cn nn GJ cJ nJ
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.baseChange_integralClosure_laurentChart k s W Y b φ hφ a ha r R'' (fun x => h (Algebra.subset_adjoin
    (Or.inl (Or.inl (Or.inl ⟨_, hO x, rfl⟩)))))

end

end Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfCharts
