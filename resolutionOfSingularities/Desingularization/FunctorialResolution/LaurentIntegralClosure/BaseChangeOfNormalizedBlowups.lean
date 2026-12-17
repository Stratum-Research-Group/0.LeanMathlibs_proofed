import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FlatBaseChange.BaseChangeOfIntegralClosure
import Desingularization.FunctorialResolution.LaurentIntegralClosure.FlatBaseChangeOfCoefficients
namespace Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
universe u

section

open AlgebraicGeometry

section

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}
  (φ : K →+* K') (B : Set K')

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (Algebra.adjoin k T) =
      Algebra.adjoin k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' T ∪ (fun b => AddMonoidAlgebra.single 0 b) '' B) := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩)
    · change AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero x.coeff) ∈ _
      rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom]
      have hx' : x ∈ (Algebra.adjoin k T).toSubring := hx
      rw [Algebra.adjoin_eq_ring_closure] at hx'
      refine (Subring.closure_le (t := (Algebra.adjoin k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' T ∪
        (fun b => AddMonoidAlgebra.single 0 b) '' B)).toSubring.comap (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ))).mpr
        ?_ hx'
      rintro _ (⟨c, rfl⟩ | ht)
      · have hm : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (AddMonoidAlgebra.single 0 (algebraMap k K c)) ∈
            Algebra.adjoin k (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' T ∪
              (fun b => AddMonoidAlgebra.single 0 b) '' B) := by
          rw [AddMonoidAlgebra.mapRingHom_single]
          exact Algebra.subset_adjoin (Or.inr ⟨_, hkφ c, rfl⟩)
        exact hm
      · exact Algebra.subset_adjoin (Or.inl ⟨_, ht, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  · rintro _ (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨x, Algebra.subset_adjoin hx, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x⟩)
    · exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse (c : K) (n : Fin r → ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ c) n := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, AddMonoidAlgebra.mapRingHom_single, map_inv₀]

theorem _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_normalizedGradedBlowup (hkφ : ∀ c : k, φ (algebraMap k K c) ∈ B) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hIcl : ∀ R'' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), R ≤ R'' →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B ((integralClosure R'' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k) =
        (integralClosure (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R'') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)).restrictScalars k)
    (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' G) (φ c) n := by
  have hle : R ≤ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)) =
      Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪
        (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ c) n) '' (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ '' G)) := by
    rw [_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.baseChangeChart_adjoin φ B hkφ]
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro _ (⟨x, (hx | ⟨g, hg, rfl⟩), rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl ⟨x, hx, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x⟩)))
      · refine Algebra.subset_adjoin (Or.inr ⟨_, ⟨g, hg, rfl⟩, ?_⟩)
        rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse]
      · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)))
    · rintro _ (hx | ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
      · refine (Algebra.adjoin_mono ?_ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R ≤ _) hx
        rintro _ (⟨x, hx, rfl⟩ | ⟨b, hb, rfl⟩)
        · exact Or.inl ⟨x, Or.inl hx, (_root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.ofCoeff_mapRange_coeff_eq_mapRingHom φ x).symm⟩
        · exact Or.inr ⟨b, hb, rfl⟩
      · refine Algebra.subset_adjoin (Or.inl ⟨g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n, Or.inr ⟨g, hg, rfl⟩, ?_⟩)
        rw [map_mul, _root_.Desingularization.FunctorialResolution.LaurentIntegralClosure.mapRingHom_monomialInverse]
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B ((integralClosure (Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k) = _
  rw [hIcl _ hle, h]
  rfl

end

end

end Desingularization.FunctorialResolution.LaurentIntegralClosure.BaseChangeOfNormalizedBlowups
