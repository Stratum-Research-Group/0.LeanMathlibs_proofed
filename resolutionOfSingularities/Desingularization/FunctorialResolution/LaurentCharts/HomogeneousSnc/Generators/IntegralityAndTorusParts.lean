import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.RadicalsAndLocalizations
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.IntegralityAndTorusParts
universe u

section

open IsLocalRing

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.isIntegral_congr_of_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {S T : Subalgebra A K} (h : S = T)
    {y : K} : IsIntegral S y ↔ IsIntegral T y := by
  subst h
  rfl

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.weightTwoMonomial_mul_inverse_eq_one (τ : Fin r → FractionRing A) (hτ : ∀ D, τ D ≠ 0) (D : Fin r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹) = 1 := by
  rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ (hτ D),
    ← AddMonoidAlgebra.one_def, map_one]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.mem_chartPart_iff_mem_adjoin (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hic : ∀ y, IsIntegral X y → y ∈ X) (τ : Fin r → FractionRing A)
    (hτ : ∀ D, τ D ≠ 0) (ht : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹) ∈ X)
    (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X τ ↔ y ∈ Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪
      {Ring.inverse (∏ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹))}) := by
  classical
  set tv : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹) with htv
  set sv : Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r := fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D)) with hsv
  have hts : ∀ D, sv D * tv D = 1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.weightTwoMonomial_mul_inverse_eq_one τ hτ
  have hne : ∀ D, tv D ≠ 0 := fun D h0 => by
    have := hts D
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hu : IsUnit (∏ D, tv D) := isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun D _ => hne D)
  have hinv : Ring.inverse (∏ D, tv D) = ∏ D, sv D := by
    rw [Ring.inverse_eq_inv', ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun D _ => (eq_inv_of_mul_eq_one_left (hts D)).symm
  have hX : (∏ D, tv D) ∈ X := prod_mem fun D _ => ht D
  have hAd : Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
      Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹))) =
      Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse (∏ D, tv D)}) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro x ((hx | ⟨D, rfl⟩) | ⟨D, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · have e : sv D = (∏ D' ∈ Finset.univ.erase D, tv D') * Ring.inverse (∏ D, tv D) := by
          rw [hinv, ← Finset.mul_prod_erase Finset.univ sv (Finset.mem_univ D)]
          rw [show (∏ D' ∈ Finset.univ.erase D, tv D') * (sv D * ∏ D' ∈ Finset.univ.erase D, sv D') =
              sv D * ∏ D' ∈ Finset.univ.erase D, (sv D' * tv D') by rw [Finset.prod_mul_distrib]; ring]
          rw [Finset.prod_congr rfl (fun D' _ => hts D'), Finset.prod_const_one, mul_one]
        show sv D ∈ _
        rw [e]
        exact mul_mem (Algebra.subset_adjoin (Or.inl (prod_mem fun D' _ => ht D')))
          (Algebra.subset_adjoin (Or.inr rfl))
      · exact Algebra.subset_adjoin (Or.inl (ht D))
    · rw [Algebra.adjoin_le_iff]
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
      · rw [Set.mem_singleton_iff.1 hx, hinv]
        exact prod_mem fun D _ => Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩))
  have hicl : (integralClosure X (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).restrictScalars A = X :=
    le_antisymm (fun y hy => hic y hy) (fun y hy =>
      (isIntegral_algebraMap : IsIntegral X (algebraMap X (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ⟨y, hy⟩)))
  have hloc := _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_inverse_integralClosure X hX hu
  rw [hicl] at hloc
  show IsIntegral _ y ↔ _
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.isIntegral_congr_of_eq hAd]
  constructor
  · intro hy
    have hy' : y ∈ (integralClosure (Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse (∏ D, tv D)}))
        (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)).restrictScalars A := hy
    rw [← hloc] at hy'
    exact hy'
  · intro hy
    exact (isIntegral_algebraMap : IsIntegral (Algebra.adjoin A ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ {Ring.inverse (∏ D, tv D)}))
      (algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ⟨y, hy⟩))

end

end

end Desingularization.FunctorialResolution.LaurentCharts.HomogeneousSnc.Generators.IntegralityAndTorusParts
