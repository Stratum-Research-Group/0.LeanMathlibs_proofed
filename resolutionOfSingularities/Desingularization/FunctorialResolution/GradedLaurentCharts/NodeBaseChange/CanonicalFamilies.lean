import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalChildGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalGradedImages
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalFamilies
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.generator_families_eq {R X R' X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hRX' : R' ≤ X') (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X)
    (hX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X') (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hR' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R')
    {φ₁ φ₂ : K →+* K'} {B : Set K'} {D : Fin r} {U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {Q Q' : K'}
    (hS1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) U V Q) (hS2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') U V Q')
    (hXV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X ≤ V) (hX'V : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' ≤ V)
    (hOV : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') ≤ V)
    {a a' : K} {μ μ' : Fin r → ℤ} (hf : single μ a ∈ R) (hf' : single μ' a' ∈ R') (ha : a ≠ 0) (ha' : a' ≠ 0)
    (hff : single μ' (φ₂ a') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ ∈ V) (hff' : single μ (φ₁ a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ a') μ' ∈ V)
    (hsat1 : ∀ G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), G ⊆ X → ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X, ∀ M : ℕ, z * (single μ (φ₁ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ M ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' G) →
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G))
    (hsat2 : ∀ G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), G ⊆ X' → ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X', ∀ M : ℕ, z * (single μ' (φ₂ a') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ M ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G) →
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G))
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ R) (hG'R : G' ⊆ R') (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G))
    (hG' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R' G'))
    (heq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) '' G) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R'))
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) '' G')) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) =
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G')) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_comp_eq, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.ofCoeff_mapRange_comp_eq] at heq
  have h1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' G ⊆ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') := by
    rintro _ ⟨g, hg, rfl⟩
    exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (hGR hg)))
  have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ⊆ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B R') := by
    rintro _ ⟨g, hg, rfl⟩
    exact Algebra.subset_adjoin (Or.inr (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (hG'R hg)))
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_ideals_eq hRX hRX' hX hX' hR hR' hS1 hS2 hXV hX'V (hRX hf) (hRX' hf') ((map_ne_zero φ₁).2 ha)
    ((map_ne_zero φ₂).2 ha') hff hff' hGR hG'R hG hG' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_inter_of_idealOfSet_eq hOV h1 heq) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_inter_of_idealOfSet_eq hOV h2 heq.symm)
    (hsat1 G fun x hx => hRX (hGR hx)) (hsat2 G' fun x hx => hRX' (hG'R hx))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_coe {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (I : Ideal R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R ((fun y : R => (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (I : Set R)) = I := by
  have e : {x : R | (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (fun y : R => (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) '' (I : Set R)} = (I : Set R) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      rwa [Subtype.ext hxy] at hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet, e, Ideal.span_eq]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalFamilies
