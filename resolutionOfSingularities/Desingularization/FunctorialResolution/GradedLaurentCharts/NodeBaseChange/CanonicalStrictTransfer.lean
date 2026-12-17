import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransforms
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildSaturation
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion.OverlapSetting
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransfer
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_descent {R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRX : R ≤ X) (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hGR : G ⊆ R) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)) {φ : K →+* K'} {B : Set K'}
    {D : Fin r} {a : K} {μ : Fin r → ℤ} (hf : single μ a ∈ X)
    (hsat : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X, ∀ N : ℕ, z * (single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G) → z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G))
    {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (φ a) μ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G))) :
    z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) := by
  obtain ⟨hz0, hzX, hzI⟩ := hz
  have hf' : (single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.exists_pow_mul_mem_span_of_strictTransformSet hf' _ _ hzI
  have h1 : z * (single μ (φ a)) ^ N ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' G) :=
    Submodule.span_mono (by intro w hw; exact hw.1) hN
  have h2 := hsat z hzX N h1
  have h3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_zeroPart_of_mem_span D (fun x hx s hs => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mul_mem_strictTransformSet hx hs) (fun s hs => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_mem_strictTransformSet hRX hX hR hGR hG D hs) h2
    ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).1 hz0).2
  exact Submodule.span_mono (Set.image_mono (by intro s hs; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_strictTransform hs.1 hs.2)) h3

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.boundary_descent {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X) {φ : K →+* K'} {B : Set K'} {D : Fin r} {a : K}
    {μ : Fin r → ℤ} (hf : single μ a ∈ X) {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) {single μ (φ a)}) :
    z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {single μ a}) := by
  have hz0 := ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).1 hz.1).2
  obtain ⟨β, hβ, rfl⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_multiples_of_mem_contraction hz
  have h2 : β * single μ (φ a) ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X (single μ a)) := by
    have hm : (single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.multiples X (single μ a) :=
      ⟨single μ a, ⟨1, X.one_mem, by rw [one_mul]⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single φ μ a⟩
    have := Submodule.smul_mem _ (⟨β, hβ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (Submodule.subset_span hm)
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have h3 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_span_zeroPart_of_mem_span D (fun x hx s hs => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mul_mem_multiples hx hs) (fun s hs => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.directionProjection_mem_multiples hX D hs) h2 hz0
  exact Submodule.span_mono (Set.image_mono (by intro s hs; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.mem_contraction_of_mem_multiples hf hs.1 hs.2)) h3

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.image_coefficientMap_subset {X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {φ : K →+* K'} {B : Set K'} {D : Fin r} {U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)}
    {Q : K'} (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X') U V Q) (T : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (hT : ∀ s ∈ T, s ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ '' T ⊆ U := by
  rintro _ ⟨s, hs, rfl⟩
  have h := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).1 (hT s hs)
  exact hS.zeroPart_le ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange h.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_weightZeroSubalgebra φ D h.2⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_transfer {X R' X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hR'X' : R' ≤ X') (hX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X')
    (hR' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R') {φ₁ φ₂ : K →+* K'} {B : Set K'} {D : Fin r} {U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {Q : K'}
    (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') U V Q) (hXV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X ≤ V)
    {a a' : K} {μ μ' : Fin r → ℤ} (hf : single μ a ∈ X) (hf' : single μ' a' ∈ X') (ha : φ₁ a ≠ 0)
    (hff : single μ' (φ₂ a') * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ a) μ ∈ V)
    {G G' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hG'R : G' ⊆ R') (hG' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R' G'))
    (hGG : ∀ w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ '' G, w ∈ V → w ∈ Submodule.span V {w | w ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ∧ w ∈ V})
    (hsat : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X', ∀ N : ℕ, z * (single μ' (φ₂ a') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈
      Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G') →
        z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G'))
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)) (hyU : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y ∈ U) :
    (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y, hyU⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X' a' μ' G')) := by
  have hf₁ : (single μ (φ₁ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf
  have hf₂ : (single μ' (φ₂ a') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf'
  have hG2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' G' ⊆ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' := by
    rintro _ ⟨g, hg, rfl⟩
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange (hR'X' (hG'R hg))
  have h1 := hS.mem_idealOfSet_contraction_strictTransformSet hXV hf₁ hf₂ ha hff hGG hG2 hyU (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_contraction_strictTransform hf hy)
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem (fun z hzU hz => ?_) h1
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.strictTransform_descent hR'X' hX' hR' hG'R hG' hf' hsat hz
  obtain ⟨_, h4⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_mem_idealOfSet_of_mem_span hS.zeroPart_le (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.image_coefficientMap_subset hS _ (by intro s hs; exact hs.1)) h2
  exact h4

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.boundary_transfer {X X' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X') {φ₁ φ₂ : K →+* K'} {B : Set K'}
    {D : Fin r} {U V : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)} {Q : K'}
    (hS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeOverlaps.TraceTransport.IsZeroPartInversion D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X') U V Q) (hXV : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B X ≤ V)
    {a a' : K} {μ μ' : Fin r → ℤ} (hf : single μ a ∈ X) (hf' : single μ' a' ∈ X') (ha' : φ₂ a' ≠ 0)
    (hff : single μ (φ₁ a) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ a') μ' ∈ V)
    {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X {single μ a}) (hyU : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y ∈ U) :
    (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ y, hyU⟩ : U) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet U (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D X' {single μ' a'}) := by
  have hf₂ : (single μ' (φ₂ a') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B X' := by
    rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_single]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hf'
  have h1 := hS.mem_idealOfSet_contraction_singleton hXV hf₂ ha' hff hyU (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_contraction_single (B := B) hf hy)
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.idealOfSet_le_of_mem (fun z hzU hz => ?_) h1
  have h2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.boundary_descent hX' hf' hz
  obtain ⟨_, h4⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.exists_mem_idealOfSet_of_mem_span hS.zeroPart_le (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.image_coefficientMap_subset hS _ (by intro s hs; exact hs.1)) h2
  exact h4

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalStrictTransfer
