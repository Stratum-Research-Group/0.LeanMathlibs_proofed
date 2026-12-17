import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreNormality
universe u

section

section

private theorem mem_of_isIntegral_of_image_eq {k L K' A : Type u} [CommRing k] [CommRing L] [Algebra k L] [CommRing K'] [CommRing A] [Algebra A K']
    (ι : L →+* K') (hι : Function.Injective ι) (R : Subalgebra k L) (S₀ : Subalgebra A K')
    (hR : ι '' (R : Set L) = {y | IsIntegral S₀ y}) (x : L) (hx : IsIntegral R x) : x ∈ R := by
  let T : Subalgebra S₀ K' := integralClosure S₀ K'
  have hB : ∀ z : R, ι z ∈ T := fun z => by
    have h : ι z ∈ ι '' (R : Set L) := ⟨z, z.2, rfl⟩
    rw [hR] at h
    exact h
  let φ : R →+* T := (ι.comp (algebraMap R L)).codRestrict T hB
  have hT : IsIntegral T (ι x) := IsIntegral.map_of_comp_eq φ ι (RingHom.ext fun _ => rfl) hx
  have hS : ι x ∈ ι '' (R : Set L) := by
    rw [hR]
    letI aRT : Algebra S₀ T := T.algebra
    letI aTL : Algebra T (K') := T.toAlgebra
    let aRL : Algebra S₀ (K') := inferInstance
    letI : @IsScalarTower S₀ T (K') aRT.toSMul aTL.toSMul aRL.toSMul :=
      @IsScalarTower.of_algebraMap_eq S₀ T (K') inferInstance T.toCommSemiring inferInstance
        aRT aTL aRL (fun _ => rfl)
    letI : Algebra.IsIntegral S₀ T := integralClosure.algebraIsIntegral
    exact isIntegral_trans (R := S₀) (A := T) (ι x) hT
  obtain ⟨y, hy1, hy2⟩ := hS
  exact hι hy2 ▸ hy1

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.integrallyClosed_of_linked : _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainChartsIntegrallyClosed.{u} := by
  intro A _ _ r C k _ _ Rg τ h x hx
  have hinj : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul
  refine h.elim fun i h => h.elim fun l h => h.elim fun l' h => h.elim fun g h => ?_
  exact mem_of_isIntegral_of_image_eq (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) hinj Rg _ h.2.2.1 x hx

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreNormality
