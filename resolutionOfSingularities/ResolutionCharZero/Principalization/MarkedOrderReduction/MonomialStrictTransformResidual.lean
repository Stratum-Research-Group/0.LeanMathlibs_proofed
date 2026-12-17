import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Charts.BlowupTotalTransform
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.MarkedOrderReduction.MonomialResidualCore
import ResolutionCharZero.Principalization.MarkedOrderReduction.ResidualGeomInputs
import ResolutionCharZero.Principalization.Monomial.Monomial
import ResolutionCharZero.Principalization.Monomial.MonomialCenterGeom
import ResolutionCharZero.Principalization.Monomial.MonomialComponentIndexSet
import ResolutionCharZero.Principalization.Monomial.MonomialGeom
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace BlowupMonomialResidual

structure Inputs : Prop where
  transformed_components :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J₀ : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ components T.boundary J₀,
          ∀ (hop : IsOpen (⇑(interIdeal T.boundary J₀).subschemeι ⁻¹' ⋃₀ 𝒞))
            (X' : Scheme.{u}) (π : X' ⟶ T.scheme),
            Desingularization.Blowup.IsBlowupAlongIdealSheaf π (componentsIdeal T.boundary J₀ 𝒞 hop) →
              ∀ (J : Finset (Fin T.boundary.length)),
                ∀ C' ∈ components
                    (transformedBoundary π (componentsIdeal T.boundary J₀ 𝒞 hop) T.boundary)
                    (Finset.image
                      (oldIndex π (componentsIdeal T.boundary J₀ 𝒞 hop) T.boundary) J),
                  ∀ ξ' : ↥X', IsGenericPoint ξ' C' →
                    ξ' ∉ (Desingularization.Blowup.exceptionalIdeal π
                        (componentsIdeal T.boundary J₀ 𝒞 hop)).support ∧
                      ∃ C ∈ components T.boundary J,
                        C ∉ 𝒞 ∧
                          C' = closure (⇑π ⁻¹' C \
                              ((Desingularization.Blowup.exceptionalIdeal π
                                (componentsIdeal T.boundary J₀ 𝒞 hop)).support :
                                  Set ↥X')) ∧
                            ∀ ξ : ↥T.scheme, IsGenericPoint ξ C → π ξ' = ξ
  strictTransform_components :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
          HasSNCWith T.structMap Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z →
              ∀ D ∈ T.boundary,
                ∀ C' : Set ↥X',
                  IsComponentOf C' ((Desingularization.Blowup.strictTransform π Z D).support : Set ↥X') →
                    ∃ (ξ' : ↥X') (C : Set ↥T.scheme),
                      C' = closure ({ξ'} : Set ↥X') ∧
                        ξ' ∉ (Desingularization.Blowup.exceptionalIdeal π Z).support ∧
                          IsComponentOf C (D.support : Set ↥T.scheme) ∧
                            ¬ C ⊆ (Z.support : Set ↥T.scheme) ∧
                              C = closure ({π ξ'} : Set ↥T.scheme)

theorem strictTransformResidualCoreInputs (h : Inputs.{u}) :
    StrictTransformResidualCore.Inputs.{u} where
  center_smooth := MonomialCenterGeom.center_smooth
  center_snc := MonomialCenterGeom.center_snc
  blowup_total_transform := _root_.Hironaka.blowup_total_transform_of_valid
  components_subset_divisor_iff := _root_.Hironaka.components_subset_divisor_iff
  transformed_components := h.transformed_components
  strictTransform_components := h.strictTransform_components

theorem isMaxOrderRedSpec_kollarRules (h : Inputs.{u})
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  StrictTransformResidualCore.isMaxOrderRedSpec_kollarRules
    (strictTransformResidualCoreInputs h) hres n A B hspec

end BlowupMonomialResidual

end Hironaka

end
