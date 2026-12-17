import Mathlib
import Foliation.Compat.Blowups.BlowupProperties
import ResolutionCharZero.Blowup.BlowupPropertiesExtra
import Foliation.Compat.Blowups.StrictTransform
import ResolutionCharZero.Coordinates.SNC
import ResolutionCharZero.Principalization.AlgorithmSpec
import ResolutionCharZero.Principalization.DimRecursion
import ResolutionCharZero.Principalization.KollarAlgorithm
import ResolutionCharZero.Principalization.MarkedOrderReduction.MaxOrderRedCorrect
import ResolutionCharZero.Principalization.MarkedOrderReduction.ResidualGeomInputs
import ResolutionCharZero.Principalization.MarkedOrderReduction.ResidualOrderBound
import ResolutionCharZero.Principalization.Monomial.Monomial
import ResolutionCharZero.Principalization.Monomial.MonomialChartFacts
import ResolutionCharZero.Principalization.Monomial.MonomialCodim
import ResolutionCharZero.Principalization.Monomial.MonomialGeom
import ResolutionCharZero.Principalization.Monomial.MonomialOrderOffExceptional
import ResolutionCharZero.Principalization.OrderReduction.MaxContactBody
import ResolutionCharZero.Principalization.Seq.MarkedSeq
import ResolutionCharZero.Principalization.Seq.MarkedTriple
import Foliation.Compat.Blowups.BlowupUniversalProperty
import ResolutionCharZero.StatementExtra

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

namespace MonomialResidualCore

structure Inputs : Prop where
  center_smooth :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ components T.boundary J,
          ∀ (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            AlgebraicGeometry.Smooth
              ((componentsIdeal T.boundary J 𝒞 hop).subschemeι ≫ T.structMap)
  center_snc :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ 𝒞 ⊆ components T.boundary J,
          ∀ (hop : IsOpen (⇑(interIdeal T.boundary J).subschemeι ⁻¹' ⋃₀ 𝒞)),
            HasSNCWith T.structMap (componentsIdeal T.boundary J 𝒞 hop) T.boundary
  blowup_total_transform :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.structMap) →
          HasSNCWith T.structMap Z T.boundary →
            ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), Desingularization.Blowup.IsBlowupAlongIdealSheaf π Z →
              ∀ D ∈ T.boundary,
                ∀ x' : ↥X',
                  ∃ (U' : X'.Opens) (ε : ℕ),
                    x' ∈ U' ∧ (ε = 0 ∨ ε = 1) ∧
                      (ε = 1 ↔ ∃ V : T.scheme.Opens, π x' ∈ V ∧
                        (Z.support : Set ↥T.scheme) ∩ (V : Set ↥T.scheme)
                          ⊆ (D.support : Set ↥T.scheme)) ∧
                      (D.comap π).comap U'.ι =
                        (Desingularization.Blowup.strictTransform π Z D).comap U'.ι *
                          (Desingularization.Blowup.exceptionalIdeal π Z).comap U'.ι ^ ε
  components_subset_divisor_iff :
    ∀ (T : MarkedTriple.{u}), T.Valid →
      ∀ (J : Finset (Fin T.boundary.length)),
        ∀ C ∈ components T.boundary J,
          ∀ i : Fin T.boundary.length,
            C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J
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

theorem monomialResidualInputs (h : Inputs.{u}) : MonomialResidualInputs.{u} where
  card_lt_dim := MonomialCodim.card_lt_schemeDim_of_nonempty
  center_smooth := h.center_smooth
  center_snc := h.center_snc
  blowup_total_transform := h.blowup_total_transform
  components_subset_divisor_iff := h.components_subset_divisor_iff
  transformed_components := h.transformed_components
  stratum_smooth := MonomialChart.stratum_smooth
  orderAt_comap_off_exceptional := fun T hT X' π Z hπ x' hx' A =>
    monomial_orderAt_comap_of_notMem_exceptional T hT Z X' π hπ x' hx' A
  orderAt_boundary_eq_one := MonomialChart.orderAt_boundary_eq_one

end MonomialResidualCore

namespace StrictTransformResidualCore

structure Inputs : Prop extends MonomialResidualCore.Inputs.{u} where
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

theorem strictTransformResidualInputs (h : Inputs.{u}) : StrictTransformResidualInputs.{u} where
  strictTransform_components := h.strictTransform_components
  monomial := MonomialResidualCore.monomialResidualInputs h.toInputs

theorem isMaxOrderRedSpec_kollarRules (h : Inputs.{u})
    (hres : Desingularization.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u})
    (n : ℕ) (A B : Principalization.{u})
    (hspec : IsOrderRedSpec (fun d => d ≤ n) A B) :
    IsMaxOrderRedSpec (fun d => d ≤ n) ((kollarRules hres).maxOrderFamily A) A :=
  isMaxOrderRedSpec_kollarRules_of_strictTransform
    (strictTransformResidualInputs h) hres n A B hspec

end StrictTransformResidualCore

end Hironaka
