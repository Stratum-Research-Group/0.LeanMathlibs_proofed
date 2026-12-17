import Desingularization.FunctorialResolution.ValuativeIdealBounds.EmbeddingRelation
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

def PsiNormTorusInvariant : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover) (hρ : IsRepresentation S.ρ)
    (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι Λ : Type) [Fintype ι] [Fintype Λ] (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ d : ℕ),
    JetCoverConditions S T6 hρ F Ach ci cj hh J k₀ d →
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ (P P' : Q.FibrePoint (HahnRing κ)) (t : HahnRing κ) (a b : (HahnRing κ)ˣ), S.IsGoodPoint P t →
      (∀ x : A, P'.eval (algebraMap A Q.bigradedAlgebra x) = P.eval (algebraMap A Q.bigradedAlgebra x)) →
      (∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν), P'.eval (Q.generator hx) = (a : HahnRing κ) ^ ν.1 * (b : HahnRing κ) ^ ν.2 * P.eval (Q.generator hx)) →
      S.IsGoodPoint P' ((a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t) →
      ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
        ∃ (i₁ : ι) (y' : Ach i₁ →ₐ[k] HahnRing κ),
          (∀ v (hv : S.ambientCoordinate v ∈ Ach i₁), y' ⟨_, hv⟩ = S.basePointCoordinates P' ((a : HahnRing κ) * ((b⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) * t) v) ∧
          setNorm y' {z : Ach i₁ | (z : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₁)} =
            setNorm y {z : Ach i₀ | (z : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)}

end

end Desingularization.FunctorialResolution.TorusInvariantDescent
