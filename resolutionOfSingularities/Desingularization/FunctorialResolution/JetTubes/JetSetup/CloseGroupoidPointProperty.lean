import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def ExistsCloseGroupoidPoint : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ)
    (t₁ : Fin S.L → HahnRing κ) (tx : Fin S.jetData.rank → HahnRing κ),
    0 < hahnNorm (S.tValue ξ₁) → S.tValue ξ₂ = u * S.tValue ξ₁ →
    S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁ →
    S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx →
    ∀ (P : Q.FibrePoint (HahnRing κ)) (lam : HahnRing κ),
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      hahnNorm (S.tValue ξ₁) ^ S.M ≤ hahnNorm lam → S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P) (S.arcSectionValues ξ₁) (S.formalPointSectionValues P) ≤ hahnNorm lam →
      ∃ ε : FrameGroupoidRing k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank →+* HahnRing κ, IsPointOf (separablePart k (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal) ε ∧
        (∀ c : k, ε (algebraMap k _ c) = algebraMap k (HahnRing κ) c) ∧ pointSource ε = S.sectionAt P ∧ (∀ c, pointTarget ε c - S.baseMap ξ₂ c ∈ Ideal.span {lam}) ∧
        ∀ l, ((u⁻¹ : (HahnRing κ)ˣ) : HahnRing κ) ^ (S.jetData.degree l).2 * S.jetVectorAt P l - ∑ s, pointMatrix ε s l * S.uValues ξ₂ s ∈
          Ideal.span {lam}

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
