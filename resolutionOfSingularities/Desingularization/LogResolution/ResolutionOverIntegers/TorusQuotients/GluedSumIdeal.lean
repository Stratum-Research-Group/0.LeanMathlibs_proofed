import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] {F : EquivariantBoundaryVariety Λ K 0}

def IsMutuallyBoundedAt (r s : StableModel F) (w : NormSphere F) : Prop := IsMonomiallyBoundedAt r s.1 w ∧ IsMonomiallyBoundedAt s r.1 w

def HasLogRegularPrincipalCenter (B : StableModel F) (J : IdealSheaf Λ K) (w : NormSphere F) : Prop :=
  ∃ R ∈ logRegularLocus F B.1, w.1.IsCentredAt R ∧ IsPrincipalAt (pullback F.X J) R

variable (F)

def gluingIdeal (α β : IdealSheaf Λ K) : IdealSheaf Λ K :=
  idealMul (idealMul α β) (idealMul (idealAdd α (idealMul β F.π)) (idealAdd (idealMul α F.π) β))

def gluedSumIdeal (B₁ B₂ α β : IdealSheaf Λ K) (M : ℕ) : IdealSheaf Λ K := idealAdd (idealMul B₁ (idealPow β M)) (idealMul B₂ (idealPow α M))

def ExistsModelsWithCommonPrincipalCenter : Prop := ∀ (s t : StableModel F) (J : IdealSheaf Λ K), F.IsAdmissibleIdeal F.X J → ∃ B₁ B₂ : StableModel F,
  (∀ w, IsMonomiallyBoundedAt s J w → IsMutuallyBoundedAt B₁ s w ∧ HasLogRegularPrincipalCenter B₁ J w) ∧
  (∀ w, IsMonomiallyBoundedAt t J w → IsMutuallyBoundedAt B₂ t w ∧ HasLogRegularPrincipalCenter B₂ J w) ∧
  (∀ w, IsMonomiallyBoundedAt s J w → IsMonomiallyBoundedAt t J w → IsMutuallyBoundedAt s t w →
    ∃ R ∈ logRegularLocus F B₁.1, R ∈ logRegularLocus F B₂.1 ∧ w.1.IsCentredAt R ∧ IsPrincipalAt (pullback F.X J) R)

def GluedSumIdealAgreesWithModels : Prop := ∀ (B₁ B₂ : StableModel F) (α β : IdealSheaf Λ K), F.IsAdmissibleIdeal F.X α → F.IsAdmissibleIdeal F.X β →
  ∃ (M : ℕ) (hr : F.IsAdmissibleIdeal F.X (gluedSumIdeal B₁.1 B₂.1 α β M)),
    (∀ w R, R ∈ logRegularLocus F B₁.1 → w.1.IsCentredAt R → IsPrincipalAt (pullback F.X (gluingIdeal F α β)) R →
      idealNorm F.X α w.1 < idealNorm F.X (idealMul β F.π) w.1 → IsMutuallyBoundedAt ⟨_, hr⟩ B₁ w) ∧
    (∀ w R, R ∈ logRegularLocus F B₂.1 → w.1.IsCentredAt R → IsPrincipalAt (pullback F.X (gluingIdeal F α β)) R →
      idealNorm F.X β w.1 < idealNorm F.X (idealMul α F.π) w.1 → IsMutuallyBoundedAt ⟨_, hr⟩ B₂ w) ∧
    (∀ w R, R ∈ logRegularLocus F B₁.1 → R ∈ logRegularLocus F B₂.1 → w.1.IsCentredAt R → IsPrincipalAt (pullback F.X (gluingIdeal F α β)) R →
      IsMutuallyBoundedAt ⟨_, hr⟩ B₁ w ∧ IsMutuallyBoundedAt ⟨_, hr⟩ B₂ w)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealGluing
