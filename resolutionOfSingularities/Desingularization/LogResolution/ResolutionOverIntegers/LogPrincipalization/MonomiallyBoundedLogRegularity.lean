import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealNormPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace MonomialBoundedness
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem isLogRegular_pullback_of_isMonomiallyBoundedAt (hM : ModelProperties Λ) (hP : ValuativePointProperties Λ) [FaithfulSMul Λ K] {F : EquivariantBoundaryVariety Λ K 0} {s : StableModel F} {J : IdealSheaf Λ K}
    (hPS : ∀ w : NormSphere F, IsMonomiallyBoundedAt s J w) : ∀ R ∈ normalizedBlowup F.X s.1, IsLogRegular (pullback F.X F.π) R := by
  have hWs : F.IsBlowupModel (normalizedBlowup F.X s.1) := ⟨s.1, s.2, rfl⟩
  obtain ⟨hWsV, -, -, hWsπ, -, hWsU⟩ := hM.var hWs
  intro R hR
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R
  · obtain ⟨hRX, h1X⟩ := (hWsU R).1 ⟨hR, h1⟩
    have hg := F.reg R hRX h1X
    have e1 : F.π R = (R : Set K) := eq_of_one_mem_of_isCoherentIdeal F.var F.idl hRX h1X
    have e2 : pullback F.X F.π R = (R : Set K) := eq_of_one_mem_of_isCoherentIdeal hWsV hWsπ.1 hR h1
    unfold IsLogRegular at hg ⊢
    rw [e2]
    rw [e1] at hg
    exact hg
  · obtain ⟨w, hwL, -, hc⟩ := (hM.surj hWs hR).2 h1
    obtain ⟨R', ⟨hR', hgood⟩, hc', -⟩ := hPS ⟨w, hwL⟩
    have heq := hP.cen_uniq hWsV hR' hR hc' hc
    rw [← heq]
    exact hgood

end MonomialBoundedness

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
