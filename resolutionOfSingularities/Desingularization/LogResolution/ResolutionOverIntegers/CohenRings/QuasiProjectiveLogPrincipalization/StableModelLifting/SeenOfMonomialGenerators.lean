import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.BoundaryMonoid
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.MonomialBoundedness
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.LocalMonomialGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness 
open Classical
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ)]
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.isSeen_of_monomial_generators {F : EquivariantBoundaryVariety Λ K 0} {t : StableModel F} {I : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) {w : NormSphere F}
    {R : Subalgebra Λ K} (hR : R ∈ normalizedBlowup F.X t.1) (hgood : IsLogRegular (pullback F.X F.π) R) (hc : w.1.IsCentredAt R)
    {T : Finset K} (hT : (↑T : Set K) ⊆ boundaryMonoid (pullback F.X F.π) R) (hIT : pullback F.X I R ⊆ spanIn R ↑T)
    (hTSubPullback : (↑T : Set K) ⊆ pullback F.X I R) : IsMonomiallyBoundedAt t I w := by
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t.1) := ⟨t.1, t.2, rfl⟩
  obtain ⟨hWV, -, hWM, -, -, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).var hWt
  have hIW : IsCoherentIdeal (normalizedBlowup F.X t.1) (pullback F.X I) :=
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).pullbackIdealQuasiCoherent K 0 F _ _ I hWt (isOpenSubspace_self hWV) hI).1
  refine ⟨R, ⟨hR, hgood⟩, hc, T, hT, hIT, fun m hm => ?_⟩
  obtain ⟨S, hSf, hSR, ⟨f0, hf0, _⟩, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hWV hIW hR
  have h1 := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ).norm (J := pullback F.X I) hWV hR hc hSf ⟨f0, hf0⟩ hSR hS).2 m
    (hTSubPullback (Finset.mem_coe.2 hm))
  rwa [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.valuativePointProperties Λ).norm_pull F.var hWV hWM.1 hI.1 ⟨R, hR, hc⟩] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization.isSeen_of_pullback_eq_idealMul_monomial {F : EquivariantBoundaryVariety Λ K 0} {t t' : StableModel F} {m₀ : IdealSheaf Λ K} {d : ℕ}
    (hm₀ : IsCoherentIdeal (normalizedBlowup F.X t.1) m₀)
    (hpull : ∀ R ∈ normalizedBlowup F.X t.1, pullback F.X t'.1 R = idealMul (idealPow (pullback F.X t.1) d) m₀ R)
    {w : NormSphere F} {R : Subalgebra Λ K} (hR : R ∈ normalizedBlowup F.X t.1) (hgood : IsLogRegular (pullback F.X F.π) R) (hc : w.1.IsCentredAt R)
    (hmono : IsMonomialIdealAt (pullback F.X F.π) m₀ R) : IsMonomiallyBoundedAt t t'.1 w := by
  have hWt : F.IsBlowupModel (normalizedBlowup F.X t.1) := ⟨t.1, t.2, rfl⟩
  obtain ⟨hWV, -, -, -, -, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).var hWt
  have hQt := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.modelProperties Λ).pullbackIdealQuasiCoherent K 0 F _ _ t.1 hWt (isOpenSubspace_self hWV) t.2
  obtain ⟨g, hg⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ToricExtension.normalizedBlowupProperties Λ).var F.var t.2.1).2.2.1 R hR
  have hgM : g ∈ boundaryMonoid (pullback F.X F.π) R := mem_boundaryMonoid_of_eq_spanIn_singleton hWV hQt.1 hQt.2.2 hR hg
  obtain ⟨S, hSf, -, -, hS⟩ := exists_finite_spanIn_eq_of_isCoherentIdeal hWV hm₀ hR
  obtain ⟨T, hT, hTe⟩ := exists_finset_boundaryMonoid_generators_of_isMonomialIdealAt hmono hSf hS
  obtain ⟨h1, h2⟩ := idealMul_idealPow_eq_spanIn_pow_mul hg hTe (fun x hx => (hT hx).1) d
  refine isSeen_of_monomial_generators t'.2 hR hgood hc (T := T.image (fun x => g ^ d * x)) ?_
    (by rw [hpull R hR]; exact h1) (by rw [hpull R hR]; exact h2)
  intro y hy
  rw [Finset.coe_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mul_mem_boundaryMonoid (pow_mem_boundaryMonoid hgM d) (hT hx).2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.LocalSncPrincipalization.LocalMonomialization
