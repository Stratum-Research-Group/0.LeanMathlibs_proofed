import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace DivisorFrame
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorFrame.divisorFrame {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (G : TorusGrading Λ P.K' (D.j + 1)) (hV : IsNormalVariety P.divisorSpace)
    (hI : G.IsCoveredByHomogeneousCharts P.divisorSpace ∧ G.IsHomogeneousIdeal P.divisorSpace P.boundaryIdeal ∧
      ∀ R ∈ P.divisorSpace, ∃ A : Subalgebra Λ P.K', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ P.divisorSpace ∧ ∃ S : Set P.K', S ⊆ A ∧ (∀ f ∈ S, f ∈ G.pc 0) ∧
          ∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, P.boundaryIdeal R' = spanIn R' S)
    (hId : IsCoherentIdeal P.divisorSpace P.boundaryIdeal ∧ ∀ R ∈ P.divisorSpace, ((D.Hp.F.p : ℕ) : P.K') ∈ P.boundaryIdeal R) : EquivariantBoundaryVariety Λ P.K' (D.j + 1) where
  X := P.divisorSpace
  G := G
  π := P.boundaryIdeal
  var := hV
  inv := hI.1
  idl := hId.1
  πinv := hI.2.1
  reg := fun R hR _ => by
    obtain ⟨_, _, _, _, ⟨C, _⟩, _⟩ := hR
    exact ⟨C⟩
  p := D.Hp.F.p
  p_prime := D.Hp.F.p_prime
  p_nonunit := D.Hp.F.p_nonunit
  pπ := hId.2
  πdeg0 := hI.2.2

end DivisorFrame

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.existsDivisorAtNextLevel_of_properties (hPt : ExistsDivisorPointData Λ p κ red s t φ) (hGr : ExistsDivisorGrading Λ p κ red s t φ) (hVar : DivisorIsNormalVariety Λ p κ red s t φ) (hInv : DivisorIsHomogeneous Λ p κ red s t φ)
    (hIdl : DivisorBoundaryIdealIsCoherent Λ p κ red s t φ) (hSnc : DivisorIsStrictNormalCrossings Λ p κ red s t φ) (hTr : DivisorTrdegEq Λ p κ red s t φ) (hQP : DivisorHasQuasiProjectiveSections Λ p κ red s t φ) (hYH : DivisorCoordinatesAreHomogeneous Λ p κ red s t φ)
    (hYG : DivisorIsBirationalOntoImage Λ p κ red s t φ) (hYD : DivisorMapToAmbientIsImmersionOffBoundary Λ p κ red s t φ) (hYπ : DivisorBoundaryIdealEqPullback Λ p κ red s t φ) (hVF : DivisorImageInZeroLocusOfForms Λ p κ red s t φ) (hTm : DivisorTorusCoordinatePowEqBoundary Λ p κ red s t φ)
    (hXM : FiberPointImageMemDivisorSpace Λ p κ red s t φ) (hXMod : DivisorTowerLevelIsOpenInModel Λ p κ red s t φ) (hLA : ExistsTorsorPointOverLift Λ p κ red s t φ) (hExistsDivisorPointOverLift : ExistsDivisorPointOverLift Λ p κ red s t φ) :
    ExistsDivisorAtNextLevel Λ p κ red s t φ := by
  intro hMB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hMB; haveI := hMB.isDomain; haveI := hMB.isNoetherianRing_of_frobeniusLiftBase; haveI := hMB.charZero
  intro S c fd XT j hj H ym xm C hst C' hC' hnb Hp _ _ Tp ht hth JJ hq hsn hord
  let D : DivisorConstructionData Λ p e t := @DivisorConstructionData.mk Λ _ p e m t S c fd XT j hj H ym xm C hst C' hC' hnb Hp _ _ Tp ht hth JJ hq hsn hord
  obtain ⟨P⟩ := hPt hMB D
  obtain ⟨G, hG⟩ := hGr hMB D P
  have hV := hVar hMB D P
  have hI := hInv hMB D P G hG
  have hId := hIdl hMB D P
  let F' := DivisorFrame.divisorFrame P G hV hI hId
  have hsc : BoundaryContainsParameters F' t := by
    rintro R' ⟨R, hR, hRη, rfl, -⟩ i
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := id hR
    refine Submodule.subset_span ⟨algebraMap Λ P.η (t i), R, hR, hRη,
      Submodule.subset_span ⟨R₀, hR₀, hdom, Hp.boundaryContainsParameters R₀ hR₀ i⟩, fun y hy => ⟨y, hy, rfl⟩, (P.ρ.commutes _).symm⟩
  let H' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BundledBoundaryVariety Λ p t (j + 1) := ⟨P.K', F', Hp.pe, hsc⟩
  have hYH' := hYH hMB D P
  have hYD' := hYD hMB D P
  let ym' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EquivariantMapToProductAffineSpace S H' :=
    { η := P.ηY, mem := P.ηYmem, ρ := P.ρY, ker := P.ρYker, T := P.torusCoordinate, Tne := hYH'.1
      Thom := fun i => by
        show P.torusCoordinate i ∈ G.pc _
        rw [hG]; exact hYH'.2.1 i
      deg0 := fun x => by
        show P.ρY x ∈ G.pc 0
        rw [hG]; exact hYH'.2.2 x
      gen := hYG hMB D P, dom := hYD'.1, imm := hYD'.2, πeq := hYπ hMB D P }
  have hXM' := hXM hMB D P
  let xm' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.TowerGenericPoint XT H' :=
    { η := P.fiberPointImage, mem := hXM'.1, off := hXM'.2, ρ := P.ρX, surj := P.ρXsurj, ker := P.ρXker
      model := hXMod hMB D P }
  refine ⟨H', ym', xm', hnb, hTr hMB D P, fun R hR => hSnc hMB D P hV R hR, hQP hMB D P F' rfl rfl hG, ?_,
    hVF hMB D P, hTm hMB D P, P.agreeX, P.agreeT, ?_⟩
  · exact ht.2.2.2.2.1.trans hst.2.2.2.2.1
  · intro w₀ hw₀ w' hw'
    obtain ⟨wHp, hR, hov, hcen, hT, w'', hw'', wH, hwH, hovH, hres⟩ := hLA hMB D P w₀ hw₀ w' hw'
    exact hExistsDivisorPointOverLift hMB D P w₀ hw₀ w' hw' wHp hR hov hcen (hord w₀ hw₀ w'' hw'' wH hwH hovH wHp hR hres hT)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
