import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapImageSpan
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ImageIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.AmbientQuasiProjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ImagePoints
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction (imageIdeal ImageIdealIsCoherent NormSphereTopologyInduced)
universe u
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {ne mt : ℕ} {s : Fin ne → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}

theorem imageIdealIsCoherent_of_finiteNormalization (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : ImageIdealIsCoherent.{u} Λ := by
  intro K KY _ _ _ _ _ _ F FY e J hJ hJc
  apply (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).loc
  intro R hR
  obtain ⟨RY0, hRY0, hle0, rfl⟩ := (e.pts R).1 hR
  obtain ⟨AY, hAYc, hA0, hAY⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).pt FY.var hRY0
  have hAη : AY ≤ e.η := (le_of_mem_spec hB hA0).trans hle0
  obtain ⟨SY, -, hSA, -, hSgen⟩ := hJ AY hAYc hAY
  have hV : IsOpenSubspace {R' ∈ F.X | imageSubalgebra e AY ≤ R'} F.X :=
    ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).above F.var (image_fg e hAYc.1 hAη)).1
  have hRV : imageSubalgebra e RY0 ∈ {R' ∈ F.X | imageSubalgebra e AY ≤ R'} := ⟨hR, fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (mem_imageSubalgebra e).1 hy
    exact residueMap_mem_imageSubalgebra e x (le_of_mem_spec hB hA0 hx)⟩
  obtain ⟨A, hAc, hRA, hAV⟩ := hV.2 _ hRV
  have hgen : ∀ R' ∈ spec A, imageIdeal e J R' = spanIn R' {g | ∃ x : e.η, (x : KY) ∈ SY ∧ e.ρ x = g} := by
    intro R' hR'
    obtain ⟨hR'X, hR'le⟩ := hAV hR'
    obtain ⟨RY, hRYA, hle, himg⟩ := exists_lift_mem_spec_of_image_le hB e hAY hAη hR'X hR'le
    have hRYX := hAY hRYA
    subst himg
    rw [← residueMap_image_spanIn e hle (fun y hy => le_of_mem_spec hB hRYA (hSA hy)), ← hSgen RY hRYA]
    ext g
    constructor
    · rintro ⟨RY2, hRY2X, hle2, himg2, x, hx, rfl⟩
      have h2 : RY2 = RY := image_injOn hB hFN e hRY2X hRYX hle2 hle himg2
      subst h2
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨RY, hRYX, hle, rfl, x, hx, rfl⟩
  refine ⟨A, {g | ∃ x : e.η, (x : KY) ∈ SY ∧ e.ρ x = g}, hAc, hRA, ⟨?_, hgen⟩, ?_⟩
  · rintro g ⟨x, hx, rfl⟩
    have h1 : e.ρ x ∈ imageSubalgebra e AY := residueMap_mem_imageSubalgebra e x (hSA hx)
    exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB).mem_local.2 (fun R' hR' => (hAV hR').2 h1)
  · by_contra hne
    push Not at hne
    have hbot : Submodule.span (imageSubalgebra e RY0) {g | ∃ x : e.η, (x : KY) ∈ SY ∧ e.ρ x = g} = ⊥ :=
      Submodule.span_eq_bot.2 hne
    have h0 : ∀ f ∈ imageIdeal e J (imageSubalgebra e RY0), f = 0 := by
      intro f hf
      rw [hgen _ hRA] at hf
      have hf' : f ∈ Submodule.span (imageSubalgebra e RY0) {g | ∃ x : e.η, (x : KY) ∈ SY ∧ e.ρ x = g} := hf
      rw [hbot] at hf'
      exact (Submodule.mem_bot _).1 hf'
    obtain ⟨-, n, hn⟩ := cosupportedIn_imageIdeal hB e hJ hJc (imageSubalgebra e RY0) hR (F.pπ _ hR)
    have hbot2 : Submodule.span (imageSubalgebra e RY0) (imageIdeal e J (imageSubalgebra e RY0)) = ⊥ := Submodule.span_eq_bot.2 h0
    have hn' : (F.p : K) ^ n ∈ Submodule.span (imageSubalgebra e RY0) (imageIdeal e J (imageSubalgebra e RY0)) := hn
    rw [hbot2] at hn'
    have hp : (F.p : K) ≠ 0 := by
      haveI : CharZero Λ := hB.charZero
      rw [← map_natCast (algebraMap Λ K)]
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective Λ K)).2 (Nat.cast_ne_zero.2 F.p_prime.ne_zero)
    exact hp (pow_eq_zero_iff'.1 ((Submodule.mem_bot _).1 hn')).1

theorem normSphereTopologyInduced_of_finiteNormalization (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : NormSphereTopologyInduced.{u} Λ :=
  liftTopologyInduced_of_imageIdeal hB hFN (imageIdealIsCoherent_of_finiteNormalization hB hFN)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
