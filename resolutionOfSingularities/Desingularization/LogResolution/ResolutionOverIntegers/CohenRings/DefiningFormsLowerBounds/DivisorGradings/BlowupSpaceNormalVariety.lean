import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ImageInResidueFieldDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.BlowupSpaceNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {s : Fin e → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNormalVariety_blowupSpace (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (D : DivisorConstructionData.{u} Λ p e t) : IsNormalVariety D.blowupSpace :=
  ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hFrobeniusLiftBase hFN) D.Hp.K (D.j + 1) D.Hp.F D.Hp.F.X D.JJ D.Hp.F.var D.Hp.F.inv D.q.1 D.q.2.1).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.top_mem_divisorSpace {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) : (⊤ : Subalgebra Λ P.K') ∈ P.divisorSpace := by
  refine ⟨P.η, P.ηmem, le_rfl, ?_, ?_⟩
  · ext z
    simp only [Algebra.mem_top, true_iff]
    obtain ⟨x, rfl⟩ := P.surj z
    exact residue_mem_imageInResidueField P.η P.ρ x.2
  · obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := P.ηmem
    let x : P.η := ⟨((D.Hp.F.p : ℕ) : D.Hp.K), natCast_mem _ _⟩
    have hx : (x : D.Hp.K) ∈ pullback D.Hp.F.X D.Hp.F.π P.η :=
      Submodule.subset_span ⟨R, hRX, hdom, D.Hp.F.pπ R hRX⟩
    have hρx : P.ρ x = ((D.Hp.F.p : ℕ) : P.K') := by
      have : x = ((D.Hp.F.p : ℕ) : P.η) := Subtype.ext (by simp [x])
      rw [this, map_natCast]
    have h0 : ((D.Hp.F.p : ℕ) : P.K') ≠ 0 := by
      have hp0 : ((D.Hp.F.p : ℕ) : Λ) ≠ 0 := Nat.cast_ne_zero.2 D.Hp.F.p_prime.ne_zero
      rw [← map_natCast (algebraMap Λ P.K')]
      exact fun h => hp0 ((FaithfulSMul.algebraMap_injective Λ P.K') (by rw [h, map_zero]))
    refine isStrictNormalCrossingsPrincipal_top (z := ((D.Hp.F.p : ℕ) : P.K')) ?_ h0 ?_
    · exact Submodule.subset_span ⟨x, P.η, P.ηmem, le_rfl, hx, fun y _ => trivial, hρx.symm⟩
    · show spanIn _ _ = spanIn _ (spanIn _ _)
      unfold spanIn
      rw [Submodule.span_span]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.imageInResidueField_fg {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') {A : Subalgebra Λ L} (hA : A.FG) (hAη : A ≤ η) : (imageInResidueField η ρ A).FG := by
  let ψ : A →ₐ[Λ] L' := ρ.comp (Subalgebra.inclusion hAη)
  have e : imageInResidueField η ρ A = (⊤ : Subalgebra Λ A).map ψ := by
    ext z
    rw [mem_imageInResidueField_iff, Subalgebra.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
    · rintro ⟨a, -, rfl⟩
      exact ⟨Subalgebra.inclusion hAη a, a.2, rfl⟩
  have : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType A).1 hA
  rw [e]
  exact Algebra.FiniteType.out.map ψ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety.isNoetherianRing_imageInResidueField {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') {A : Subalgebra Λ L} (hA : A.FG) (hAη : A ≤ η) : IsNoetherianRing (imageInResidueField η ρ A) :=
  have : Algebra.FiniteType Λ (imageInResidueField η ρ A) := (Subalgebra.fg_iff_finiteType _).1 (imageInResidueField_fg η ρ hA hAη)
  Algebra.FiniteType.isNoetherianRing Λ _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorVariety
