import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceGeneralizationOfRegularLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueOnImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryMonoidUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward

open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.boundaryIdeal_image_eq_spanIn_residue (hM : ModelProperties Λ) {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {x : Subalgebra Λ D.Hp.K} (hx : x ∈ D.blowupSpace)
    (hxη : x ≤ P.η)
    (hSep : ∀ R ∈ D.blowupSpace, R ≤ P.η → (∀ y : P.η, (y : D.Hp.K) ∈ R → P.ρ y ∈ imageInResidueField P.η P.ρ x) → R ≤ x)
    {g : D.Hp.K} (hg : pullback D.Hp.F.X D.Hp.F.π x = spanIn x {g}) :
    ∃ hgη : g ∈ P.η, P.boundaryIdeal (imageInResidueField P.η P.ρ x) = spanIn (imageInResidueField P.η P.ρ x) {P.ρ ⟨g, hgη⟩} := by
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  obtain ⟨hV, -, -, hQ, -, -⟩ := hM.var hmod
  have hidl := hQ.1
  have hgp : g ∈ pullback D.Hp.F.X D.Hp.F.π x := by
    rw [hg]; exact Submodule.subset_span rfl
  have hgx : g ∈ x := pullback_subset (fun R0 hR0 => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing.subset_of_isCoherentIdeal D.Hp.F.var D.Hp.F.idl hR0) x hgp
  have hgη : g ∈ P.η := hxη hgx
  refine ⟨hgη, ?_⟩
  have hset : {w | ∃ a : P.η, (a : D.Hp.K) ∈ ({g} : Set D.Hp.K) ∧ w = P.ρ a} = {P.ρ ⟨g, hgη⟩} := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      have : a = ⟨g, hgη⟩ := Subtype.ext ha
      rw [this]; rfl
    · rintro rfl
      exact ⟨⟨g, hgη⟩, rfl, rfl⟩
  ext z
  constructor
  · intro hz
    unfold DivisorPointData.boundaryIdeal pullbackAlong at hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨a, RY, hRY, hRYη, ha, hRYρ, rfl⟩
    have hle := hSep RY hRY hRYη hRYρ
    have hsp : x ∈ spec RY := mem_spec_of_le hV hRY hx hle
    obtain ⟨A, hA, hRYA, hAV⟩ := exists_isNormalAffineChart_mem_spec hV hRY
    obtain ⟨S, -, -, -, hS⟩ := hidl A hA hAV
    have hax : (a : D.Hp.K) ∈ spanIn x {g} := by
      rw [← hg, hS _ (NormalAffineChart.mem_spec_trans hRYA hsp)]
      rw [hS _ hRYA] at ha
      exact mem_spanIn_of_le hle ha
    obtain ⟨h, hρ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice.residue_mem_spanIn_imageInResidueField P.η P.ρ hxη (S := {g})
      (by rintro _ rfl; exact hgx) hax
    have e : (⟨(a : D.Hp.K), h⟩ : P.η) = a := Subtype.ext rfl
    rw [e, hset] at hρ
    exact hρ
  · intro hz
    unfold DivisorPointData.boundaryIdeal pullbackAlong
    refine (Submodule.span_le.2 ?_) hz
    rintro _ rfl
    exact Submodule.subset_span ⟨⟨g, hgη⟩, x, hx, hxη, hgp,
      fun y hy => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.mem_imageInResidueField P.η P.ρ).2 ⟨y, hy, rfl⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorSlice
