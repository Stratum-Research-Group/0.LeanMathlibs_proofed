import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointPushforward
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SliceSncGeneralization
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward
universe u

namespace SeminormPushforward
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.PointPushforward
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.fiberResidueMap_apply {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (a : P.ξ) :
    P.fiberResidueMap a = P.ρX ⟨P.ρ ⟨(a : D.Hp.K), P.ξη a.2⟩, (mem_imageInResidueField P.η P.ρ).mpr ⟨_, a.2, rfl⟩⟩ := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pointOverResidue_pushforward {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) (wHp : LocalSeminorm Λ D.Hp.K) (w' : LocalSeminorm Λ (D.XT.KT (D.j + 1)))
    (hover : PointOverResidue P.ξ P.fiberResidueMap wHp w') (hRη : wHp.R ≤ P.η) :
    PointOverResidue P.fiberPointImage P.ρX (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward P.ker wHp hRη) w' := by
  obtain ⟨hRξ, hw'R, hvv⟩ := hover
  refine ⟨imageInResidueField_mono P.η P.ρ hRξ, ?_, ?_⟩
  · rw [hw'R]
    ext y
    simp only [Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨P.ρ ⟨(a : D.Hp.K), P.ξη a.2⟩, (mem_imageInResidueField P.η P.ρ).mpr ⟨_, a.2, rfl⟩⟩, ?_, ?_⟩
      · exact (mem_imageInResidueField P.η P.ρ).mpr ⟨_, ha, rfl⟩
      · rw [fiberResidueMap_apply]; rfl
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨c, hc, hcb⟩ := (mem_imageInResidueField P.η P.ρ).mp hb
      refine ⟨⟨(c : D.Hp.K), hRξ hc⟩, hc, ?_⟩
      rw [fiberResidueMap_apply]
      exact congrArg P.ρX (Subtype.ext hcb)
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := (mem_imageInResidueField P.η P.ρ).mp hb
    have h1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward P.ker wHp hRη).v (b : P.K') = wHp.v c := by
      rw [← hcb]; exact pushforward_toFun P.ker wHp hRη c hc
    rw [h1, hvv ⟨(c : D.Hp.K), hRξ hc⟩ hc, fiberResidueMap_apply]
    exact congrArg (fun z => w'.v (P.ρX z)) (Subtype.ext hcb)

end SeminormPushforward

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.existsDivisorPointOverLift_of_modelProperties (hM : ModelProperties Λ) (hOff : LiftOffBoundary Λ p κ red s t φ) (hS : SliceIsStrictNormalCrossings Λ p κ red s t φ) (hG : SliceSncGeneralization Λ p κ red s t φ) :
    ExistsDivisorPointOverLift Λ p κ red s t φ := by
  intro hb
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hb; haveI := hb.isDomain; haveI := hb.isNoetherianRing_of_frobeniusLiftBase; haveI := hb.charZero
  intro D P w₀ hw₀ w' hw' wHp hR hover hcen hord
  have hoff := hOff hb D P w₀ hw₀ w' hw' wHp hR hover
  have hmod : D.Hp.F.IsBlowupModel D.blowupSpace := hM.isModel_blowup (hM.self D.Hp.F).1 D.q
  have htube : wHp ∈ D.Hp.F.tube D.Hp.F.X := ⟨hR, hoff, hcen⟩
  obtain ⟨x, ⟨hxV, hxc⟩, -⟩ := hM.centre hmod htube
  obtain ⟨hRV, hRoff⟩ := ((hM.var hmod).2.2.2.2.2 wHp.R).mpr ⟨hR, hoff⟩
  have hRη : wHp.R ≤ P.η := hover.1.trans P.ξη
  have hxη : x ≤ P.η := hxc.1.trans hRη
  obtain ⟨m, f', hm, hf', hfI, hL, -⟩ := hord x hxV hxc
  have hsx := hS hb D P x hxV hxη m f' hm hf' hfI hL
  have hsR := hG hb D P x hxV wHp.R hRV hxc.1 hRη hRoff hsx
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward P.ker wHp hRη, ⟨wHp.R, hRV, hRη, rfl, hsR⟩, SeminormPushforward.pointOverResidue_pushforward P wHp w' hover hRη,
    imageInResidueField P.η P.ρ x, ⟨x, hxV, hxη, rfl, hsx⟩, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.SeminormPushforward.pushforward_isCentredAt P.ker wHp hRη hxc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
