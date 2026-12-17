import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace WeightIdealValueSet
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hu : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isCenter_of_dominates {P : UntiltPoint V k K tΛ} {R R' : Subalgebra k K} (hP : IsCenter P R') (hd : Dominates R' R) :
    IsCenter P R := by
  refine ⟨le_trans hd.1 hP.1, fun f hf => ⟨(hP.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hP.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h (isUnitIn_mono hd.1 hu)
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.untiltTube_normalizedBlowup_subset {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) (J : IdealSheaf k K) :
    untiltTube (V := V) (t := tΛ) F (normalizedBlowup W J) ⊆ untiltTube (V := V) (t := tΛ) F W := by
  rintro P ⟨h1, h2, ⟨R', hR', hc⟩, h4⟩
  obtain ⟨R, hR, _, _, _, _, _, _, hd⟩ := hR'
  exact ⟨h1, h2, ⟨R, hR, isCenter_of_dominates hc hd⟩, h4⟩
end
end WeightIdealValueSet

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.blowupOfWeightIdealProductIsCovered_of_varietyProperties (hV : VarietyProperties k) (hN : NormalizedBlowupIsVariety k) (hO : OpenSubsetIsVariety k) (hIdl : WeightIdealProductIsCoherent k) (hInv : WeightIdealProductIsHomogeneous k) :
    BlowupOfWeightIdealProductIsCovered k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hI := hIdl K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  have hG := hInv K K' K'' p O V κ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hWp, hVp, hne, hinv, -, -, -⟩ := H
  obtain ⟨J, ⟨hJ, hJi, -⟩, rfl⟩ := hWp
  have hW := (hN K'' (l + 1) X''.F X''.F.X J X''.F.var X''.F.inv hJ hJi).1
  have hVv := hO K'' Vp _ hW hVp hne
  obtain ⟨hv, hi, -⟩ := hN K'' (l + 1) X''.F Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct X''.F.G r) hVv hinv hI hG
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm.isOpenSubspace_self hV hv, ⟨⊤, hV.top hv⟩, hi⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
