import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem idealNorm_congr {W : PointSpace k K'} {J J' : IdealSheaf k K'} (h : ∀ R ∈ W, J R = J' R) (w : LocalSeminorm k K') :
    idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, by rw [h R hR]; exact hf, rfl⟩

theorem idealNorm_boundaryIdeal_eq_of_restrictsTo (hIP : IdealNormPullToExtension k) (hOL : FramePointsLieOverBase k) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K')
    {w' : LocalSeminorm k K'} (hw' : w' ∈ X'.F.tube X'.F.X) {w : LocalSeminorm k K} (hres : w'.RestrictsTo w) :
    idealNorm X'.F.X X'.F.π w' = idealNorm F₀.X F₀.π w := by
  rw [idealNorm_congr (J' := pullToExtension F₀.X F₀.π) X'.piEq w']
  exact hIP K K' F₀.X X'.F.X F₀.π w' w F₀.var F₀.idl (hOL K K' F₀ l X') ⟨_, hw'.2.2.choose_spec.1,
    hw'.2.2.choose_spec.2⟩ hres
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm
