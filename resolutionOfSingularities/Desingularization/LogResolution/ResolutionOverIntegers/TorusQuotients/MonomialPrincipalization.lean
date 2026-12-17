import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.NormalizedBlowupRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isMonomialIdealAt_boundaryIdeal_of_isBlowupModel (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W S : PointSpace k K}
    (hW : F.IsBlowupModel W) (hSo : IsOpenSubspace S W) (hs : ∀ R ∈ S, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) :
    ∀ R ∈ S, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R := by
  obtain ⟨hWv, -, -, hπW, -, -⟩ := hM.var hW
  intro R hR
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (Domination.isOpenSubspace_self hVa hWv) hπW.1 (hSo.1 hR)
  obtain ⟨-, g, hg⟩ := hs R hR
  exact Domination.isMonomialIdealAt_self_of_eq_spanIn hsub ⟨f, by rw [hT]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal.subset_spanIn R T hfT, hf0⟩ hg

theorem isOpenSubspace_normalizedBlowup_of_isInvariantMonomialIdeal (hM : ModelProperties k) (hVa : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) {r : IdealSheaf k K} (hr : IsInvariantMonomialIdeal F V r) :
    (∃ I', F.IsAdmissibleIdeal F.X I' ∧ IsOpenSubspace (normalizedBlowup V r) (normalizedBlowup F.X I')) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup V r) ∧ IsNormalVariety (normalizedBlowup V r) := by
  have hVv := isNormalVariety_of_isRegularInvariantOpenOfModel hM hVa hl
  have hrq := isAdmissibleIdeal_of_isInvariantMonomialIdeal hVa hI hVv hr
  exact ⟨blowupOfInvariantOpenIsOpenInModel_of_modelProperties k hM hN K j F I V r hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hrq,
    isCoveredByHomogeneousCharts_normalizedBlowup k hN2.isVariety_normalizedBlowup hVa.openVar hl.1 hl.2.1 hl.2.2.2.1 hrq, (hN.var hVv hr.1).1⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MonomialPrincipalization
