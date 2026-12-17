import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenMonomiallyUnitIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace TubeLevelPoints

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isCentredAt_of_dominates {w : LocalSeminorm k K} {R R₀ : Subalgebra k K} (hd : Dominates R R₀) (hc : w.IsCentredAt R) :
    w.IsCentredAt R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ?_⟩
  have hfR : f ∈ R := hd.1 hf
  refine ⟨(hc.2 f hfR).1, ?_⟩
  constructor
  · intro hlt hU
    exact ((hc.2 f hfR).2.mp hlt) ⟨hfR, hU.2.1, hd.1 hU.2.2⟩
  · intro hnU
    exact (hc.2 f hfR).2.mpr (hd.2 ⟨hf, hnU⟩).2

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R₀, h0, hd⟩

theorem mem_tube_of_dominates {j : ℕ} (F : EquivariantBoundaryVariety k K j) {A A' : PointSpace k K} (hA : ∀ R ∈ A, ∃ R₀ ∈ A', Dominates R R₀)
    {w : LocalSeminorm k K} (hw : w ∈ F.tube A) : w ∈ F.tube A' := by
  obtain ⟨h1, h2, R, hR, hc⟩ := hw
  obtain ⟨R₀, h0, hd⟩ := hA R hR
  exact ⟨h1, h2, R₀, h0, isCentredAt_of_dominates hd hc⟩

end

section
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isDominatedByMonomials_of_isPrincipalAt (hM : ModelProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (s J : IdealSheaf k K) (w : LocalSeminorm k K)
    (R : Subalgebra k K) (hR : R ∈ normalizedBlowup F.X s) (hsnc : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) (hc : w.IsCentredAt R)
    (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) (hP : IsPrincipalAt (pullback F.X J) R) : IsDominatedByMonomials F s J w := by
  obtain ⟨g, hg⟩ := hP
  have hmod : F.IsBlowupModel (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  have hW := (hM.var hmod).1
  have hQ := hM.pullbackIdealQuasiCoherent K j F _ _ J hmod (isOpenSubspace_self hW) hJ
  have hg0 := ne_zero_of_eq_spanIn_singleton hW hQ.1 hR hg
  have hJX := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms.subset_of_isCoherentIdeal F hJ.1
  have hgJ : g ∈ pullback F.X J R := by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g)
  refine ⟨R, hR, ⟨hsnc.1.choose⟩, hc, {g}, ?_, ?_, ?_⟩
  · intro m hm
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hm
    subst hm
    refine ⟨EmptyNormSphere.pullback_subset hJX R hgJ, hg0, ?_⟩
    intro f hf
    have := hQ.2.2 R hR hf
    rw [hg] at this
    exact radicalIn_spanIn_singleton_subset this
  · rw [hg]; simp
  · intro m hm
    rw [Finset.mem_singleton] at hm; subst hm
    exact EmptyNormSphere.toFun_le_idealNorm_of_mem_pullback F hJX hc hgJ

end

section
theorem faithfulSMul_of_isScalarTower {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] [FaithfulSMul k K] : FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K K']
  exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K)
end

end TubeLevelPoints
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction
