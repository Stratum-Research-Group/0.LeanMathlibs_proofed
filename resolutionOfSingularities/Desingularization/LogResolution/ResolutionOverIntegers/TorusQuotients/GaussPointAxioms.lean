import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']

theorem isOpenSubspace_self {X : PointSpace k K'} (hX : IsNormalVariety X) : IsOpenSubspace X X := by
  refine ⟨fun _ h => h, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hc, hXs⟩, -⟩ := hX
  rw [hXs] at hR ⊢
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hc A hA, hRA, Set.subset_biUnion_of_mem (u := fun A => spec A) hA⟩

theorem exists_dominates_of_isBlowupModel {j : ℕ} {F : EquivariantBoundaryVariety k K' j} {W : PointSpace k K'} (hW : F.IsBlowupModel W) {R : Subalgebra k K'}
    (hR : R ∈ W) : ∃ R₀ ∈ F.X, Dominates R R₀ := by
  obtain ⟨J, -, rfl⟩ := hW
  obtain ⟨R₀, hR₀, j, -, -, A, -, -, hd⟩ := hR
  exact ⟨R₀, hR₀, hd⟩

theorem isCenteredAt_of_dominates {w : LocalSeminorm k K'} {R R' : Subalgebra k K'} (hc : w.IsCentredAt R') (hd : Dominates R' R) :
    w.IsCentredAt R := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro h hu; exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h; exact (hd.2 ⟨hf, h⟩).2

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
