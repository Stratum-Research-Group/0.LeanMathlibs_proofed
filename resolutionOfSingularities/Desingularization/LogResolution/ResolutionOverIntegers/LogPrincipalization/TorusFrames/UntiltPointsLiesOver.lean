import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalizingTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isLogRegular_of_isStrictNormalCrossingsPrincipal {π : IdealSheaf Λ K} {R : Subalgebra Λ K} (h : IsStrictNormalCrossingsPrincipal π R) : IsLogRegular π R := by
  obtain ⟨⟨C, -⟩, -⟩ := h
  exact ⟨C⟩

theorem idealNorm_boundaryIdeal_lt_one {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {w : LocalSeminorm Λ K} (hw : w ∈ F.normSphere) : idealNorm F.X F.π w < 1 := by
  rw [hw.2]
  exact Real.exp_lt_one_iff.2 (by norm_num)

theorem mem_tube_of_mem_normSphere {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {w : LocalSeminorm Λ K} (hw : w ∈ F.normSphere) {A : PointSpace Λ K} {R : Subalgebra Λ K}
    (hR : R ∈ A) (hc : w.IsCentredAt R) : w ∈ F.tube A :=
  ⟨hw.1.1, hw.1.2.1, R, hR, hc⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
