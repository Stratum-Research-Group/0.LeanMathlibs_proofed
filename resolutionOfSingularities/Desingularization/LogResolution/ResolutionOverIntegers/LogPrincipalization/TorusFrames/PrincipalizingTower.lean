import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.AdmissibleIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [Algebra Λ (WittVector p O)]

theorem isAdmissibleIdeal_unitIdeal (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) : F.IsAdmissibleIdeal F.X unitIdeal := by
  refine ⟨(hI.ops F.idl F.idl).2.2.2.2, (hI.ops_inv F.idl F.πinv F.πinv).2.2.2.2, fun R hR x hx => ?_⟩
  rw [hI.pull_self F.var F.idl hR] at hx
  have hxR : x ∈ R := (hI.at_pt (isOpenSubspace_self hV F.var) F.idl hR).1 hx
  exact ⟨hxR, 1, by rw [pow_one]; exact Submodule.subset_span hxR⟩

end

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K] [FaithfulSMul Λ K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [Algebra Λ (WittVector p O)]

theorem isNormalVariety_of_isOpenSubspace (hV : VarietyProperties Λ) (hM : ModelProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K₂ j} {W V : PointSpace Λ K₂}
    (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hne : V.Nonempty) : IsNormalVariety V ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X :=
  ⟨hV.openVar K₂ V W (hM.var hW).1 hVW hne, liesOver_trans (liesOver_of_subset hVW.1) (hM.var hW).2.2.1.1⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent
