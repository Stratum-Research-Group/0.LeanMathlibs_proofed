import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.HironakaSingleBlowupOfRegularSmooth
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace ReachableSingleBlowup

theorem exists_isBlowupAlongIdealSheaf_of_isReachable {k : Type u} [Field k] {X : Scheme.{u}} [IsNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X)
    {ι : Type} (s t : BlowupSequenceState X ι) (hs : ∃ a : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf s.π a ∧ (a.support : Set X) ⊆ Z)
    (h : IsReachableByAdmissibleBlowups p Z s t) : ∃ a : X.IdealSheafData, Desingularization.Blowup.IsBlowupAlongIdealSheaf t.π a ∧ (a.support : Set X) ⊆ Z := by
  induction h with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨a, ha, haZ⟩ := ih
    obtain ⟨C, f, hf, -, hC, hπ, -, -⟩ := hbc
    obtain ⟨K, hK, hKS⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.blowupCompIsBlowup X b.W c.W b.π f a C ha hf
    refine ⟨K, hπ ▸ hK, ?_⟩
    intro x hx
    rcases hKS hx with h | ⟨y, hy, rfl⟩
    · exact haZ h
    · exact hC hy

end ReachableSingleBlowup

theorem admissibleSequenceIsBlowup : AdmissibleSequenceIsBlowup.{u} := by
  intro k _ X p _ _ Z ι M Ex t h
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := by constructor
  refine ReachableSingleBlowup.exists_isBlowupAlongIdealSheaf_of_isReachable p Z (BlowupSequenceState.initial M Ex) t ⟨⊤, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.IteratedBlowupAlongIdealSheaf.isBlowupAlongIdealSheaf_id_top X, ?_⟩ h
  simp [Scheme.IdealSheafData.support_top]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
