import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DominanceComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isStableIdeal_congr {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {W : ModelSpace vk K} {J J' : IdealSheaf vk K}
    (h : ∀ R ∈ W, J R = J' R) (hs : c.IsStableIdeal W J) : c.IsStableIdeal W J' := by
  obtain ⟨⟨hI, hG, hC⟩, hm⟩ := hs
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro A hA hsub
    obtain ⟨S, h1, h2, h3, h4⟩ := hI A hA hsub
    exact ⟨S, h1, h2, h3, fun R hR => (h R (hsub hR)).symm.trans (h4 R hR)⟩
  · intro A hA hGA hsub
    obtain ⟨S, h1, h2, h4⟩ := hG A hA hGA hsub
    exact ⟨S, h1, h2, fun R hR => (h R (hsub hR)).symm.trans (h4 R hR)⟩
  · intro R hR
    rw [← h R hR]
    exact hC R hR
  · intro m hm' R hR p hp f hf
    rw [← h R hR] at hf ⊢
    exact hm m hm' R hR p hp f hf
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma isStableIdeal_boundaryIdeal (hSO : StableUnderIdealOperations vk) (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) : A.IsStableIdeal A.boundaryIdeal :=
  isStableIdeal_congr A.c (fun _ hR => (hI.pull_self A.F.var A.F.idl hR).symm) (hSO A.K A.j A.F A.c).1

lemma isStableIdeal_wallQuotientIdeal (hSO : StableUnderIdealOperations vk) (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) (N M : ℕ) (a b : IdealSheaf vk A.K)
    (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) : A.IsStableIdeal (wallQuotientIdeal A N M a b) := by
  have hops := (hSO A.K A.j A.F A.c).2
  have hπ := isStableIdeal_boundaryIdeal hSO hI A
  have hpow := (hops _ _ hπ hπ).2.2 (N * M)
  have hmb := (hops _ _ hpow hb).2.1
  have h2 := (hops _ _ ha hmb).1
  have h1 := (hops _ _ ha hb).1
  exact (hops _ _ h1 h2).2.1

lemma isOpenSubspace_wallQuotientOpen (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (A : LocalizedFrame vk) (N M : ℕ) (a b : IdealSheaf vk A.K)
    (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (hs : A.IsStableIdeal (wallQuotientIdeal A N M a b)) :
    IsOpenSubspace (wallQuotientOpen A N M a b) (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) := by
  have hW := hN.var A.F.var hs.1.1
  have hWW : IsOpenSubspace (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) (normalizedBlowup A.variety (wallQuotientIdeal A N M a b)) :=
    ⟨subset_rfl, fun R hR => hV.pt hW.1 hR⟩
  have hov := hW.2.1.1
  have hpa := (hI.pull_idl A.F.var hWW hov ha.1.1).1
  have hpb := (hI.pull_idl A.F.var hWW hov hb.1.1).1
  have hpπ := (hI.pull_idl A.F.var hWW hov A.F.idl).1
  have hpow := (hI.ops hpπ hpπ).2.2.1 (N * M)
  have hmul := (hI.ops hpow hpb).1
  have o1 := (hI.le_open hWW hpa hpb).1
  have o2 := (hI.le_open hWW hmul hpa).1
  have := hV.inter o1 o2
  convert this using 1
  ext R
  simp only [wallQuotientOpen, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_setOf_eq]
  tauto

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
