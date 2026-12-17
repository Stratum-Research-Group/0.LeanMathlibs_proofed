import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Submodule
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem frameSpaceIsModel_of_normalizedBlowupIsVariety (nv : Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup.NormalizedBlowupIsVariety vk K) : Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace.FrameSpaceIsModel vk K := by
  intro j F
  refine ⟨_, isAdmissibleIdeal_top, Set.Subset.antisymm (fun R hR =>
    (nv j F F.X _ F.var F.inv isAdmissibleIdeal_top.1 isAdmissibleIdeal_top.2.1).2.2.2.1 R hR (one_mem _)) ?_⟩
  rintro S ⟨R, hR, f, hf, f0, A, rfl, ⟨p, hp, rfl⟩, d⟩
  have un : ∀ x ∈ R, IsUnitIn (localizationAt _ p) x → IsUnitIn R x := fun x hx u => by
    by_contra h; exact (d.2 ⟨hx, h⟩).2 u
  have uf : IsUnitIn R f := un f hf ⟨d.1 hf, f0, le_localizationAt _ p (mem_normalization_iff.2 (isIntegral_algebraMap
    (R := Algebra.adjoin vk.integer ((R : Set K) ∪ (fun g => g / f) '' R))
    (x := ⟨f⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, one_mem R, one_div f⟩)⟩)))⟩
  have a0 : Algebra.adjoin vk.integer ((R : Set K) ∪ (fun g => g / f) '' R) ≤ R := Algebra.adjoin_le (by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hx
    · show y / f ∈ R
      rw [div_eq_mul_inv]; exact mul_mem hy uf.2.2)
  have hn : ∀ x : K, IsIntegral R x → x ∈ R := by
    obtain ⟨A, a, -, ⟨q, hq, rfl⟩, -⟩ := F.inv R hR
    exact mem_localizationAt_of_isIntegral hq a.2.2
  have a1 : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ (fun g => g / f) '' R)) ≤ R := fun x hx => hn x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion a0).toRingHom (RingHom.id K) (by ext; rfl) (mem_normalization_iff.1 hx))
  have : localizationAt _ p = R := le_antisymm (Algebra.adjoin_le (by
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact a1 hx
    · exact (un b (a1 b.2) (isUnitIn_localizationAt hb)).2.2)) d.1
  rw [this]; exact hR

end Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
