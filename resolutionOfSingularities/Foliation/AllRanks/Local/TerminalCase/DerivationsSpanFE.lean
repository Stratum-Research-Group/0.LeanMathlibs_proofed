import Foliation.AllRanks.Local.TerminalCase.LocalizingElement
import Foliation.AllRanks.Local.TerminalCase.SaturationAlongBoundaryInputs
import Foliation.AllRanks.Local.RuleLists.DerivationStableFields
import Foliation.AllRanks.Local.RuleLists.ChartRingOfRules

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem exists_mul_mem_ash_of_mem_kn (hS : S.IsStandardRings) {z : E} (hz : z ∈ paramField S) : ∃ s ∈ S.affineRing, s ≠ 0 ∧ s * z ∈ normalizationInParams S := by
  have hAK : S.affineRing ≤ S.functionField.toSubalgebra := fun x hx => hS.affineRing_le hx
  letI algAK : Algebra S.affineRing S.functionField := (Subalgebra.inclusion hAK).toRingHom.toAlgebra
  haveI : IsScalarTower S.affineRing S.functionField E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FaithfulSMul S.affineRing S.functionField :=
    (faithfulSMul_iff_algebraMap_injective S.affineRing S.functionField).2 (Subalgebra.inclusion_injective hAK)
  haveI : IsFractionRing S.affineRing S.functionField := by
    refine IsFractionRing.of_field S.affineRing S.functionField fun z => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hS.affineRing_fraction z z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  have halg : IsAlgebraic S.affineRing z := (IsFractionRing.isAlgebraic_iff S.affineRing S.functionField E).2 (hS.isAlgebraic.isAlgebraic z)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  exact ⟨y, y.2, fun h => hy0 (Subtype.ext h), mem_Ash.2
    ⟨hy, (paramField S).mul_mem ((paramField S).algebraMap_mem ⟨y, hS.affineRing_le y.2⟩) hz⟩⟩

variable {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ}

theorem exists_eq_sum_smul_X_of_mem_extendedFoliation (hT : TS.IsTerminalSettingData) : ∀ θ ∈ Statement.RationalCharts.extendedFoliation S.functionField TS.foliation, ∃ c : Fin TS.ρ → E, θ = ∑ j, c j • TS.derivBasis j := by
  classical
  have hG := hT.isStdG
  have hS := hG.toIsStandardRings
  haveI := hS.charZero
  obtain ⟨t, ht⟩ := Ash_fg hG
  intro θ hθ
  induction hθ using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨fun j => r * a j, by simp only [Finset.smul_sum, smul_smul]⟩
  | mem θ hθ =>
    have hθF : θ ∈ Statement.RationalCharts.extendedFoliation S.functionField TS.foliation := Submodule.subset_span hθ
    obtain ⟨D, -, hD⟩ := hθ
    have hK : ∀ a ∈ S.functionField, θ a ∈ S.functionField := fun a ha => by rw [hD ⟨a, ha⟩]; exact (D ⟨a, ha⟩).2
    have hKn : ∀ z ∈ paramField S, θ z ∈ paramField S := fun z hz =>
      FrameDerivation.derivation_mem_of_isIntegral θ (F := S.functionField) (L := (paramField S).restrictScalars k)
        (fun a ha => (paramField S).algebraMap_mem ⟨a, ha⟩) hK hz (hS.isAlgebraic.isAlgebraic z).isIntegral
    have hnK : ∀ i, S.regularParams i ∈ paramField S := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    have htst : ∀ q, testValues S t θ q ∈ paramField S := by
      rintro (a | i)
      · exact hKn _ (mem_Ash.1 (ht ▸ Algebra.subset_adjoin a.2)).2
      · exact (paramField S).div_mem (hKn _ (hnK i)) (hnK i)
    choose s hsA hs0 hs using fun q => exists_mul_mem_ash_of_mem_kn hS (htst q)
    have hP0 : ∏ q, s q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hs0 q
    have hL : IsLogDerivation S ((∏ q, s q) • θ) := by
      refine isLogDerivation_of_testValues_mem hG ht _ fun q => Ash_le_boundaryNormalization hS ?_
      have e : testValues S t ((∏ q, s q) • θ) q = (∏ q' ∈ Finset.univ.erase q, s q') * (s q * testValues S t θ q) := by
        rw [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ q)]
        rcases q with a | i
        · rfl
        · exact mul_div_assoc _ _ _
      rw [e]
      exact (normalizationInParams S).mul_mem ((normalizationInParams S).prod_mem fun q' _ => A_le_Ash hS (hsA q')) (hs q)
    obtain ⟨c, -, hc⟩ := hT.derivBasis_spans _ (Submodule.smul_mem _ _ hθF) hL
    refine ⟨fun j => (∏ q, s q)⁻¹ * c j, ?_⟩
    simp only [← smul_smul, ← Finset.smul_sum]
    rw [← hc, smul_smul, inv_mul_cancel₀ hP0, one_smul]

theorem foliationSpannedByFrame : FoliationSpannedByFrame (k := k) (Ω := Ω) (E := E) := by
  classical
  intro S Ξ _ _ TS hT θ hθ
  have hS := hT.isStdG.toIsStandardRings
  obtain ⟨c, rfl⟩ := exists_eq_sum_smul_X_of_mem_extendedFoliation hT θ hθ
  have hu : IsUnit TS.frameLift.det := isUnit_iff_ne_zero.2 hT.frameLift_det_inv_mem.1
  have hX0 : ∀ j, S.liftedMonomial (TS.frame.frameExponent j) ≠ 0 := fun j => RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS (hasSettingValuationFacts_of_toIsStandardRings hS).b2L1 (hT.isTerminalFrame.frameExponent_mem_divisibleValueGroup j)
  refine ⟨fun j => (∑ l, c l * TS.frameLift⁻¹ l j) * (S.liftedMonomial (TS.frame.frameExponent j))⁻¹, ?_⟩
  have e1 : ∀ j, ((∑ l, c l * TS.frameLift⁻¹ l j) * (S.liftedMonomial (TS.frame.frameExponent j))⁻¹) • TS.frameDeriv j =
      ∑ m, ((∑ l, c l * TS.frameLift⁻¹ l j) * TS.frameLift j m) • TS.derivBasis m := by
    intro j
    rw [TerminalSettingData.frameDeriv, smul_smul, mul_assoc, inv_mul_cancel₀ (hX0 j), mul_one, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => smul_smul _ _ _
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have h1 : (Matrix.vecMul (Matrix.vecMul c TS.frameLift⁻¹) TS.frameLift) m = c m := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  exact h1.symm

end Foliation.AllRanks.Local.TerminalCase
