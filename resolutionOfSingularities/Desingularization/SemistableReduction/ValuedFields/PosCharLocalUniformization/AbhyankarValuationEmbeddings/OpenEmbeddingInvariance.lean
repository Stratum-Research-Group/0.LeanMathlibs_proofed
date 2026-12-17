import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.AlgEquivInvariance
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianCriterion
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ExtensionOfBase
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.LocalRingCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.DvrCompatibility
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.StandardShapeExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.RamifiedLiftExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselLifting.ResidueRootLift
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def LinkedByOpenEmbeddings (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  HenselizationPrimitiveElement.liftToHenselization p w C ∧ LocalUniformization.IsHenselizationInvariant (↥C) Ω w

theorem trdeg_eq_rationalRank_add_of_le {p : ℕ} {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hp : p.Prime) (hS : LocalUniformizationSetting p w C) (he : linkEulerCharacteristic p w C) (hR : LocalUniformizationReduction.IsReductionToLocalUniformization p w C)
    (hH : LocalUniformization.IsHenselizationInvariant (↥C) Ω w) : LocalUniformization.AbhyankarInequality (↥C) Ω w := by
  intro L hV hcor
  obtain ⟨r, s, hI⟩ := inv_zero w C L hV.1 hcor
  obtain ⟨x, W, θ, F, hsh, hF, hFL, hLF⟩ := ResidueLifting.isHenselian_iff_exists_root_lift p w C hp hS L r s hV.1 hI
  have hno : HasNoAlgebraicImmersion w F :=
    he hp hS (fun r s x W θ K hsh hK =>
      ⟨compatibility_of_isLocalRing p w C hp hS r s x W θ K hsh hK (TameExtensionCompatibility.extension_of_valuedBase p w C hp hS r s x W θ K hsh hK),
       compatibility_of_dvr p w C hp hS r s x W θ K hsh hK (TameExtensionCompatibility.extension_of_valuedBase p w C hp hS r s x W θ K hsh hK)
        (TameExtensionCompatibility.extension_of_standardShape p w C hp hS r s x W θ hsh)⟩)
      r s x W θ F hsh hF
  have heq : henselization w (grothendieckGroup C x W θ) = henselization w L := by
    rw [← hF]
    ext a
    exact ⟨fun h => hFL h, fun h => hno a (hLF a h).1 (hLF a h).2⟩
  obtain ⟨θ', hsh', ho', hP', hh⟩ := hR hp hS r s x W θ hsh
  have hE := LocalUniformizationReduction.exists_unit_at_center hp hS x W θ' hsh' ho' hP'
  obtain ⟨t, ht0, ht1⟩ := hS.2.2.2.2.1
  have hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.RegularModels.restrict w (grothendieckGroup C x W θ')).comap (algebraMap C (grothendieckGroup C x W θ'))) := by
    rw [show (Desingularization.SemistableReduction.RegularModels.restrict w (grothendieckGroup C x W θ')).comap (algebraMap C (grothendieckGroup C x W θ')) = restrictChart w C from
      Valuation.ext fun _ => rfl]
    exact hS.2.2.2
  exact hH (grothendieckGroup C x W θ') L ⟨essFiniteType_of_residueField C r s x W θ', hG, ⟨algebraMap C _ t, ht0, ht1⟩⟩ hV (hh.trans heq) hE

def IsOpenEmbeddingEverywhere : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω),
    LocalUniformizationSetting p w C → LinkedByOpenEmbeddings p w C

theorem trdeg_eq_rationalRank_add_of_isOpen (hO : IsOpenEmbeddingEverywhere.{u}) (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {Ω : Type u} [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    LocalUniformization.AbhyankarInequality k Ω w := by
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  obtain ⟨Ω', _, _, _, w', ι, hc, hι⟩ := AbhyankarInequality.exists_completeAmbientField p Ω w
  have hS : LocalUniformizationSetting p w' (ι.comp (algebraMap k Ω)).fieldRange :=
    ⟨inferInstance, inferInstance, hc, isAlgClosedNontrivialCountableValued_range w w' ι hι hg⟩
  obtain ⟨hq, hH⟩ := hO p Fact.out Ω' w' _ hS
  exact trdeg_eq_rationalRank_add_of_algEquiv k Ω w Ω' w' ι hι
    (trdeg_eq_rationalRank_add_of_le w' _ Fact.out hS (TameExtensionCompatibility.extension_of_ramifiedLift p w' _ hq) (HenselLiftReduction.reduction_eq_of_lift p w' _) hH)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
