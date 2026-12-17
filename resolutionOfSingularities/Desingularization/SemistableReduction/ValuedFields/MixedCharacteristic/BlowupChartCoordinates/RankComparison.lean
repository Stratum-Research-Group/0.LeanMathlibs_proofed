import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.HenselianInvariance
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.RationalRankResidueDegree
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm

theorem rank_eq_of_le_of_le {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {w : Valuation Ω ℝ≥0}
    (hG : (fun (P Q : Prop) (_ : ValuedFieldExtensions.trivialValuation k Ω w = (P ∨ Q)) => Q) _ _ rfl)
    {K K' : IntermediateField k Ω}
    (hK : Algebra.EssFiniteType k K) (hK' : Algebra.EssFiniteType k K') (hsub : (K' : Set Ω) ⊆ henselization w K) {r s : ℕ}
    {x : Fin r → Ω} {W : Fin s → Ω} (hx : ∀ i, x i ∈ K') (hW : ∀ l, W l ∈ K') (hxi : IsValueIndependent k w x)
    (hWi : IsResidueAlgIndependent k w W) (hr : r = rationalRank k (restrict w K)) (hs : s = residueTranscendenceDegree k (restrict w K)) :
    r = rationalRank k (restrict w K') ∧ s = residueTranscendenceDegree k (restrict w K') := by
  have hw : ValuedFieldExtensions.trivialValuation k Ω w := Or.inr hG
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have hB := ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  have hA := ValuedFieldExtensions.AlgebraicallyClosedValuedField.rationalRank_add_residueTrdeg_le hw
  obtain ⟨E, hE⟩ := (hB K).1
  have hKE : K ≤ E := fun a ha => by rw [← SetLike.mem_coe, hE]; exact (hB K).2.1 ha
  have hK'E : K' ≤ E := fun a ha => by rw [← SetLike.mem_coe, hE]; exact hsub ha
  have hsub₁ : ((K ⊔ K' : IntermediateField k Ω) : Set Ω) ⊆ henselization w K := by
    rw [← hE]; exact sup_le hKE hK'E
  have hfin : Algebra.EssFiniteType k (K ⊔ K' : IntermediateField k Ω) := by
    classical
    obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.1 hK
    obtain ⟨t', ht'⟩ := IntermediateField.essFiniteType_iff.1 hK'
    exact IntermediateField.essFiniteType_iff.2 ⟨t ∪ t', by rw [Finset.coe_union, adjoin_union, ht, ht']⟩
  obtain ⟨-, hrs⟩ := ShapeInvariance.invariant_of_isAlgClosedNontrivialCountableValued hw (ShapeInvariance.le_le_of_isAlgClosedNontrivialCountableValued hw (le_sup_left : K ≤ K ⊔ K') hsub₁)
  have hmono := (ValuedFieldExtensions.AlgebraicallyClosedValuedField.ramificationIndex_mul_inertiaDegree_le hw K' (K ⊔ K') le_sup_right).2.1 hfin
  exact ⟨le_antisymm (Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality.le_rationalRank hw hA hK' hx hxi) (hr ▸ hmono.1.trans hrs.1.le),
    le_antisymm (Desingularization.SemistableReduction.RegularModels.ChartExpansion.AbhyankarInequality.le_residueTrdeg hw hA hK' hW hWi) (hs ▸ hmono.2.trans hrs.2.le)⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
