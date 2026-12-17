import Foliation.Curves.GlobalStep.DeltaInequalityOnBlowup
import Foliation.Curves.GlobalStep.DivisorValuationStatement

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}
  {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem isAlgebraic_of_kummerChart (ch : KummerChart D X W V L) (x : L) : IsAlgebraic K x := by
  have hint : ∀ y ∈ insert ch.g (Set.range ch.t), IsIntegral K y := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.g_pow]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow ch.m_pos (by rw [ch.t_pow]; exact isIntegral_algebraMap)
  have := IntermediateField.isAlgebraic_adjoin hint
  have hx : x ∈ IntermediateField.adjoin K (insert ch.g (Set.range ch.t)) := by rw [ch.adjoin_eq_top]; trivial
  have h1 : IsAlgebraic K (⟨x, hx⟩ : IntermediateField.adjoin K (insert ch.g (Set.range ch.t))) :=
    Algebra.IsAlgebraic.isAlgebraic _
  exact h1.algHom (IntermediateField.adjoin K (insert ch.g (Set.range ch.t))).val

theorem exists_div_eq_of_kummerChart (ch : KummerChart D X W V L) (x : L) : ∃ a ∈ ch.A', ∃ b ∈ ch.A', b ≠ 0 ∧ x = a / b := by
  have := perfectBaseField_of_charZero' k
  have : IsFractionRing ch.A K := ((ChartProperties.subalgebraSpectrumProperties k).chart ch.isChart).2.1
  have hA : IsAlgebraic ch.A x := (IsFractionRing.isAlgebraic_iff ch.A K L).2 (isAlgebraic_of_kummerChart ch x)
  obtain ⟨y, hy0, hyi⟩ := hA.exists_integral_multiple
  have hyL : algebraMap ch.A L y ≠ 0 := by
    intro h
    apply hy0
    have : algebraMap K L (y : K) = 0 := h
    exact Subtype.ext ((map_eq_zero_iff _ (algebraMap K L).injective).1 this)
  refine ⟨y • x, (kummerChart_mem_integralClosure_iff ch _).2 hyi, algebraMap ch.A L y, (kummerChart_mem_integralClosure_iff ch _).2 isIntegral_algebraMap,
    hyL, ?_⟩
  rw [Algebra.smul_def, mul_div_cancel_left₀ _ hyL]

theorem nonGoodIdealPullback_isCosupportedInNonGoodLocus_principal (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) :
    IsCosupportedInNonGoodLocus D X V (nonGoodIdealPullback D X) ∧ ∀ R ∈ V, IsPrincipalAt (nonGoodIdealPullback D X) R := by
  have := perfectBaseField_of_charZero' k
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.1.2 R hR⟩
  have hover : LiesOver V X := fun R hR => exists_centre_of_isPrincipalizingBlowupModel hW (hV.1.1 hR)
  refine ⟨⟨((ChartProperties.idealSheafAxioms k).pull_idl hX.1 hVV hover hX.2.1).1, fun R _ f hf => ?_⟩, fun R hR => ?_⟩
  · exact ⟨nonGoodIdealPullback_subset hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  · obtain ⟨J, -, -, -, hprinc⟩ := hW
    obtain ⟨g, -, hg⟩ := hprinc R (hV.1.1 hR)
    exact ⟨g, hg⟩

theorem nonGoodIdealPullback_subset_nonUnits (hX : HasCoherentNonGoodLocus D X) {E R1 : Subalgebra k K} (hEloc : IsLocalSubalgebra E)
    (hEZ : ∃ R₀ ∈ X, Dominates E R₀ ∧ ¬ InLogCanonicalLocus k D R₀) (hdom : Dominates E R1) : nonGoodIdealPullback D X R1 ⊆ nonUnits E := by
  have := perfectBaseField_of_charZero' k
  obtain ⟨R₀, hR₀, hER₀, hnlc⟩ := hEZ
  have hgen : {f | ∃ R' ∈ X, Dominates R1 R' ∧ f ∈ nonGoodLocusIdeal D X R'} ⊆ nonUnits E := by
    rintro f ⟨R', hR', hd', hf⟩
    have hEq : R' = R₀ := (ChartProperties.normalVarietyProperties k).dom_eq hX.1 hR' hR₀ hEloc (dominates_trans' hdom hd') hER₀
    subst hEq
    exact hER₀.2 (hf.2 R' hR' le_rfl hnlc)
  intro x hx
  have h1 : x ∈ spanIn E {f | ∃ R' ∈ X, Dominates R1 R' ∧ f ∈ nonGoodLocusIdeal D X R'} :=
    spanIn_over_larger_of_spanIn hdom.1 _ ▸ (Submodule.subset_span hx : x ∈ spanIn E (nonGoodIdealPullback D X R1))
  rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hEloc]
  exact Submodule.span_mono hgen h1

theorem exists_pos_of_mem_nonUnits {ν : AddValuation K (WithTop ℤ)} {E : Subalgebra k K} (hν : IsNormalizedValuationOf ν (E : Set K))
    {x : K} (hx : x ∈ nonUnits E) (hx0 : x ≠ 0) : ∃ a : ℤ, ν x = a ∧ 0 < a := by
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hx0
  have h0 : 0 ≤ ν x := (mem_iff_val_nonneg hν x).1 hx.1
  rw [ha] at h0
  have h0' : (0 : ℤ) ≤ a := by exact_mod_cast h0
  refine ⟨a, ha, lt_of_le_of_ne h0' ?_⟩
  rintro rfl
  apply hx.2
  refine ⟨hx.1, hx0, (mem_iff_val_nonneg hν _).2 ?_⟩
  rw [val_inv_eq_neg_intCast ν ha]; simp

end
end Foliation.Curves.GlobalStep
