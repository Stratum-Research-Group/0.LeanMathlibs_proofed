import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.HenselianField
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem exists_transcendenceBasis {K : IntermediateField k Ω} {n : ℕ} (hn : Algebra.trdeg k K = n) {ι : Type} [Fintype ι]
    (t : ι → Ω) (htK : ∀ i, t i ∈ K) (ht : AlgebraicIndependent k t) (hcard : n ≤ Fintype.card ι) :
    ∀ a ∈ K, IsIntegral (adjoin k (Set.range t)) a := by
  intro a haK
  by_contra hint
  have htr : Transcendental (Algebra.adjoin k (Set.range t)) a := by
    intro halg
    exact hint ((isAlgebraic_adjoin_iff.2 halg).isIntegral)
  have h1 : AlgebraicIndependent k (fun o : Option ι => o.elim a t) :=
    AlgebraicIndependent.option_iff.2 ⟨ht, htr⟩
  let f : Option ι → K := fun o => ⟨o.elim a t, by cases o <;> simp [haK, htK]⟩
  have h2 : AlgebraicIndependent k f := AlgebraicIndependent.of_comp K.val (by
    convert h1 using 1; funext o; cases o <;> rfl)
  have h3 := h2.lift_cardinalMk_le_trdeg
  rw [hn] at h3
  simp [Cardinal.mk_fintype] at h3
  norm_cast at h3
  omega

theorem isIntegral_trans {E L : IntermediateField k Ω} (hEL : E ≤ L)
    (hL : ∀ b ∈ L, IsIntegral E b) {a : Ω} (ha : IsIntegral L a) : IsIntegral E a := by
  letI : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  haveI : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral E L := ⟨fun b =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective).1 (hL b b.2)⟩
  first
  | exact IsIntegral.trans _ ha
  | exact _root_.isIntegral_trans _ ha

theorem aeval_coe {L : IntermediateField k Ω} {m : ℕ} (W : Fin m → L) (P : MvPolynomial (Fin m) k) :
    ((MvPolynomial.aeval W P : L) : Ω) = MvPolynomial.aeval (fun i => (W i : Ω)) P := by
  have h : (L.val).comp (MvPolynomial.aeval W) = MvPolynomial.aeval (fun i => (W i : Ω)) :=
    MvPolynomial.algHom_ext fun i => by simp
  exact congrArg (fun f => f P) h
end

theorem isHenselian_of_isAlgebraic (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    algebraicHenselization p w C := by
  intro _ _ L r s hL hI x W hxL hWL hx hW a ha
  let x' : Fin r → L := fun i => ⟨x i, hxL i⟩
  let W' : Fin s → L := fun l => ⟨W l, hWL l⟩
  have hv : ∀ c : C, restrictExtension w L (algebraMap C L c) = restrictChart w C c := fun _ => rfl
  have hind' : AlgebraicIndependent C (Sum.elim x W) := by
    first
    | have hind : AlgebraicIndependent C (Sum.elim x' W') := by
        refine AbhyankarInequality.algebraicIndependent_union hv ?_ ?_
        · exact ⟨fun i h => hx.1 i (congrArg Subtype.val h), fun a γ hγ h => hx.2 a γ hγ h⟩
        · intro P h1 h2
          have := hW P h1 h2
          show w ((MvPolynomial.aeval W' P : L) : Ω) = 1
          rw [aeval_coe]; exact this
      have := hind.map' (f := L.val) Subtype.val_injective
      convert this using 1
      funext i; cases i <;> rfl
    | have hind := _root_.Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.algebraicIndependent_union hv
        ⟨fun i h => hx.1 i (congrArg Subtype.val (show x' i = 0 from h)),
          fun a γ hγ h => hx.2 a γ hγ h⟩
        (by
          intro P h1 h2
          have := hW P h1 h2
          show w ((MvPolynomial.aeval W' P : L) : Ω) = 1
          rw [_root_.Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe]; exact this)
      have := hind.map' (f := L.val) Subtype.val_injective
      convert this using 1
      funext i; cases i <;> rfl
  have hn : Algebra.trdeg C L = ((r + s : ℕ) : Cardinal) := by
    have := AbhyankarInequality.trdeg_eq hI.2.2; simpa using this
  have hEL : adjoin C (Set.range x ∪ Set.range W) ≤ L := by
    refine adjoin_le_iff.2 ?_
    rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact hxL i
    · exact hWL l
  have hint := exists_transcendenceBasis hn (Sum.elim x W) (fun i => by cases i <;> simp <;> [exact hxL _; exact hWL _]) hind' (by simp)
  rw [Set.Sum.elim_range] at hint
  exact (isIntegral_trans hEL hint ha.1.isIntegral).isAlgebraic

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
