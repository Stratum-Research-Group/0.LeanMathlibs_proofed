import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.ResidueAlgebraicIndependence
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorSpanResidueVanishing
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem forallOrthonormal_of_linearDisjoint {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLD : LinearDisjointOfPrimaryOfSeparable.{u} p) (hTaylorFactors : TaylorFactorsThroughSubst k p) (hTP : TaylorPointsDetermined k p) (hRF : RestrictionIsometricRingHom k p) :
    ForallOrthonormal k p := by
  intro K P _ _ _ _ _ η n n' j m T
  intro r yb hyb horth E c hc s₀
  classical
  letI := sumLinearOrder n n'
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨y, hyS, hind⟩ := T.indep
  choose Y hYc hY using fun l => exists_restrictTaylor_eq_of_mem_span hRF T (hyS l).1
  obtain ⟨-, hRbdd, -, -, -⟩ := hRF K P η n n' j m T
  have hYn : ∀ l, ‖(Y l : P)‖ ≤ 1 := fun l => by
    have h1 := (hRbdd (Y l)).2.2
    rw [hY l] at h1
    have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (y l) ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hyS l).2
    exact le_of_eq_of_le h1.symm h2
  have hsupKK := coeffField_sup_fieldRange_le_ambientField T.toUltrametricSetting
  have hclos : ∀ x : P, x ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) →
      x ∈ T.K' ⊔ η.fieldRange.toSubfield := fun x hx => by
    have hle : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤
        (T.K' ⊔ η.fieldRange.toSubfield).toSubring := by
      rw [Subring.closure_le]
      refine Set.union_subset (fun z hz => (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hz) ?_
      rintro _ ⟨h, rfl⟩
      exact (le_sup_right : η.fieldRange.toSubfield ≤ T.K' ⊔ η.fieldRange.toSubfield) ⟨h, rfl⟩
    exact hle hx
  have hYL : ∀ l, (Y l : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := fun l => hclos _ (hYc l)
  have hiso : ∀ cc : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs cc → Desingularization.NonarchimedeanAnalysis.supNorm cc ≤ Desingularization.NonarchimedeanAnalysis.supNorm (subst (extendedSubstSeries T.toUltrametricSetting E) cc) :=
    fun cc hcc => by
      have := supNorm_le_supNorm_sum_mul_prod_taylor_pow hp hTP hRF T y (fun l => (hyS l).1) (fun l => (hyS l).2) hind Y hY E
        {0} (fun _ => cc) (fun _ => hcc) 0 (Finset.mem_singleton_self 0)
      simp only [Finset.sum_singleton, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one, mul_one] at this
      exact this
  set k0S := residueSubfield T.toUltrametricSetting E T.K' T.le₂ with hk0S
  set AS := residueSubfield T.toUltrametricSetting E (T.K' ⊔ η.fieldRange.toSubfield) hsupKK with hAS
  set BS' := substResidueClosure T.toUltrametricSetting E hp with hBS'
  have hk0A : k0S ≤ AS := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact ⟨x, (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hxL, hx, rfl⟩
  have hk0B : k0S ≤ BS' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact residue_mem_substResidueClosure T.toUltrametricSetting E hp hTaylorFactors T.big hxL hx
  haveI : CharP k0S p := charP_subfield k0S
  set A : IntermediateField k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q) :=
    AS.toIntermediateField (fun x => hk0A x.2) with hA
  set B : IntermediateField k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q) :=
    BS'.toIntermediateField (fun x => hk0B x.2) with hB
  set yr : Fin m → ResidueFractionField (Fin n ⊕ Fin n') E.Q := fun l => residue T.toUltrametricSetting E (Y l) with hyr
  have hyA : ∀ l, yr l ∈ A := fun l => residue_mem_residueSubfield T.toUltrametricSetting E hsupKK (hYL l) (hYn l)
  have hyB : AlgebraicIndependent B yr := by
    rw [algebraicIndependent_iff]
    intro pB h0
    exact eq_zero_of_aeval_residue_eq_zero hp hTP hRF T y (fun l => (hyS l).1) (fun l => (hyS l).2) hind Y hY hYn E pB h0
  have hy0 : AlgebraicIndependent k0S yr :=
    AlgebraicIndependent.restrictScalars (R := k0S) (K := B) (algebraMap k0S B).injective hyB
  have hAalg : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k0S (Set.range yr)) a := by
    intro a ha
    obtain ⟨x, hxL, hx, rfl⟩ := (show a ∈ AS from ha)
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    exact isAlgebraic_residue_of_algebraicIndependent T E Y hYL hYn hy0 x hxL hx
  have hAsep : ∀ a ∈ A, IsSeparable k0S a → a ∈ (⊥ : IntermediateField k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q)) :=
    fun a ha hsep => IntermediateField.mem_bot.2 ⟨⟨a, mem_residueSubfield_of_isSeparable T.toUltrametricSetting E a ha hsep⟩, rfl⟩
  have hLDAB := hLD ↥k0S (ResidueFractionField (Fin n ⊕ Fin n') E.Q) A B m yr hyA hyB hAalg hAsep (by
    intro r' b hb
    have hb' : LinearIndependent k0S (fun i => ((b i : B) : ResidueFractionField (Fin n ⊕ Fin n') E.Q)) :=
      hb.map' (B.val.toLinearMap) (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have h2 := linearIndependent_pow_char hp T.toUltrametricSetting E hTaylorFactors T.big hiso r' (fun i => ((b i : B) : ResidueFractionField (Fin n ⊕ Fin n') E.Q))
      (fun i => (b i).2) hb'
    exact LinearIndependent.of_comp (B.val.toLinearMap) h2)
  have hyb1 : ∀ s, ∃ z : T.KK, (z : P) ∈ T.K' ⊔ η.fieldRange.toSubfield ∧ ‖(z : P)‖ ≤ 1 ∧
      residue T.toUltrametricSetting E z = residue T.toUltrametricSetting E (yb s) := fun s => by
    obtain ⟨z, hz, hdz⟩ := Metric.mem_closure_iff.1 (hyb s).1 1 one_pos
    have hzKK : z ∈ T.KK := by
      have hle : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring := by
        rw [Subring.closure_le]
        refine Set.union_subset (fun x hx => T.le₂ hx) ?_
        rintro _ ⟨h, rfl⟩; exact T.L_le h
      exact hle hz
    have hd : ‖((yb s : T.KK) : P) - z‖ < 1 := by rw [← dist_eq_norm]; exact hdz
    have hzn : ‖z‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max ((yb s : T.KK) : P) (-((yb s : T.KK) : P) + z)
      rw [add_neg_cancel_left] at this
      refine this.trans (max_le (hyb s).2 ?_)
      rw [← norm_neg, neg_add, neg_neg, ← sub_eq_add_neg]; exact hd.le
    refine ⟨⟨z, hzKK⟩, hclos z hz, hzn, ?_⟩
    exact (residue_eq_of_norm_sub_lt_one T.toUltrametricSetting E (hyb s).2 hzn hd).symm
  choose zb hzbL hzbn hzbe using hyb1
  set ab : Fin r → A := fun s => ⟨residue T.toUltrametricSetting E (yb s), ⟨zb s, hzbL s, hzbn s, hzbe s⟩⟩ with hab
  have hab_li : LinearIndependent k0S ab := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    choose x hxK hx hxe using fun s => (g s).2
    have hg' : ∑ s, residue T.toUltrametricSetting E (x s) * residue T.toUltrametricSetting E (yb s) = 0 := by
      have := congrArg Subtype.val hg
      rw [show (∑ s, residue T.toUltrametricSetting E (x s) * residue T.toUltrametricSetting E (yb s)) =
          ∑ s, ((g s : k0S) : ResidueFractionField (Fin n ⊕ Fin n') E.Q) * residue T.toUltrametricSetting E (yb s) from
        Finset.sum_congr rfl fun s _ => by rw [hxe s]]
      simp [Algebra.smul_def, hab] at this
      exact this
    have hterm : ∀ s, ‖((x s * yb s : T.KK) : P)‖ ≤ 1 ∧
        residue T.toUltrametricSetting E (x s * yb s) = residue T.toUltrametricSetting E (x s) * residue T.toUltrametricSetting E (yb s) := fun s =>
      ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hx s) (hyb s).2, residue_mul T.toUltrametricSetting E (hx s) (hyb s).2⟩
    obtain ⟨hsn, hsr⟩ := residue_sum T.toUltrametricSetting E Finset.univ (fun s => x s * yb s) fun s _ => (hterm s).1
    have hsum0 : residue T.toUltrametricSetting E (∑ s, x s * yb s) = 0 := by
      rw [hsr, ← hg']; exact Finset.sum_congr rfl fun s _ => (hterm s).2
    rw [residue_eq_zero_iff T.toUltrametricSetting E hsn] at hsum0
    have hor := horth (fun s => ((x s : T.KK) : P)) (fun s => hxK s) s
    have hlt : ‖((x s : T.KK) : P)‖ < 1 := by
      refine lt_of_le_of_lt hor ?_
      have : ((∑ s, x s * yb s : T.KK) : P) = ∑ b, ((x b : T.KK) : P) * ((yb b : T.KK) : P) := by
        simp
      rw [← this]; exact hsum0
    apply Subtype.ext
    rw [← hxe s]
    exact (residue_eq_zero_iff T.toUltrametricSetting E (hx s)).2 hlt
  have hLI := hLDAB.linearIndependent_left hab_li
  have hBr : ∀ β : Fin r → ResidueFractionField (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ substResidueClosure T.toUltrametricSetting E hp) →
      ∑ s, β s * residue T.toUltrametricSetting E (yb s) = 0 → ∀ s, β s = 0 := by
    intro β hβ hsum s
    have h := Fintype.linearIndependent_iff.1 hLI (fun s => (⟨β s, hβ s⟩ : B)) (by
      simp only [Function.comp_apply, Algebra.smul_def]
      exact hsum) s
    exact congrArg Subtype.val h
  exact supNorm_le_supNorm_sum_mul_taylorOverExtension hp T.toUltrametricSetting E hiso yb (fun s => (hyb s).2) hBr c hc s₀

end Desingularization.LogResolution.DeckTransformations
