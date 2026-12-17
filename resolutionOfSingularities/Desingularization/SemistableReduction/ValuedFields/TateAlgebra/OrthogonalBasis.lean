import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SeparableOrthogonalBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem exists_orthogonalBasis {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLD : LinearlyDisjoint.{u} p) (hTaylorFactorization : TaylorFactorization k p) (hTP : TaylorExpansionAtPoint k p) (hRF : ResidueFieldProperties k p) :
    ExistsOrthogonalBasis k p := by
  intro K P _ _ _ _ _ η n n' j m T hess
  intro r yb hyb horth E c hc s₀
  classical
  letI := sumOfOrders n n'
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  obtain ⟨y, hyS, hind⟩ := T.indep
  choose Y hYc hY using fun l => exists_lift hRF hess T (hyS l).1
  obtain ⟨-, hRbdd, -, -, -⟩ := hRF K P η n n' j m T hess
  have hYn : ∀ l, ‖(Y l : P)‖ ≤ 1 := fun l => by
    have h1 := (hRbdd (Y l)).2.2
    rw [hY l] at h1
    have h2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (y l) ≤ 1 := supNorm_le zero_le_one (hyS l).2
    exact le_of_eq_of_le h1.symm h2
  have hsupKK := sup_norm_perturbation_le T.toReductionSetting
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
  have hiso : ∀ cc : series j E.Q, IsBounded cc → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm cc ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst (standardQuotient T.toReductionSetting E) cc) :=
    fun cc hcc => by
      have := norm_le_sup_norm hp hTP hRF hess T y (fun l => (hyS l).1) (fun l => (hyS l).2) hind Y hY E
        {0} (fun _ => cc) (fun _ => hcc) 0 (Finset.mem_singleton_self 0)
      simp only [Finset.sum_singleton, Finsupp.coe_zero, Pi.zero_apply, pow_zero,
        Finset.prod_const_one, mul_one] at this
      exact this
  set k0S := residueSubfield T.toReductionSetting E T.K' T.le₂ with hk0S
  set AS := residueSubfield T.toReductionSetting E (T.K' ⊔ η.fieldRange.toSubfield) hsupKK with hAS
  set BS' := basis T.toReductionSetting E hp with hBS'
  have hk0A : k0S ≤ AS := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact ⟨x, (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hxL, hx, rfl⟩
  have hk0B : k0S ≤ BS' := by
    rintro _ ⟨x, hxL, hx, rfl⟩
    exact residue_mem_subset T.toReductionSetting E hp hTaylorFactorization T.big hxL hx
  haveI : CharP k0S p := charP_subring k0S
  set A : IntermediateField k0S (valuationRing (Fin n ⊕ Fin n') E.Q) :=
    AS.toIntermediateField (fun x => hk0A x.2) with hA
  set B : IntermediateField k0S (valuationRing (Fin n ⊕ Fin n') E.Q) :=
    BS'.toIntermediateField (fun x => hk0B x.2) with hB
  set yr : Fin m → valuationRing (Fin n ⊕ Fin n') E.Q := fun l => root T.toReductionSetting E (Y l) with hyr
  have hyA : ∀ l, yr l ∈ A := fun l => mem_residueSubring T.toReductionSetting E hsupKK (hYL l) (hYn l)
  have hyB : AlgebraicIndependent B yr := by
    rw [algebraicIndependent_iff]
    intro pB h0
    exact linearIndependent_basis hp hTP hRF hess T y (fun l => (hyS l).1) (fun l => (hyS l).2) hind Y hY hYn E pB h0
  have hy0 : AlgebraicIndependent k0S yr :=
    AlgebraicIndependent.restrictScalars (R := k0S) (K := B) (algebraMap k0S B).injective hyB
  have hAalg : ∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k0S (Set.range yr)) a := by
    intro a ha
    obtain ⟨x, hxL, hx, rfl⟩ := (show a ∈ AS from ha)
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    exact isAlgebraic_extension T E Y hYL hYn hy0 x hxL hx
  have hAsep : ∀ a ∈ A, IsSeparable k0S a → a ∈ (⊥ : IntermediateField k0S (valuationRing (Fin n ⊕ Fin n') E.Q)) :=
    fun a ha hsep => IntermediateField.mem_bot.2 ⟨⟨a, exists_primitive_element_of_separable T.toReductionSetting E a ha hsep⟩, rfl⟩
  have hLDAB := hLD ↥k0S (valuationRing (Fin n ⊕ Fin n') E.Q) A B m yr hyA hyB hAalg hAsep (by
    intro r' b hb
    have hb' : LinearIndependent k0S (fun i => ((b i : B) : valuationRing (Fin n ⊕ Fin n') E.Q)) :=
      hb.map' (B.val.toLinearMap) (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have h2 := isSeparable_basis hp T.toReductionSetting E hTaylorFactorization T.big hiso r' (fun i => ((b i : B) : valuationRing (Fin n ⊕ Fin n') E.Q))
      (fun i => (b i).2) hb'
    exact LinearIndependent.of_comp (B.val.toLinearMap) h2)
  have hyb1 : ∀ s, ∃ z : T.KK, (z : P) ∈ T.K' ⊔ η.fieldRange.toSubfield ∧ ‖(z : P)‖ ≤ 1 ∧
      root T.toReductionSetting E z = root T.toReductionSetting E (yb s) := fun s => by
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
    exact (residue_eq_of_norm_sub_lt T.toReductionSetting E (hyb s).2 hzn hd).symm
  choose zb hzbL hzbn hzbe using hyb1
  set ab : Fin r → A := fun s => ⟨root T.toReductionSetting E (yb s), ⟨zb s, hzbL s, hzbn s, hzbe s⟩⟩ with hab
  have hab_li : LinearIndependent k0S ab := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    choose x hxK hx hxe using fun s => (g s).2
    have hg' : ∑ s, root T.toReductionSetting E (x s) * root T.toReductionSetting E (yb s) = 0 := by
      have := congrArg Subtype.val hg
      rw [show (∑ s, root T.toReductionSetting E (x s) * root T.toReductionSetting E (yb s)) =
          ∑ s, ((g s : k0S) : valuationRing (Fin n ⊕ Fin n') E.Q) * root T.toReductionSetting E (yb s) from
        Finset.sum_congr rfl fun s _ => by rw [hxe s]]
      simp [Algebra.smul_def, hab] at this
      exact this
    have hterm : ∀ s, ‖((x s * yb s : T.KK) : P)‖ ≤ 1 ∧
        root T.toReductionSetting E (x s * yb s) = root T.toReductionSetting E (x s) * root T.toReductionSetting E (yb s) := fun s =>
      ⟨by rw [Subfield.coe_mul]; exact norm_mul_le_one (hx s) (hyb s).2, residue_mul T.toReductionSetting E (hx s) (hyb s).2⟩
    obtain ⟨hsn, hsr⟩ := residueOfIntegral_sum T.toReductionSetting E Finset.univ (fun s => x s * yb s) fun s _ => (hterm s).1
    have hsum0 : root T.toReductionSetting E (∑ s, x s * yb s) = 0 := by
      rw [hsr, ← hg']; exact Finset.sum_congr rfl fun s _ => (hterm s).2
    rw [residue_eq_zero_iff T.toReductionSetting E hsn] at hsum0
    have hor := horth (fun s => ((x s : T.KK) : P)) (fun s => hxK s) s
    have hlt : ‖((x s : T.KK) : P)‖ < 1 := by
      refine lt_of_le_of_lt hor ?_
      have : ((∑ s, x s * yb s : T.KK) : P) = ∑ b, ((x b : T.KK) : P) * ((yb b : T.KK) : P) := by
        simp
      rw [← this]; exact hsum0
    apply Subtype.ext
    rw [← hxe s]
    exact (residue_eq_zero_iff T.toReductionSetting E (hx s)).2 hlt
  have hLI := hLDAB.linearIndependent_left hab_li
  have hBr : ∀ β : Fin r → valuationRing (Fin n ⊕ Fin n') E.Q, (∀ s, β s ∈ basis T.toReductionSetting E hp) →
      ∑ s, β s * root T.toReductionSetting E (yb s) = 0 → ∀ s, β s = 0 := by
    intro β hβ hsum s
    have h := Fintype.linearIndependent_iff.1 hLI (fun s => (⟨β s, hβ s⟩ : B)) (by
      simp only [Function.comp_apply, Algebra.smul_def]
      exact hsum) s
    exact congrArg Subtype.val h
  exact norm_le_of_sum_orthogonal hp T.toReductionSetting E hiso yb (fun s => (hyb s).2) hBr c hc s₀

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
