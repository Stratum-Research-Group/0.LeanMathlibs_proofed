import Foliation.Curves.Local.NormalModule.ConnectionMatrixApproximation
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def derivationRestrictToField {L : IntermediateField k Ω} (θ : Derivation k L L)
    {L0 : IntermediateField k Ω} (h : L0 ≤ L) : Derivation k L0 Ω where
  toFun a := derivationToFun θ a
  map_add' a b := derivationToFun_add θ (h a.2) (h b.2)
  map_smul' c a := by
    show derivationToFun θ ((c • a : L0) : Ω) = c • derivationToFun θ a
    rw [derivationToFun_of_mem θ (h (c • a).2), derivationToFun_of_mem θ (h a.2)]
    have : (⟨((c • a : L0) : Ω), h (c • a).2⟩ : L) = c • (⟨(a : Ω), h a.2⟩ : L) := rfl
    rw [this, Derivation.map_smul]; rfl
  map_one_eq_zero' := by
    show derivationToFun θ ((1 : L0) : Ω) = 0
    rw [derivationToFun_of_mem θ (h (1 : L0).2)]
    have : (⟨((1 : L0) : Ω), h (1 : L0).2⟩ : L) = 1 := rfl
    rw [this, Derivation.map_one_eq_zero]; rfl
  leibniz' a b := by
    show derivationToFun θ ((a * b : L0) : Ω) = a • derivationToFun θ b + b • derivationToFun θ a
    rw [show ((a * b : L0) : Ω) = (a : Ω) * (b : Ω) from rfl, derivationToFun_mul θ (h a.2) (h b.2)]
    rfl

@[simp] theorem derivationRestrict_apply {L : IntermediateField k Ω} (θ : Derivation k L L)
    {L0 : IntermediateField k Ω} (h : L0 ≤ L) (a : L0) : derivationRestrictToField θ h a = derivationToFun θ a := rfl

namespace DenseBlockData

variable {S : DenseBlockData F}

theorem extendedDerivation_mem_boundedDerivations_and_eq_Df_of_le_Ka (S : DenseBlockData F) (hS : S.IsStandard) (hL15 : MaxThickTowerDerivationStructure K F) (hLJ : S.towerTopField ≤ algClosureInCompletion K) :
    S.extendedDerivation ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedDerivation a = S.derivationFn a := by
  obtain ⟨θ, hθ, -⟩ := (hL15.2.2.1 S.tower hS.tower_maxThick).1 (derivationRestrictToField S.derivation hLJ)
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = S.derivationFn a :=
    ⟨θ, hθ.1, fun a => hθ.2 a⟩
  unfold extendedDerivation
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem derivation_eq_of_agree_towerTopField_and_z (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hLJ : S.towerTopField ≤ algClosureInCompletion K)
    (hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K)
    (D1 D2 : Derivation k (algClosureInCompletion K) Ω) (h1 : ∀ x : algClosureInCompletion K, (x : Ω) ∈ S.towerTopField → D1 x = D2 x)
    (h2 : ∀ (l : Fin S.trdeg) (x : algClosureInCompletion K), (x : Ω) = S.denseBlock l → D1 x = D2 x) : D1 = D2 := by
  haveI : CharZero k := hS.standard.1.1
  ext x
  let S0 : Set (algClosureInCompletion K) := {y | (y : Ω) ∈ S.towerTopField ∨ (y : Ω) ∈ Set.range S.denseBlock}
  have hS0 : ∀ s ∈ S0, (D1 - D2) s = 0 := by
    rintro s (hs | ⟨l, hl⟩)
    · rw [Derivation.sub_apply, h1 s hs, sub_self]
    · rw [Derivation.sub_apply, h2 l s hl.symm, sub_self]
  have hk : ∀ c : k, (D1 - D2) (algebraMap k (algClosureInCompletion K) c) = 0 := fun c => (D1 - D2).map_algebraMap c
  have hE0 := Algebra.derivation_eq_zero_of_mem_adjoin (D1 - D2) hk S0 hS0
  let E0 : IntermediateField k (algClosureInCompletion K) := IntermediateField.adjoin k S0
  haveI : CharZero E0 := charZero_of_injective_algebraMap (algebraMap k E0).injective

  have hxLz : (x : Ω) ∈ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := by
    have hLz : ((algClosureInCompletion K : IntermediateField k Ω) : Set Ω) = (relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) : Set Ω) :=
      congrArg _ (hL1.2.2.symm.trans (S.tower.L_snoc_J S.denseBlock F))
    have : (x : Ω) ∈ ((algClosureInCompletion K : IntermediateField k Ω) : Set Ω) := x.2
    rw [hLz] at this
    exact this
  have hA0 : IsAlgebraic (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)) (x : Ω) :=
    mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hxLz)
  have hmap : E0.map (algClosureInCompletion K).val = IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    ext y
    constructor
    · rintro ⟨y', hy', rfl⟩
      exact hy'
    · rintro (hy | ⟨l, rfl⟩)
      · exact ⟨⟨y, hLJ hy⟩, Or.inl hy, rfl⟩
      · exact ⟨⟨S.denseBlock l, hzK l⟩, Or.inr ⟨l, rfl⟩, rfl⟩
  rw [← hmap] at hA0
  obtain ⟨p, hp0, hpx⟩ := hA0
  let e := IntermediateField.equivMap E0 (algClosureInCompletion K).val
  have halg : IsAlgebraic E0 x := by
    refine ⟨p.map (e.symm : E0.map (algClosureInCompletion K).val →+* E0), (Polynomial.map_ne_zero_iff e.symm.injective).2 hp0, ?_⟩
    apply Subtype.val_injective
    rw [Polynomial.aeval_def, ZeroMemClass.coe_zero]
    have := Polynomial.hom_eval₂ (p.map (e.symm : E0.map (algClosureInCompletion K).val →+* E0)) (algebraMap E0 (algClosureInCompletion K))
      ((algClosureInCompletion K).val : algClosureInCompletion K →+* Ω) x
    refine this.trans ?_
    rw [Polynomial.eval₂_map]
    rw [Polynomial.aeval_def] at hpx
    have hring : (((algClosureInCompletion K).val : algClosureInCompletion K →+* Ω).comp (algebraMap E0 (algClosureInCompletion K))).comp
        (e.symm : E0.map (algClosureInCompletion K).val →+* E0) = algebraMap (E0.map (algClosureInCompletion K).val) Ω := by
      ext c
      show (((e.symm c : E0) : algClosureInCompletion K) : Ω) = (c : Ω)
      conv_rhs => rw [← e.apply_symm_apply c]
      rfl
    rw [hring]; exact hpx
  have := Algebra.derivation_eq_zero_of_isAlgebraic (D1 - D2) (fun c => hE0 _ c.2) halg
  rw [Derivation.sub_apply] at this
  exact sub_eq_zero.1 this

theorem exists_E_ne_zero_of_unbounded (S : DenseBlockData F) (hS : S.IsStandard) (hL1 : S.IsInfiniteBreadthBlock) (hL15 : MaxThickTowerDerivationStructure K F)
    (hLJ : S.towerTopField ≤ algClosureInCompletion K) (hzK : ∀ l, S.denseBlock l ∈ algClosureInCompletion K)
    (hunb : derivationOrderOn (algClosureInCompletion K) (fun a => S.derivationFn a) = ⊥) : ∃ l, S.derivationDefect l ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨hDD, hext⟩ := extendedDerivation_mem_boundedDerivations_and_eq_Df_of_le_Ka S hS hL15 hLJ
  have heq := derivation_eq_of_agree_towerTopField_and_z S hS hL1 hLJ hzK (derivationRestrictToField S.derivation le_rfl)
    (Derivation.compAlgebraMap (algClosureInCompletion K) S.extendedDerivation)
    (fun x hx => by
      show derivationToFun S.derivation x = S.extendedDerivation x
      exact (hext ⟨x, hx⟩).symm)
    (fun l x hx => by
      show derivationToFun S.derivation x = S.extendedDerivation x
      have := hall l
      unfold derivationDefect at this
      rw [hx]; exact sub_eq_zero.1 this)
  have hall' : ∀ x : algClosureInCompletion K, S.derivationFn x = S.extendedDerivation x := fun x => by
    have := congrArg (fun D : Derivation k (algClosureInCompletion K) Ω => D x) heq
    exact this
  have hbdd : ⊥ < derivationOrder S.extendedDerivation := ((hL15.2.2.2.2.2.1 S.extendedDerivation).1 hDD)
  have hle : derivationOrder S.extendedDerivation ≤ derivationOrderOn (algClosureInCompletion K) (fun a => S.derivationFn a) := by
    unfold derivationOrderOn
    refine le_iInf₂ fun h hh => ?_
    have hh' : (h : Ω) ≠ 0 := fun h0 => hh (Subtype.ext h0)
    show derivationOrder S.extendedDerivation ≤ addVal (S.derivationFn h) - addVal (h : Ω)
    rw [hall' h]
    unfold derivationOrder
    exact iInf₂_le (h : Ω) hh'
  rw [hunb] at hle
  exact absurd (lt_of_lt_of_le hbdd hle) (lt_irrefl _)

theorem exists_min_nu_E_mem_divisibleValueGroup (S : DenseBlockData F) (hD1 : ValueGroupAndRankBounds K F) (hne : ∃ l, S.derivationDefect l ≠ 0) :
    ∃ e : ℝ, e ∈ divisibleValueGroup K ∧ (e : EReal) = ⨅ l, addVal (S.derivationDefect l) ∧
      ∃ l0, S.derivationDefect l0 ≠ 0 ∧ addVal (S.derivationDefect l0) = e ∧ ∀ l, (e : EReal) ≤ addVal (S.derivationDefect l) := by
  obtain ⟨l1, hl1⟩ := hne
  obtain ⟨l0, -, hmin⟩ := Finset.univ.exists_min_image (fun l => addVal (S.derivationDefect l)) ⟨l1, Finset.mem_univ _⟩
  have hl0 : S.derivationDefect l0 ≠ 0 := by
    intro h0
    have := hmin l1 (Finset.mem_univ _)
    rw [h0, nu_zero, top_le_iff] at this
    by_contra hne
    exact EReal.coe_ne_top _ ((nu_eq_neg_log_norm hl1).symm.trans this)
  refine ⟨addValReal (S.derivationDefect l0), hD1.1 _ hl0, ?_, l0, hl0, nu_eq_neg_log_norm hl0, fun l => ?_⟩
  · rw [show ((addValReal (S.derivationDefect l0) : ℝ) : EReal) = addVal (S.derivationDefect l0) from (nu_eq_neg_log_norm hl0).symm]
    exact le_antisymm (le_iInf fun l => hmin l (Finset.mem_univ _)) (iInf_le _ l0)
  · rw [show ((addValReal (S.derivationDefect l0) : ℝ) : EReal) = addVal (S.derivationDefect l0) from (nu_eq_neg_log_norm hl0).symm]
    exact hmin l (Finset.mem_univ _)

end DenseBlockData

end Foliation.Curves.Local.NormalModule
