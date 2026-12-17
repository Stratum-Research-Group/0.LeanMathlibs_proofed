import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueFieldRetract
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularRingResidueFieldCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

open CategoryTheory IsLocalRing Pointwise

namespace SerreRegularityCriterion

lemma spanFinrank_le_quotient_add_one {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : R) (hxm : x ∈ maximalIdeal R) [IsLocalRing (R ⧸ Ideal.span {x})] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
  classical
  obtain ⟨T, hTc, hTs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (R ⧸ Ideal.span {x})))
  let lift : R ⧸ Ideal.span {x} → R := fun t => (Ideal.Quotient.mk_surjective t).choose
  have hlift : ∀ t, Ideal.Quotient.mk (Ideal.span {x}) (lift t) = t := fun t =>
    (Ideal.Quotient.mk_surjective t).choose_spec
  let U : Finset R := insert x (T.image lift)
  have hUm : maximalIdeal R ≤ Ideal.span (U : Set R) := by
    intro z hz
    have hzS : Ideal.Quotient.mk (Ideal.span {x}) z ∈ maximalIdeal (R ⧸ Ideal.span {x}) :=
      mk_mem_maximalIdeal x hxm hz
    have hmap : Ideal.map (Ideal.Quotient.mk (Ideal.span {x}))
        (Ideal.span ((T.image lift : Finset R) : Set R)) =
        maximalIdeal (R ⧸ Ideal.span {x}) := by
      rw [Ideal.map_span, ← hTs, Finset.coe_image, Set.image_image]
      simp only [hlift, Set.image_id']
    rw [← hmap] at hzS
    obtain ⟨w, hw, hwz⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hzS
    have hd : z - w ∈ Ideal.span {x} := by
      rw [← Ideal.Quotient.eq]; exact hwz.symm
    have hzw : z = w + (z - w) := by ring
    rw [hzw]
    refine Ideal.add_mem _ ?_ ?_
    · exact Ideal.span_mono (by simp [U]) hw
    · exact Ideal.span_mono (by simp [U]) hd
  have hUeq : Ideal.span (U : Set R) = maximalIdeal R := by
    refine le_antisymm ?_ hUm
    rw [Ideal.span_le]
    intro y hy
    simp only [U, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image] at hy
    rcases hy with rfl | ⟨t, ht, rfl⟩
    · exact hxm
    · apply mem_maximalIdeal_of_mk_mem_maximalIdeal x
      rw [hlift, ← hTs]
      exact Submodule.subset_span ht
  calc (maximalIdeal R).spanFinrank = (Ideal.span (U : Set R)).spanFinrank := by rw [hUeq]
    _ ≤ (U : Set R).ncard := Submodule.spanFinrank_span_le_ncard_of_finite U.finite_toSet
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ (T.image lift).card + 1 := Finset.card_insert_le _ _
    _ ≤ T.card + 1 := by have := Finset.card_image_le (s := T) (f := lift); omega
    _ = _ := by rw [hTc]

theorem isRegularLocalRing_of_spanFinrank_le : ∀ (e : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    (maximalIdeal R).spanFinrank ≤ e → ∀ n : ℕ,
      HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) n → IsRegularLocalRing R := by
  intro e
  induction e with
  | zero =>
    intro R _ _ _ he n _
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have h0 : (maximalIdeal R).spanFinrank = 0 := by omega
    rw [h0]
    exact_mod_cast ringKrullDim_nonneg_of_nontrivial
  | succ e ih =>
    intro R _ _ _ he n h
    have hfin : ∀ (hb : maximalIdeal R = ⊥), IsRegularLocalRing R := by
      intro hb
      apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
      rw [hb, Submodule.spanFinrank_bot]
      exact_mod_cast ringKrullDim_nonneg_of_nontrivial
    by_cases hsq : maximalIdeal R ≤ maximalIdeal R ^ 2
    · exact hfin (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.maximalIdeal_eq_bot_of_le_sq R hsq)
    by_cases hdep : ∃ s : R, s ≠ 0 ∧ ∀ y ∈ maximalIdeal R, s * y = 0
    · obtain ⟨s, hs0, hsm⟩ := hdep
      have hfree : Module.Free R (ResidueField R) :=
        free_of_hasProjectiveDimensionLT_of_socle s hs0 hsm n (ResidueField R) h
      exfalso
      apply hsq
      have hb : maximalIdeal R = ⊥ := by
        let b := Module.Free.chooseBasis R (ResidueField R)
        have : Nontrivial (ResidueField R) := (ResidueField.field R).toNontrivial
        obtain ⟨i⟩ := b.index_nonempty
        rw [eq_bot_iff]
        intro y hy
        have h0 : y • b i = 0 := by
          rw [Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
            (residue_eq_zero_iff y).mpr hy, zero_mul]
        have := congrArg (fun z => b.repr z i) h0
        simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
        rw [this]; exact Submodule.zero_mem _
      rw [hb]; exact bot_le
    push Not at hdep
    have hdepth : ∀ s : R, (∀ y ∈ maximalIdeal R, s * y = 0) → s = 0 := by
      intro s hs
      by_contra h0
      obtain ⟨y, hy, hy0⟩ := hdep s h0
      exact hy0 (hs y hy)
    obtain ⟨x, hxm, hx2, hxR⟩ := exists_isSMulRegular_mem_maximalIdeal_notMem_sq hsq hdepth
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isLocalRing_quotient_span_singleton hxm
    have hexm : Function.Exact (maximalIdeal R).subtype (Algebra.linearMap R (ResidueField R)) := by
      intro z
      simp only [Algebra.linearMap_apply]
      rw [IsLocalRing.ResidueField.algebraMap_eq, residue_eq_zero_iff]
      constructor
      · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
      · rintro ⟨w, rfl⟩; exact w.2
    have hSEm := ProjectiveDimensionOfRegular.shortExact_of_exact (maximalIdeal R).subtype
      (Algebra.linearMap R (ResidueField R)) (maximalIdeal R).injective_subtype
      (IsLocalRing.residue_surjective) hexm
    have hR1 : HasProjectiveDimensionLT (ModuleCat.of R R) (n + 1) := by
      have : Projective (ModuleCat.of R R) := ProjectiveDimensionOfRegular.projective_moduleCat_of_projective _
      exact hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)
    have hk2 : HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) (n + 1 + 1) :=
      hasProjectiveDimensionLT_of_ge _ n (n + 1 + 1) (by omega)
    have hm : HasProjectiveDimensionLT (ModuleCat.of R (maximalIdeal R)) (n + 1) :=
      hSEm.hasProjectiveDimensionLT_X₁ (n + 1) hR1 hk2
    have hmreg : IsSMulRegular (maximalIdeal R) x := by
      intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simp only [Submodule.coe_smul, smul_eq_mul] at this
      exact hxR this
    have hQ := hasProjectiveDimensionLT_quotSMulTop x hxR (n + 1) (maximalIdeal R) hmreg hm
    obtain ⟨ret⟩ := nonempty_retract_residueField_quotSMulTop_maximalIdeal x hxm hx2
    have hkS : HasProjectiveDimensionLT
        (ModuleCat.of (R ⧸ Ideal.span {x}) (ResidueField (R ⧸ Ideal.span {x}))) (n + 1) :=
      ret.hasProjectiveDimensionLT (n + 1)
    have hSe : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ e := by
      have h1 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_maximalIdeal_quotient_succ_le R
        hxm hx2
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1
      omega
    have hSreg : IsRegularLocalRing (R ⧸ Ideal.span {x}) := ih _ hSe (n + 1) hkS
    have hxnz : x ∈ nonZeroDivisors R := by
      rw [mem_nonZeroDivisors_iff_left]
      intro z hz
      exact hxR (show x • z = x • 0 by rw [smul_eq_mul, hz, smul_zero])
    have hdim := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxnz
    have hreg := hSreg.spanFinrank_maximalIdeal
    have hle := spanFinrank_le_quotient_add_one x hxm
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    calc (((maximalIdeal R).spanFinrank : ℕ) : WithBot ℕ∞)
        ≤ (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
          exact_mod_cast hle
      _ = ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by push_cast; rw [hreg]
      _ ≤ ringKrullDim R := hdim

end SerreRegularityCriterion

theorem isRegularLocalRing_of_hasProjectiveDimensionLT (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) n) : IsRegularLocalRing R :=
  SerreRegularityCriterion.isRegularLocalRing_of_spanFinrank_le _ R le_rfl n h

theorem isRegularRing_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsRegularRing R :=
  isRegularRing_of_residueField_criterion (fun A _ _ _ n h => isRegularLocalRing_of_hasProjectiveDimensionLT A n h) R

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
