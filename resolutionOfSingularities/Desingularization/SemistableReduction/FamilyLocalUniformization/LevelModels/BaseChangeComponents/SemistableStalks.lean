import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.RegularityFromLogCoordinates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.NormalizedBlowupOfCoherentIdeal
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K)

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField M x) :=
  M.bij.1.comp (Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_injective x)

noncomputable def stalkImage (x : S) : Subalgebra k K :=
  { (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField M x).range with algebraMap_mem' := fun c => M.kin x c }

theorem stalkSubalgebra_eq_stalkImage (x : S) : M.stalkSubalgebra x = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkImage M x := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField.stalkSubalgebra]
  have h : (Set.range fun a : S.presheaf.stalk x => M.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField x).hom a)) = (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkImage M x : Set K) := by
    ext y
    simp [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkImage, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField]
  rw [h, Algebra.adjoin_eq]

noncomputable def stalkEquivStalkSubalgebra (x : S) : S.presheaf.stalk x ≃+* M.stalkSubalgebra x :=
  (RingEquiv.ofBijective ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField M x).codRestrict (M.stalkSubalgebra x) (fun a => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkSubalgebra_eq_stalkImage]; exact ⟨a, rfl⟩))
    ⟨fun a b h => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField_injective M x (congrArg Subtype.val h), fun ⟨y, hy⟩ => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkSubalgebra_eq_stalkImage] at hy
      obtain ⟨a, rfl⟩ := hy
      exact ⟨a, rfl⟩⟩)

theorem coe_stalkEquivStalkSubalgebra_apply (x : S) (a : S.presheaf.stalk x) :
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkEquivStalkSubalgebra M x a : M.stalkSubalgebra x) : K) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField M x a := rfl

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra

theorem strictlySemistableOfSemistableStalks : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StrictlySemistableOfSemistableStalks.{u} := by
  intro k _ _ O' _ _ _ W _ pW Ks _ _ MW ϖs 𝒲 hex hV hmem hSS w
  obtain ⟨ϖ', hirr', hfn⟩ := hex
  have hloc : IsLocalRing (MW.stalkSubalgebra w) := Desingularization.SemistableReduction.SchemeModels.RegularParameters.isLocalRing_of_mem hV (hmem w)
  obtain ⟨hreg, m, z, I, e, hspan, hdim, hprod, hne⟩ :=
    _root_.Desingularization.SemistableReduction.SemistableCharts.StalkSubalgebra.isRegularLocalRing_and_exists_monomial_of_isSemistableAt ϖs (MW.stalkSubalgebra w) (Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hV (hmem w)) (hSS w)
  let ρ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkEquivStalkSubalgebra MW w
  have hregS : IsRegularLocalRing (W.presheaf.stalk w) := IsRegularLocalRing.of_ringEquiv ρ.symm
  refine ⟨hregS, fun ϖ hϖ => ?_⟩
  let ε : Γ(Spec (CommRingCat.of O'), ⊤) ≃+* O' :=
    (Scheme.ΓSpecIso (CommRingCat.of O')).commRingCatIsoToRingEquiv
  let T : O' →+* (Spec (CommRingCat.of O')).presheaf.stalk (pW w) :=
    ((Spec (CommRingCat.of O')).presheaf.germ ⊤ (pW w) trivial).hom.comp ε.symm.toRingHom
  have hsurj : ∃ a s : O', IsUnit (T s) ∧ ϖ * T s = T a := by
    let _ : Algebra Γ(Spec (CommRingCat.of O'), ⊤)
        ((Spec (CommRingCat.of O')).presheaf.stalk ((⟨pW w, trivial⟩ : (⊤ : (Spec (CommRingCat.of O')).Opens)) : Spec (CommRingCat.of O'))) :=
      TopCat.Presheaf.algebra_section_stalk (Spec (CommRingCat.of O')).presheaf (⟨pW w, trivial⟩ : (⊤ : (Spec (CommRingCat.of O')).Opens))
    have hl : IsLocalization.AtPrime
        ((Spec (CommRingCat.of O')).presheaf.stalk ((⟨pW w, trivial⟩ : (⊤ : (Spec (CommRingCat.of O')).Opens)) : Spec (CommRingCat.of O')))
        ((isAffineOpen_top (Spec (CommRingCat.of O'))).primeIdealOf ⟨pW w, trivial⟩).asIdeal :=
      (isAffineOpen_top (Spec (CommRingCat.of O'))).isLocalization_stalk ⟨pW w, trivial⟩
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj
      ((isAffineOpen_top (Spec (CommRingCat.of O'))).primeIdealOf ⟨pW w, trivial⟩).asIdeal.primeCompl ϖ
    have hu := IsLocalization.map_units
      ((Spec (CommRingCat.of O')).presheaf.stalk ((⟨pW w, trivial⟩ : (⊤ : (Spec (CommRingCat.of O')).Opens)) : Spec (CommRingCat.of O'))) s
    have hT : ∀ b : Γ(Spec (CommRingCat.of O'), ⊤), T (ε b) =
        ((Spec (CommRingCat.of O')).presheaf.germ ⊤ (pW w) trivial).hom b := fun b => by
      show ((Spec (CommRingCat.of O')).presheaf.germ ⊤ (pW w) trivial).hom (ε.symm (ε b)) = _
      rw [ε.symm_apply_apply]
    refine ⟨ε a, ε s.1, ?_, ?_⟩
    · rw [hT]; exact hu
    · rw [hT, hT]; exact h
  obtain ⟨a, s, hs, has⟩ := hsurj
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at has
    exact hϖ.ne_zero ((hs.mul_left_eq_zero).1 has)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha0 hirr'
  have h1 : Associated ϖ (T ϖ' ^ n) := by
    have h2 : Associated (T a) (T ϖ' ^ n) := by rw [← map_pow]; exact hn.map T
    have h3 : Associated ϖ (T a) := by rw [← has]; exact associated_mul_unit_right ϖ _ hs
    exact h3.trans h2
  have hirrn : Irreducible (T ϖ' ^ n) := h1.irreducible hϖ
  have hn1 : n = 1 := by
    rcases n with _ | _ | n
    · exact absurd (by rw [pow_zero]; exact isUnit_one) hirrn.not_isUnit
    · rfl
    · exfalso
      have hx : IsUnit (T ϖ') := by
        rcases hirrn.isUnit_or_isUnit (pow_succ (T ϖ') (n + 1)) with h | h
        · exact (isUnit_pow_iff (Nat.succ_ne_zero n)).1 h
        · exact h
      exact hirrn.not_isUnit (hx.pow _)
  subst hn1
  rw [pow_one] at h1 hirrn
  obtain ⟨c, hc⟩ := h1
  have hkey : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField MW w ((pW.stalkMap w).hom (T ϖ')) = ϖs := by
    rw [← hfn]
    have e2 : (pW.stalkMap w).hom (((Spec (CommRingCat.of O')).presheaf.germ ⊤ (pW w) trivial).hom (ε.symm ϖ')) =
        (W.presheaf.germ (pW ⁻¹ᵁ ⊤) w trivial).hom ((pW.app ⊤).hom (ε.symm ϖ')) :=
      Scheme.Hom.germ_stalkMap_apply pW ⊤ w trivial (ε.symm ϖ')
    have e3 := Desingularization.SemistableReduction.SchemeModels.AffineCharts.stalkToFunctionField_germ (S := W) w (pW ⁻¹ᵁ ⊤) trivial ((pW.app ⊤).hom (ε.symm ϖ'))
    show MW.φ ((Desingularization.SemistableReduction.SchemeModels.stalkToFunctionField w).hom ((pW.stalkMap w).hom
      (((Spec (CommRingCat.of O')).presheaf.germ ⊤ (pW w) trivial).hom (ε.symm ϖ')))) = _
    rw [e2, e3]
    rfl
  have h5 : (pW.stalkMap w).hom (T ϖ') = ρ.symm ((e : MW.stalkSubalgebra w) * ∏ i ∈ I, z i) := by
    apply ρ.injective
    rw [ρ.apply_symm_apply]
    apply Subtype.ext
    show Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.StalkSubalgebra.stalkToField MW w ((pW.stalkMap w).hom (T ϖ')) = ((e : MW.stalkSubalgebra w) : Ks) * ((∏ i ∈ I, z i : MW.stalkSubalgebra w) : Ks)
    rw [hkey, hprod]
  have hIne : I.Nonempty := by
    rcases hne with h | hU
    · exact h
    · exfalso
      have hu1 : IsUnit (⟨ϖs, hU.1⟩ : MW.stalkSubalgebra w) :=
        IsUnit.of_mul_eq_one ⟨ϖs⁻¹, hU.2.2⟩ (Subtype.ext (mul_inv_cancel₀ hU.2.1))
      have hu2 : ρ ((pW.stalkMap w).hom (T ϖ')) = ⟨ϖs, hU.1⟩ := Subtype.ext hkey
      have hu3 : IsUnit ((pW.stalkMap w).hom (T ϖ')) := by
        rw [← hu2] at hu1
        exact (MulEquiv.isUnit_map ρ).1 hu1
      exact hirrn.not_isUnit (isUnit_of_map_unit (pW.stalkMap w).hom _ hu3)
  have hc2 : (IsLocalRing.maximalIdeal (W.presheaf.stalk w)).comap (ρ.symm : MW.stalkSubalgebra w →+* W.presheaf.stalk w) =
      IsLocalRing.maximalIdeal (MW.stalkSubalgebra w) :=
    have := Ideal.comap_isMaximal_of_surjective (ρ.symm : MW.stalkSubalgebra w →+* W.presheaf.stalk w) ρ.symm.surjective
      (K := IsLocalRing.maximalIdeal (W.presheaf.stalk w))
    IsLocalRing.eq_maximalIdeal this
  let cS : (W.presheaf.stalk w)ˣ := Units.map (pW.stalkMap w).hom.toMonoidHom c
  let eS : (W.presheaf.stalk w)ˣ := Units.map ρ.symm.toRingHom.toMonoidHom e
  have hcS : (cS : W.presheaf.stalk w) = (pW.stalkMap w).hom (c : _) := rfl
  have heS : (eS : W.presheaf.stalk w) = ρ.symm (e : MW.stalkSubalgebra w) := rfl
  refine ⟨m, fun i => ρ.symm (z i), I, eS * cS⁻¹, hIne, ?_, ?_, ?_⟩
  · rw [← Ideal.map_comap_of_surjective (ρ.symm : MW.stalkSubalgebra w →+* W.presheaf.stalk w) ρ.symm.surjective
      (IsLocalRing.maximalIdeal (W.presheaf.stalk w)), hc2, ← hspan, Ideal.map_span, ← Set.range_comp]
    rfl
  · rw [← hdim]; exact ringKrullDim_eq_of_ringEquiv ρ
  · have h6 : (pW.stalkMap w).hom ϖ * (cS : W.presheaf.stalk w) =
        (eS : W.presheaf.stalk w) * ∏ i ∈ I, ρ.symm (z i) := by
      rw [hcS, heS, ← map_mul, hc, h5, map_mul, map_prod]
    rw [← Units.mul_inv_cancel_right ((pW.stalkMap w).hom ϖ) cS, h6, Units.val_mul]
    ring

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
