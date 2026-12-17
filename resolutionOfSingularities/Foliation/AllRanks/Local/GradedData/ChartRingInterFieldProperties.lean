import Foliation.AllRanks.Local.GradedData.ChartAlgebraicNormal
import Foliation.Curves.Local.Uniformization.IntegralClosureEssEtale
import Foliation.Algebra.LocalIndEtaleFaithfullyFlat
import Foliation.Algebra.EssentiallyEtaleNormal
import Foliation.Algebra.EssentiallyEtaleRegular
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.AllRanks.Local.GradedData

open IsLocalRing Foliation.Curves.LocalToGlobal Foliation.AllRanks.Local.GradedData Foliation.Algebra Foliation.Curves.Local.Uniformization

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] {R : Subalgebra k E} {Pm : Set E}
  [IsLocalRing R] (hPm : ∀ r : R, r ∈ maximalIdeal R ↔ (r : E) ∈ Pm)
include hPm

set_option maxHeartbeats 800000 in
theorem chartRingInterField_spec_of_localIndEtale (P : Subalgebra k E) [IsRegularLocalRing P] [IsIntegrallyClosed P] (hPR : P ≤ R)
    {N : ℕ} (z : Fin N → E) (hzP : ∀ j, z j ∈ P) (hzPm : ∀ j, z j ∈ Pm)
    (hPmax : ∀ x : P, (x : E) ∈ Pm → x ∈ Ideal.span {y : P | ∃ j, (y : E) = z j})
    (hPloc : ∀ x ∈ P, x ∉ Pm → x⁻¹ ∈ P)
    (hind : @LocalIndEtale P R _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra) [IsIntegrallyClosed R]
    (Kt : IntermediateField k E) (hPKt : ∀ x ∈ P, x ∈ Kt) (hKtalg : ∀ x ∈ Kt, IsAlgebraic P x)
    (hKtfg : ∃ s : Finset E, Kt = IntermediateField.adjoin k (s : Set E))
    (hfrac : ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) :
    chartRingInterField R Kt = localizationAt (polynomialIntegralClosure P Kt) {x | x ∈ Pm} ∧
    (∃ h : P ≤ chartRingInterField R Kt,
      @EssentiallyEtale P (chartRingInterField R Kt) _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
    IsRegularLocalRing (chartRingInterField R Kt) ∧
    (∀ j, z j ∈ chartRingInterField R Kt) ∧
    (∀ x : chartRingInterField R Kt, x ∈ Ideal.span {y : chartRingInterField R Kt | ∃ j, (y : E) = z j} ↔
      Foliation.Statement.CompleteModels.IsNonunitIn ((chartRingInterField R Kt : Subalgebra k E) : Set E) (x : E)) ∧
    (∀ x : R, x ∈ Ideal.span {y : R | ∃ s ∈ chartRingInterField R Kt, (y : E) = s ∧ s ∈ Pm} ↔ (x : E) ∈ Pm) ∧
    ∃ h : chartRingInterField R Kt ≤ R, @Module.FaithfullyFlat (chartRingInterField R Kt) R _ _
      (Subalgebra.inclusion h).toRingHom.toAlgebra.toModule := by
  classical

  have hinjP : Function.Injective (algebraMap P E) := Subtype.val_injective
  letI aKE : Algebra (FractionRing P) E := (IsFractionRing.lift hinjP).toAlgebra
  haveI tPKE : IsScalarTower P (FractionRing P) E :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinjP p).symm
  letI aQP : Algebra ℚ P := ((algebraMap k P).comp (algebraMap ℚ k)).toAlgebra

  let Kt' : IntermediateField (FractionRing P) E :=
    { carrier := Kt
      mul_mem' := fun ha hb => Kt.mul_mem ha hb
      add_mem' := fun ha hb => Kt.add_mem ha hb
      algebraMap_mem' := fun x => by
        obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P) x
        show IsFractionRing.lift hinjP (IsLocalization.mk' (FractionRing P) a s) ∈ Kt
        rw [IsFractionRing.lift_mk']
        exact Kt.div_mem (hPKt _ a.2) (hPKt _ (s : P).2)
      inv_mem' := fun x hx => Kt.inv_mem hx }
  have hmemKt' : ∀ x : E, x ∈ Kt' ↔ x ∈ Kt := fun _ => Iff.rfl
  obtain ⟨s, hs⟩ := hKtfg
  have hsKt : ∀ x ∈ s, x ∈ Kt := fun x hx => by rw [hs]; exact IntermediateField.subset_adjoin _ _ hx
  let M : IntermediateField k E :=
    { carrier := IntermediateField.adjoin (FractionRing P) (s : Set E)
      mul_mem' := fun ha hb => IntermediateField.mul_mem _ ha hb
      add_mem' := fun ha hb => IntermediateField.add_mem _ ha hb
      algebraMap_mem' := fun r => by
        have e : algebraMap k E r = algebraMap (FractionRing P) E (algebraMap P (FractionRing P) (algebraMap k P r)) := by
          rw [← IsScalarTower.algebraMap_apply]; rfl
        rw [e]; exact IntermediateField.algebraMap_mem _ _
      inv_mem' := fun x hx => IntermediateField.inv_mem _ hx }
  have hKtM : Kt' ≤ IntermediateField.adjoin (FractionRing P) (s : Set E) := by
    intro x hx
    have hx' : x ∈ Kt := hx
    rw [hs] at hx'
    have hle : IntermediateField.adjoin k (s : Set E) ≤ M :=
      IntermediateField.adjoin_le_iff.2 fun y hy => IntermediateField.subset_adjoin _ _ hy
    exact hle hx'
  haveI : FiniteDimensional (FractionRing P) (IntermediateField.adjoin (FractionRing P) (s : Set E)) :=
    IntermediateField.finiteDimensional_adjoin fun x hx =>
      ((IsFractionRing.isAlgebraic_iff P (FractionRing P) E).1 (hKtalg x (hsKt x hx))).isIntegral
  haveI : FiniteDimensional (FractionRing P) Kt' :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hKtM).toLinearMap
      (IntermediateField.inclusion hKtM).injective

  let RP : Subalgebra P E := { R.toSubsemiring with algebraMap_mem' := fun p => hPR p.2 }
  letI iPR : Algebra P R := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  let eR : RP ≃ₐ[P] R :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  haveI iRPl : IsLocalRing RP := IsLocalRing.of_surjective' (eR.symm : R →+* RP) eR.symm.surjective
  haveI iRPn : IsIntegrallyClosed RP := IsIntegrallyClosed.of_equiv eR.symm.toRingEquiv
  have hRPind : LocalIndEtale P RP := Foliation.AllRanks.Local.GradedData.localIndEtale_of_algEquiv hind eR.symm
  have hKR : ∀ x ∈ Kt', ∃ a ∈ RP, ∃ b ∈ RP, b ≠ 0 ∧ x * b = a := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, ha, b, hb, hb0, div_mul_cancel₀ a hb0⟩
  obtain ⟨hPtR, ⟨nn, -, -, hSset⟩, hEssS, -, -, hRegS, hmapP, hmapS, hFF⟩ :=
    essentiallyEtale_inter_of_localIndEtale_of_inertiaField (P := P) (K := FractionRing P) (L := E) RP hRPind Kt' hKR faithfullyFlatLocalIndEtaleOverEssentiallyEtale
      essentiallyEtaleOverNormalIsNormal essentiallyEtaleOverRegularIsRegular unramifiedOverNormalIsEssentiallyEtale unramifiedIffLeInertiaField

  have hSR : chartRingInterField R Kt ≤ R := inf_le_left
  have hSinv : ∀ x ∈ chartRingInterField R Kt, x ∉ Pm → x⁻¹ ∈ chartRingInterField R Kt :=
    fun x hx hxP => ⟨inv_mem_of_not_mem_Pm hPm hx.1 hxP, Kt.inv_mem hx.2⟩
  haveI iSl : IsLocalRing (chartRingInterField R Kt) := subalgebra_isLocalRing hPm hSR hSinv
  have hSmax := subalgebra_mem_maximalIdeal_iff hPm hSR hSinv
  have hPS : P ≤ chartRingInterField R Kt := fun x hx => ⟨hPR hx, hPKt x hx⟩
  letI iPS : Algebra P (chartRingInterField R Kt) := (Subalgebra.inclusion hPS).toRingHom.toAlgebra
  let eS : subalgebraInterField RP Kt' ≃ₐ[P] chartRingInterField R Kt :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hStilmax : ∀ y : subalgebraInterField RP Kt', y ∈ maximalIdeal (subalgebraInterField RP Kt') ↔ (y : E) ∈ Pm := by
    intro y
    rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff eS y, subalgebra_isUnit_iff_not_mem_Pm hPm hSR hSinv, not_not]
    rfl
  have hRPmax : ∀ y : RP, y ∈ maximalIdeal RP ↔ (y : E) ∈ Pm := by
    intro y
    rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff eR y, isUnit_iff_not_mem_Pm hPm, not_not]
    rfl
  have hPmaxP : ∀ p : P, p ∈ maximalIdeal P → (p : E) ∈ Pm := by
    intro p hp
    by_contra hpP
    rw [mem_maximalIdeal, mem_nonunits_iff] at hp
    apply hp
    exact isUnit_iff_exists_inv.2 ⟨⟨(p : E)⁻¹, hPloc p p.2 hpP⟩,
      Subtype.ext (mul_inv_cancel₀ (ne_zero_of_not_mem_Pm hPm hpP))⟩
  refine ⟨?_, ⟨hPS, essentiallyEtale_of_algEquiv hEssS eS⟩, IsRegularLocalRing.of_ringEquiv eS.toRingEquiv,
    fun j => ⟨hPR (hzP j), hPKt _ (hzP j)⟩, ?_, ?_, ?_⟩
  ·
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ (subalgebraInterField RP Kt' : Set E) := hx
      rw [hSset] at hx'
      obtain ⟨a, ha, b, hb, hbnn, hxb⟩ := hx'
      have hbR : b ∈ RP := hPtR hb
      have hbP : b ∉ Pm := fun hbP => hbnn ⟨hb, hbR, (hRPmax ⟨b, hbR⟩).2 hbP⟩
      have hb0 := ne_zero_of_not_mem_Pm hPm hbP
      rw [eq_div_of_mul_eq hb0 hxb]
      have ha' := mem_integralClosureIn.1 ha
      have hb' := mem_integralClosureIn.1 hb
      exact div_mem_localizationAt (S := polynomialIntegralClosure P Kt) ⟨ha'.2, ha'.1⟩ ⟨hb'.2, hb'.1⟩ hbP
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ha, b, hb, hbP, rfl⟩
      have hbP' : b ∉ Pm := hbP
      have hb0 := ne_zero_of_not_mem_Pm hPm hbP'
      have hbnn : b ∉ integralClosureInterMaximalIdeal RP Kt' := fun ⟨_, hbR, hmax⟩ => hbP' ((hRPmax ⟨b, hbR⟩).1 hmax)
      have : a / b ∈ (subalgebraInterField RP Kt' : Set E) := by
        rw [hSset]
        exact ⟨a, mem_integralClosureIn.2 ⟨ha.2, ha.1⟩, b, mem_integralClosureIn.2 ⟨hb.2, hb.1⟩, hbnn, div_mul_cancel₀ a hb0⟩
      exact this
  ·
    intro x
    have hnu : Foliation.Statement.CompleteModels.IsNonunitIn ((chartRingInterField R Kt : Subalgebra k E) : Set E) (x : E) ↔ (x : E) ∈ Pm := by
      constructor
      · rintro (h0 | hinv)
        · rw [h0]; exact zero_mem_Pm hPm
        · by_contra hxP
          exact hinv (hSinv _ x.2 hxP)
      · intro hxP
        by_cases h0 : (x : E) = 0
        · exact Or.inl h0
        · refine Or.inr fun hinv => ?_
          have hu : IsUnit x := isUnit_iff_exists_inv.2 ⟨⟨(x : E)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
          exact (subalgebra_isUnit_iff_not_mem_Pm hPm hSR hSinv x).1 hu hxP
    rw [hnu]
    constructor
    · intro hx
      have hle : Ideal.span {y : chartRingInterField R Kt | ∃ j, (y : E) = z j} ≤ maximalIdeal (chartRingInterField R Kt) := by
        refine Ideal.span_le.2 ?_
        rintro y ⟨j, hj⟩
        exact (hSmax y).2 (hj ▸ hzPm j)
      exact (hSmax x).1 (hle hx)
    · intro hxP
      have h1 : eS.symm x ∈ maximalIdeal (subalgebraInterField RP Kt') := (hStilmax _).2 hxP
      rw [← hmapP] at h1
      have hPle : maximalIdeal P ≤ Ideal.span {y : P | ∃ j, (y : E) = z j} := fun p hp => hPmax p (hPmaxP p hp)
      have h2 := Ideal.map_mono (f := algebraMap P (subalgebraInterField RP Kt')) hPle h1
      rw [Ideal.map_span] at h2
      have h3 : eS.symm x ∈ Ideal.span {y : subalgebraInterField RP Kt' | ∃ j, (y : E) = z j} := by
        refine Ideal.span_mono ?_ h2
        rintro _ ⟨p, ⟨j, hj⟩, rfl⟩
        exact ⟨j, hj⟩
      have h4 := Ideal.mem_map_of_mem (eS : subalgebraInterField RP Kt' →+* chartRingInterField R Kt) h3
      rw [Ideal.map_span] at h4
      have h5 : x = (eS : subalgebraInterField RP Kt' →+* chartRingInterField R Kt) (eS.symm x) := (eS.apply_symm_apply x).symm
      rw [h5]
      refine Ideal.span_mono ?_ h4
      rintro _ ⟨y, ⟨j, hj⟩, rfl⟩
      exact ⟨j, hj⟩
  ·
    intro x
    constructor
    · intro hx
      have hle : Ideal.span {y : R | ∃ s ∈ chartRingInterField R Kt, (y : E) = s ∧ s ∈ Pm} ≤ maximalIdeal R := by
        refine Ideal.span_le.2 ?_
        rintro y ⟨s, -, hys, hsP⟩
        exact (hPm y).2 (hys ▸ hsP)
      exact (hPm x).1 (hle hx)
    · intro hxP
      have h1 : eR.symm x ∈ maximalIdeal RP := (hRPmax _).2 hxP
      rw [← hmapS] at h1
      have h2 : (maximalIdeal (subalgebraInterField RP Kt')).map (algebraMap (subalgebraInterField RP Kt') RP) ≤
          Ideal.span {y : RP | ∃ s ∈ chartRingInterField R Kt, (y : E) = s ∧ s ∈ Pm} := by
        refine Ideal.map_le_iff_le_comap.2 fun y hy => ?_
        exact Ideal.subset_span ⟨(y : E), y.2, rfl, (hStilmax y).1 hy⟩
      have h4 := Ideal.mem_map_of_mem (eR : RP →+* R) (h2 h1)
      rw [Ideal.map_span] at h4
      have h5 : x = (eR : RP →+* R) (eR.symm x) := (eR.apply_symm_apply x).symm
      rw [h5]
      refine Ideal.span_mono ?_ h4
      rintro _ ⟨y, ⟨s, hs, hys, hsP⟩, rfl⟩
      exact ⟨s, hs, hys, hsP⟩
  ·
    refine ⟨hSR, ?_⟩
    letI iSR : Algebra (chartRingInterField R Kt) R := (Subalgebra.inclusion hSR).toRingHom.toAlgebra
    have hf : (algebraMap (subalgebraInterField RP Kt') RP).FaithfullyFlat := RingHom.faithfullyFlat_algebraMap_iff.2 hFF
    have hg : algebraMap (chartRingInterField R Kt) R =
        (eR : RP →+* R).comp ((algebraMap (subalgebraInterField RP Kt') RP).comp (eS.symm : chartRingInterField R Kt →+* subalgebraInterField RP Kt')) :=
      RingHom.ext fun _ => rfl
    have h1 : ((algebraMap (subalgebraInterField RP Kt') RP).comp (eS.symm : chartRingInterField R Kt →+* subalgebraInterField RP Kt')).FaithfullyFlat :=
      RingHom.FaithfullyFlat.stableUnderComposition _ _
        (RingHom.FaithfullyFlat.of_bijective eS.symm.bijective) hf
    have h2 : ((eR : RP →+* R).comp ((algebraMap (subalgebraInterField RP Kt') RP).comp
        (eS.symm : chartRingInterField R Kt →+* subalgebraInterField RP Kt'))).FaithfullyFlat :=
      RingHom.FaithfullyFlat.stableUnderComposition _ _ h1 (RingHom.FaithfullyFlat.of_bijective eR.bijective)
    rw [← hg] at h2
    exact RingHom.faithfullyFlat_algebraMap_iff.1 h2

end Foliation.AllRanks.Local.GradedData
