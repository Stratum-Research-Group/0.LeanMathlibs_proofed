import Foliation.AllRanks.Local.Assembly.DerivedFactsNormalised
import Foliation.AllRanks.Local.Slicing.StronglyGoodIffEssEtaleHolds

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

section Facts

variable [CharZero k] {n ρ : ℕ} {D : UniformizationData k Ω E}

theorem O_le_K_of_isValidWithoutGoodOrDensity (hV : D.IsValidWithoutGoodOrDensity n ρ) : D.localRing ≤ D.K.toSubalgebra :=
  fun x hx => mem_of_mem_localizationAt_of_subset D.K D.A D.supportPrime hV.A_subset_K x hx

theorem O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity (hV : D.IsValidWithoutGoodOrDensity n ρ) : D.localRing ≤ D.boundaryNormalization := by
  intro z hz
  refine ⟨isIntegral_algebraMap (R := D.localRing) (A := E) (x := ⟨z, hz⟩), ?_⟩
  show z ∈ (IntermediateField.adjoin D.K (Set.range D.n)).restrictScalars k
  rw [IntermediateField.mem_restrictScalars]
  exact (IntermediateField.adjoin D.K (Set.range D.n)).algebraMap_mem (⟨z, O_le_K_of_isValidWithoutGoodOrDensity hV hz⟩ : D.K)

theorem O_noetherian_integrallyClosed_essFiniteType (hV : D.IsValidWithoutGoodOrDensity n ρ) :
    IsNoetherianRing D.localRing ∧ IsIntegrallyClosed D.localRing ∧ Algebra.EssFiniteType k D.localRing := by
  have hq := hV.supportPrime_isPrime
  letI : Algebra D.A (localizationAt D.A D.supportPrime) := (Subalgebra.inclusion (le_localizationAt D.A D.supportPrime hq)).toRingHom.toAlgebra
  haveI := isLocalization_localizationAt D.A D.supportPrime hq
  haveI : IsScalarTower k D.A (localizationAt D.A D.supportPrime) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k D.A := (Subalgebra.fg_iff_finiteType _).1 hV.A_fg
  haveI : Algebra.EssFiniteType D.A (localizationAt D.A D.supportPrime) :=
    Algebra.EssFiniteType.of_isLocalization _ D.supportPrime.primeCompl
  exact ⟨isNoetherianRing_localizationAt D.A D.supportPrime hq hV.A_fg, isIntegrallyClosed_localizationAt D.A D.supportPrime hq hV.A_isIntegrallyClosed,
    Algebra.EssFiniteType.comp k D.A (localizationAt D.A D.supportPrime)⟩

theorem boundaryNormalization_moduleFinite (hV : D.IsValidWithoutGoodOrDensity n ρ) :
    @Module.Finite D.localRing D.boundaryNormalization _ _ (Subalgebra.inclusion (O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV)).toRingHom.toAlgebra.toModule := by
  classical
  obtain ⟨hnoeth, hic, -⟩ := O_noetherian_integrallyClosed_essFiniteType hV
  have hOK : D.localRing ≤ D.K.toSubalgebra := O_le_K_of_isValidWithoutGoodOrDensity hV
  let K := D.K
  letI algOK : Algebra D.localRing K := (Subalgebra.inclusion hOK).toRingHom.toAlgebra
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : FaithfulSMul D.localRing K :=
    (faithfulSMul_iff_algebraMap_injective D.localRing K).2 (Subalgebra.inclusion_injective hOK)
  have hAO : ∀ a : D.A, (a : E) ∈ D.localRing := fun a => mem_localizationAt_of_mem D.A hV.supportPrime_isPrime a
  haveI : IsFractionRing D.localRing K := by
    refine IsFractionRing.of_field D.localRing K fun z => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hV.K_eq_fractions z z.2
    refine ⟨⟨a, hAO ⟨a, ha⟩⟩, ⟨b, hAO ⟨b, hb⟩⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  obtain ⟨hm, hG, hn, -⟩ := hV.isWeakKummerData
  set s : Set E := Set.range D.n with hs
  let L := IntermediateField.adjoin K s
  have hsint : ∀ x ∈ s, IsIntegral K x := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Polynomial.X ^ D.rootOrder - Polynomial.C (⟨D.G i, hOK (hG i)⟩ : K),
      Polynomial.monic_X_pow_sub_C _ (Nat.pos_iff_ne_zero.1 hm), ?_⟩
    simp [Polynomial.eval₂_sub, hn i]
  haveI : Finite s := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hsint
  letI algOL : Algebra D.localRing L := ((algebraMap K L).comp (algebraMap D.localRing K)).toAlgebra
  haveI : IsScalarTower D.localRing K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI algOs : Algebra D.localRing D.boundaryNormalization := (Subalgebra.inclusion (O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV)).toRingHom.toAlgebra
  have hOsL : ∀ x ∈ D.boundaryNormalization, x ∈ L := fun x hx => hx.2
  letI algsL : Algebra D.boundaryNormalization L :=
    { smul := fun a b => ⟨(a : E), hOsL _ a.2⟩ * b
      algebraMap := { toFun := fun a => ⟨(a : E), hOsL _ a.2⟩
                      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  haveI : IsScalarTower D.localRing D.boundaryNormalization L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jL : L →ₐ[D.localRing] E :=
    { (IntermediateField.val L).toRingHom with commutes' := fun _ => rfl }
  haveI : IsIntegralClosure D.boundaryNormalization D.localRing L := by
    refine ⟨by intro a b h; exact Subtype.ext (congrArg (fun z : L => (z : E)) h), fun {x} => ?_⟩
    constructor
    · intro hx
      have hxE : IsIntegral D.localRing (x : E) := hx.map jL
      have hmem : (x : E) ∈ D.boundaryNormalization := ⟨hxE, x.2⟩
      exact ⟨⟨x, hmem⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact (isIntegral_algHom_iff jL (fun a b h => Subtype.ext h)).1 y.2.1
  exact IsIntegralClosure.finite D.localRing K L D.boundaryNormalization

theorem boundaryNormalization_essFiniteType (hV : D.IsValidWithoutGoodOrDensity n ρ) : Algebra.EssFiniteType k D.boundaryNormalization := by
  letI : Algebra D.localRing D.boundaryNormalization := (Subalgebra.inclusion (O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV)).toRingHom.toAlgebra
  haveI := boundaryNormalization_moduleFinite hV
  haveI := (O_noetherian_integrallyClosed_essFiniteType hV).2.2
  haveI : IsScalarTower k D.localRing D.boundaryNormalization := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.EssFiniteType.comp k D.localRing D.boundaryNormalization

theorem boundaryNormalization_le_Onor : D.boundaryNormalization ≤ Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder := by
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h2 : x ∈ IntermediateField.adjoin D.K (Set.range D.n) := hx.2
  have hle : IntermediateField.adjoin D.K (Set.range D.n) ≤
      IntermediateField.adjoin D.K (Set.range D.n ∪ {z : E | z ^ D.rootOrder = 1}) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  exact hle h2

theorem maximalIdeal_boundaryNormalization_le_maximal_Onor [IsLocalRing D.boundaryNormalization] (hV : D.IsValidWithoutGoodOrDensity n ρ) (M : Ideal (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder))
    (hM : M.IsMaximal) (x : D.boundaryNormalization) (hx : x ∈ maximalIdeal D.boundaryNormalization) :
    (⟨(x : E), boundaryNormalization_le_Onor x.2⟩ : Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) ∈ M := by
  letI i1 : Algebra D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) := (Subalgebra.inclusion boundaryNormalization_le_Onor).toRingHom.toAlgebra
  letI i2 : Algebra D.localRing (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) :=
    (Subalgebra.inclusion (le_trans (O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV) boundaryNormalization_le_Onor)).toRingHom.toAlgebra
  letI i3 : Algebra D.localRing D.boundaryNormalization := (Subalgebra.inclusion (O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV)).toRingHom.toAlgebra
  haveI : IsScalarTower D.localRing D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jP : Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder →ₐ[D.localRing] E := { (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder).val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) := by
    refine ⟨fun z => ?_⟩
    have hzO : IsIntegral D.localRing z := (isIntegral_algHom_iff jP (fun a b h => Subtype.ext h)).1 z.2.1
    exact hzO.tower_top
  haveI := hM
  have hmax : (M.comap (algebraMap D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder))).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
  have heq : M.comap (algebraMap D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)) = maximalIdeal D.boundaryNormalization :=
    IsLocalRing.eq_maximalIdeal hmax
  have h1 : algebraMap D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) x ∈ M := Ideal.mem_comap.1 (by rw [heq]; exact hx)
  have e : (⟨(x : E), boundaryNormalization_le_Onor x.2⟩ : Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) = algebraMap D.boundaryNormalization (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) x :=
    Subtype.ext rfl
  rw [e]; exact h1

theorem isLocalHom_boundaryNormalization_to_localizationAt_Onor [IsLocalRing D.boundaryNormalization] (hV : D.IsValidWithoutGoodOrDensity n ρ) (M : Ideal (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)) (hM : M.IsMaximal)
    (hle : D.boundaryNormalization ≤ localizationAt (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M) : IsLocalHom (Subalgebra.inclusion hle) := by
  refine ⟨fun x hx => ?_⟩
  by_contra hnu
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hx
  have hyE : (x : E) * (y : E) = 1 := congrArg Subtype.val hy
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M hM.isPrime (y : E)).1 y.2
  have hxM := maximalIdeal_boundaryNormalization_le_maximal_Onor hV M hM x ((mem_maximalIdeal x).2 hnu)
  have hb0 : (b : E) ≠ 0 := by
    intro h
    apply hb
    have : b = 0 := Subtype.ext h
    rw [this]; exact M.zero_mem
  have hbE : (b : E) = (x : E) * (a : E) := by
    rw [hab] at hyE
    field_simp at hyE
    rw [← hyE]
  have hbP : b = (⟨(x : E), boundaryNormalization_le_Onor x.2⟩ : Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) * a := Subtype.ext hbE
  apply hb
  rw [hbP]
  exact M.mul_mem_right a hxM

end Facts

theorem boundaryNormalizationIsRegularOfValid_holds : Statement.BoundaryNormalizationIsRegularOfValid.{u} := by
  intro k Ω E _ _ _ _ _ _ _ D n ρ hC
  have hV := hC.toIsValidWithoutGoodOrDensity
  obtain ⟨⟨hreg, nb, hnb, e, nl, hnl, hspan, hdim⟩, M, hM, hle, hEt⟩ := regularSystemOfParameters_of_isValidWithoutGoodOrDensity hV
  haveI := hreg
  haveI := hV.isAlgebraic
  obtain ⟨hreg', -⟩ := hV.isWeakKummerData.2.2.2 M hM
  have hfrac : ∀ x ∈ D.K, ∃ a ∈ D.boundaryNormalization, ∃ b ∈ D.boundaryNormalization, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hV.K_eq_fractions x hx
    have hAO : ∀ a : D.A, (a : E) ∈ D.localRing := fun a => mem_localizationAt_of_mem D.A hV.supportPrime_isPrime a
    exact ⟨a, O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV (hAO ⟨a, ha⟩), b, O_le_boundaryNormalization_of_isValidWithoutGoodOrDensity hV (hAO ⟨b, hb⟩), hb0, rfl⟩
  have hGG := (isFreeStronglyGoodEssEtaleInvariant (k := k) E D.K D.F D.boundaryNormalization (localizationAt (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder) M) hle
    inferInstance hfrac (boundaryNormalization_essFiniteType hV) hreg hreg' (isLocalHom_boundaryNormalization_to_localizationAt_Onor hV M hM hle) hEt D.numBoundary nb).2
  obtain ⟨nb', hnb', hGG'⟩ := hC.isFreeStronglyGoodAfterKummer M hM
  have hx : (fun i => Subalgebra.inclusion hle (nb i)) = nb' := funext fun i => Subtype.ext (by
    show (nb i : E) = _
    rw [hnb i, hnb' i])
  refine ⟨hreg, nb, hnb, ⟨e, nl, hspan, by rw [Fintype.card_fin]; exact hdim⟩, hGG (hx ▸ hGG'), e, nl, hnl,
    hspan, hdim⟩

end Foliation.AllRanks.Local.Assembly
