import Foliation.AllRanks.Local.Assembly.GoodnessUnderAutomorphisms
import Foliation.AllRanks.Local.Assembly.ListsEnlargementAtCentre
import Foliation.AllRanks.Local.Slicing.KummerSubfieldSetup
import Foliation.AllRanks.Local.LieAlgebroid.FoliationLogDerivationBracket

universe u

namespace Foliation.AllRanks.Local.Assembly

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem logFoliationOn_comp_equiv (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {ι ι' : Type*} (x : ι → O) (e : ι' ≃ ι) : logFoliationOn K F O (x ∘ e) = logFoliationOn K F O x := by
  unfold logFoliationOn
  congr 1
  ext V
  show (∀ i, V (x (e i)) ∈ Ideal.span {x (e i)}) ↔ ∀ i, V (x i) ∈ Ideal.span {x i}
  exact ⟨fun h i => by simpa using h (e.symm i), fun h i => h (e i)⟩

theorem isFreeStronglyGoodAt_comp_equiv_iff (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E)
    {ι ι' : Type*} (x : ι → O) (e : ι' ≃ ι) : IsFreeStronglyGoodAt K F O (x ∘ e) ↔ IsFreeStronglyGoodAt K F O x := by
  unfold IsFreeStronglyGoodAt; rw [logFoliationOn_comp_equiv]

theorem toE_localNoetherianNormal_of_isPoint (K : IntermediateField k E) (y : Subalgebra k K) (hy : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint y) :
    IsLocalRing (Statement.mapToExtension K y) ∧ IsNoetherianRing (Statement.mapToExtension K y) ∧ IsIntegrallyClosed (Statement.mapToExtension K y) ∧
      Algebra.EssFiniteType k (Statement.mapToExtension K y) ∧ ∀ x ∈ K, ∃ a ∈ Statement.mapToExtension K y, ∃ b ∈ Statement.mapToExtension K y, b ≠ 0 ∧ x = a / b := by
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨hloc, -, hfr, hno, -, hic, hft⟩ := hB.pt hy
  haveI : IsLocalRing y := hB.loc_iff.1 hloc
  let e : y ≃ₐ[k] Statement.mapToExtension K y := Subalgebra.equivMapOfInjective y (IntermediateField.val K) Subtype.val_injective
  haveI := hno
  haveI := hic
  refine ⟨IsLocalRing.of_surjective' (e : y →+* Statement.mapToExtension K y) e.surjective, isNoetherianRing_of_ringEquiv y e.toRingEquiv,
    IsIntegrallyClosed.of_equiv e.toRingEquiv, (Algebra.EssFiniteType.iff_of_algEquiv e).1 hft, ?_⟩
  intro x hx
  obtain ⟨a, ha, b, hb, hb0, he⟩ := hfr ⟨x, hx⟩
  refine ⟨a, Subalgebra.mem_map.2 ⟨a, ha, rfl⟩, b, Subalgebra.mem_map.2 ⟨b, hb, rfl⟩,
    fun h => hb0 (Subtype.ext h), ?_⟩
  have := congrArg Subtype.val he
  simpa using this

theorem rootsOfUnity_set_finite {m : ℕ} (hm : 0 < m) : ({z : E | z ^ m = 1} : Set E).Finite := by
  classical
  refine (Polynomial.nthRoots m (1 : E)).toFinset.finite_toSet.subset fun z hz => ?_
  simp only [Set.mem_setOf_eq] at hz
  simp [Polynomial.mem_nthRoots hm, hz]

variable [CharZero k]

theorem onor_moduleFinite (K : IntermediateField k E) (O : Subalgebra k E) (hOK : O ≤ K.toSubalgebra)
    [IsNoetherianRing O] [IsIntegrallyClosed O] (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b)
    {r : ℕ} (n : Fin r → E) (m : ℕ) (hm : 0 < m) (hn : ∀ i, IsIntegral K (n i)) (hle : O ≤ kummerNormalization K O n m) :
    @Module.Finite O (kummerNormalization K O n m) _ _ (Subalgebra.inclusion hle).toRingHom.toAlgebra.toModule := by
  classical
  letI algOK : Algebra O K := (Subalgebra.inclusion hOK).toRingHom.toAlgebra
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : FaithfulSMul O K :=
    (faithfulSMul_iff_algebraMap_injective O K).2 (Subalgebra.inclusion_injective hOK)
  haveI : IsFractionRing O K := by
    refine IsFractionRing.of_field O K fun z => ?_
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hfrac z z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [he, IntermediateField.coe_div]; rfl
  set s : Set E := Set.range n ∪ {z : E | z ^ m = 1} with hs
  let L := IntermediateField.adjoin K s
  have hsint : ∀ x ∈ s, IsIntegral K x := by
    rintro x (⟨i, rfl⟩ | hx)
    · exact hn i
    · refine ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.monic_X_pow_sub_C _ hm.ne', ?_⟩
      simp only [Set.mem_setOf_eq] at hx
      simp [Polynomial.eval₂_sub, hx]
  haveI : Finite s := ((Set.finite_range _).union (rootsOfUnity_set_finite hm)).to_subtype
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hsint
  letI algOL : Algebra O L := ((algebraMap K L).comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI algOs : Algebra O (kummerNormalization K O n m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have hOsL : ∀ x ∈ kummerNormalization K O n m, x ∈ L := fun x hx => hx.2
  letI algsL : Algebra (kummerNormalization K O n m) L :=
    { smul := fun a b => ⟨(a : E), hOsL _ a.2⟩ * b
      algebraMap := { toFun := fun a => ⟨(a : E), hOsL _ a.2⟩
                      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
      commutes' := fun _ _ => mul_comm _ _
      smul_def' := fun _ _ => rfl }
  haveI : IsScalarTower O (kummerNormalization K O n m) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jL : L →ₐ[O] E :=
    { (IntermediateField.val L).toRingHom with commutes' := fun _ => rfl }
  haveI : IsIntegralClosure (kummerNormalization K O n m) O L := by
    refine ⟨by intro a b h; exact Subtype.ext (congrArg (fun z : L => (z : E)) h), fun {x} => ?_⟩
    constructor
    · intro hx
      have hxE : IsIntegral O (x : E) := hx.map jL
      have hmem : (x : E) ∈ kummerNormalization K O n m := ⟨hxE, x.2⟩
      exact ⟨⟨x, hmem⟩, Subtype.ext rfl⟩
    · rintro ⟨y, rfl⟩
      exact (isIntegral_algHom_iff jL (fun a b h => Subtype.ext h)).1 y.2.1
  exact IsIntegralClosure.finite O K L (kummerNormalization K O n m)

theorem locAt_onor_essFiniteType (K : IntermediateField k E) (O : Subalgebra k E) (hOK : O ≤ K.toSubalgebra)
    [IsNoetherianRing O] [IsIntegrallyClosed O] (hft : Algebra.EssFiniteType k O)
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b)
    {r : ℕ} (n : Fin r → E) (m : ℕ) (hm : 0 < m) (hn : ∀ i, IsIntegral K (n i)) (hle : O ≤ kummerNormalization K O n m)
    (M : Ideal (kummerNormalization K O n m)) (hM : M.IsPrime) : Algebra.EssFiniteType k (localizationAt (kummerNormalization K O n m) M) := by
  letI algOs : Algebra O (kummerNormalization K O n m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  haveI := onor_moduleFinite K O hOK hfrac n m hm hn hle
  haveI := hft
  haveI : IsScalarTower k O (kummerNormalization K O n m) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType k (kummerNormalization K O n m) := Algebra.EssFiniteType.comp k O (kummerNormalization K O n m)
  letI : Algebra (kummerNormalization K O n m) (localizationAt (kummerNormalization K O n m) M) :=
    (Subalgebra.inclusion (Slicing.le_localizationAt (kummerNormalization K O n m) M hM)).toRingHom.toAlgebra
  haveI := Slicing.isLocalization_localizationAt (kummerNormalization K O n m) M hM
  haveI : IsScalarTower k (kummerNormalization K O n m) (localizationAt (kummerNormalization K O n m) M) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.EssFiniteType (kummerNormalization K O n m) (localizationAt (kummerNormalization K O n m) M) :=
    Algebra.EssFiniteType.of_isLocalization _ M.primeCompl
  exact Algebra.EssFiniteType.comp k (kummerNormalization K O n m) (localizationAt (kummerNormalization K O n m) M)

theorem locAt_onor_conjugate_of_maximal (K : IntermediateField k E) [IsAlgClosed E] [Algebra.IsAlgebraic K E] (O : Subalgebra k E)
    (hOK : ∀ x ∈ O, x ∈ K) [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) {r m : ℕ} (hm : 0 < m) {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (G n : Fin r → E) (hG : ∀ i, G i ∈ O) (hn : ∀ i, n i ^ m = G i)
    (M₀ M : Ideal (kummerNormalization K O n m)) (hM₀ : M₀.IsMaximal) (hM : M.IsMaximal) :
    ∃ τ : E ≃ₐ[K] E, ∀ z, z ∈ localizationAt (kummerNormalization K O n m) M ↔ τ.symm z ∈ localizationAt (kummerNormalization K O n m) M₀ := by
  classical
  open Slicing in
  have hS := Slicing.setup_kummerField K O hOK hfrac hm hζ G n hG hn
  obtain ⟨hGal, hFin⟩ := GradedData.isGalois_of_kummerRootData hS
  have hint := GradedData.mem_of_isIntegral_of_kummerRootData hS
  obtain ⟨hloc, -, -, -, -, -, -, -, -, hOtset⟩ := hS
  haveI := hloc
  haveI := hGal
  haveI := hFin
  set L := Slicing.kummerField K n m
  set Ot := Slicing.kummerNormalization K O n m
  set y := Slicing.baseSubalgebra K O
  have hOt' : (Ot : Set L) = Curves.GlobalStep.integralClosureSet (L := L) y := hOtset
  have hmemOt : ∀ x : L, x ∈ Ot ↔ x ∈ Curves.GlobalStep.integralClosureSet (L := L) y := fun x =>
    Curves.GlobalStep.mem_integralClosureSubalgebra_iff y _ hOt'
  let j : L →+* E := algebraMap L E
  have hOP : ∀ z, z ∈ Ot ↔ j z ∈ Statement.RationalCharts.kummerNormalization K O n m := fun _ => Iff.rfl
  have hsurj : ∀ p ∈ Statement.RationalCharts.kummerNormalization K O n m, ∃ z, j z = p := fun p hp => ⟨⟨p, hp.2⟩, rfl⟩
  set ψ := Curves.LocalToGlobal.equivOfEmbedding j Ot (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj
  haveI h0 : (M₀.comap ψ).IsMaximal := Ideal.comap_isMaximal_of_equiv ψ
  haveI h1 : (M.comap ψ).IsMaximal := Ideal.comap_isMaximal_of_equiv ψ
  obtain ⟨σ, hσ⟩ := Curves.GlobalStep.exists_galois_conj_maximalIdeal_integralClosure y Ot hOt' hint (M₀.comap ψ) (M.comap ψ)
  have hO : ∀ x, x ∈ Ot ↔ (σ.restrictScalars k).symm x ∈ Ot := fun x => by
    constructor
    · intro hx
      exact (hmemOt _).2 (Curves.GlobalStep.algEquiv_mem_integralClosureSet y σ.symm ((hmemOt x).1 hx))
    · intro hx
      have := (hmemOt _).2 (Curves.GlobalStep.algEquiv_mem_integralClosureSet y σ ((hmemOt _).1 hx))
      rwa [show σ ((σ.restrictScalars k).symm x) = x from σ.apply_symm_apply x] at this
  have hL := Curves.GlobalStep.localizationAt_transport_mem_iff (σ.restrictScalars k) hO hσ
  haveI : IsAlgClosure K E := ⟨inferInstance, inferInstance⟩
  let τ : E ≃ₐ[K] E := σ.liftNormal E
  have hτ : ∀ w : L, τ (j w) = j (σ w) := fun w => AlgEquiv.liftNormal_commutes σ E w
  have hτ' : ∀ w : L, τ.symm (j w) = j (σ.symm w) := fun w => by
    rw [AlgEquiv.symm_apply_eq, hτ, AlgEquiv.apply_symm_apply]
  have tr := Slicing.mem_localizationAt_transport_iff j Ot (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj
  have su := Slicing.localizationAt_transport_surjective j Ot (Statement.RationalCharts.kummerNormalization K O n m) hOP hsurj
  refine ⟨τ, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨zL, rfl⟩ := su M z hz
    have h2 := (hL zL).1 ((tr M zL).2 hz)
    rw [hτ']
    exact (tr M₀ _).1 h2
  · obtain ⟨wL, hw⟩ := su M₀ _ hz
    have hwM := (tr M₀ wL).2 (by rw [hw]; exact hz)
    have h3 : σ wL ∈ Desingularization.LogRegularModels.localizationAt Ot (M.comap ψ) := by
      apply (hL (σ wL)).2
      show σ.symm (σ wL) ∈ _
      rwa [AlgEquiv.symm_apply_apply]
    have := (tr M (σ wL)).1 h3
    rwa [← hτ, hw, AlgEquiv.apply_symm_apply] at this

end Foliation.AllRanks.Local.Assembly
