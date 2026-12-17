import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.MonomialGeneratorFamily
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SncGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K]

theorem ringKrullDim_quotient_span_eq {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {t c : ℕ} (xR : Fin t → R)
    (yR : Fin c → R) (hspan : Ideal.span (Set.range (Sum.elim xR yR)) = maximalIdeal R)
    (hdim : ringKrullDim R = ((t + c : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ Ideal.span (Set.range xR)) = (c : WithBot ℕ∞) := by
  set I := Ideal.span (Set.range xR)
  have hf : ∀ i, Sum.elim xR yR i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hIm : I ≤ maximalIdeal R := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hf (Sum.inl i)
  have hIt : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h ▸ hIm))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  apply le_antisymm
  · have hm1 : maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
      rw [← IsLocalRing.maximalIdeal_comap (Ideal.Quotient.mk I),
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
    have hmC : maximalIdeal (R ⧸ I) =
        Ideal.span (Set.range (fun j => Ideal.Quotient.mk I (yR j))) := by
      rw [hm1, ← hspan, Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i | j, rfl⟩, rfl⟩
        · have : Ideal.Quotient.mk I (xR i) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
          simp only [Sum.elim_inl, this, SetLike.mem_coe]
          exact Ideal.zero_mem _
        · exact Ideal.subset_span ⟨j, rfl⟩
      · rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact Ideal.subset_span ⟨_, ⟨Sum.inr j, rfl⟩, rfl⟩
    have hle : (maximalIdeal (R ⧸ I)).spanFinrank ≤ c := by
      rw [hmC]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
    exact (ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)).trans (by exact_mod_cast hle)
  · classical
    apply Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.natCast_le_of_add_le_add_right c t
    have hj : ((Finset.univ.image xR : Finset R) : Set R) ⊆ Ring.jacobson R := by
      rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
      obtain ⟨i, rfl⟩ := hz
      exact hf (Sum.inl i)
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image xR) hj
    rw [show ((Finset.univ.image xR : Finset R) : Set R) = Set.range xR by simp] at this
    rw [← hdim]
    refine this.trans ?_
    gcongr
    exact_mod_cast (Finset.card_image_le.trans (by simp))

theorem isSncAt_of_span_eq_nonUnitsIn {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsChartPoint R) {t c : ℕ} (x : Fin t → K) (y : Fin c → K)
    (hxR : ∀ i, x i ∈ R) (hyR : ∀ j, y j ∈ R) (hx0 : ∀ i, x i ≠ 0)
    (hmax : nonUnitsIn R = spanIn R (Set.range x ∪ Set.range y))
    (hdim : ringKrullDim R = ((t + c : ℕ) : WithBot ℕ∞))
    (hrad : radicalIn R (π R) = radicalIn R {∏ i, x i}) : IsSncAt π R := by
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isLocalRing_of_isChartPoint hpt
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isNoetherianRing_of_isChartPoint hpt
  have hspan := span_generatorFamily_eq_maximalIdeal x y hxR hyR hmax
  have hf : ∀ i, generatorFamily x y hxR hyR i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hdim' : ringKrullDim R = ((Fintype.card (Fin t ⊕ Fin c) : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; simp
  have hreg := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isRegularLocalRing_of_span_eq_maximalIdeal _ hspan hdim'
  have hli := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.linearIndependent_toCotangent_of_span_eq_maximalIdeal _ hf hspan hdim'
  let xR : Fin t → R := fun i => ⟨x i, hxR i⟩
  have hxx : (fun i => ((xR i : R) : K)) = x := rfl
  have hprime : ∀ i, (Ideal.span {xR i}).IsPrime := by
    intro i
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.isPrime_span_image _ hf hli hreg {Sum.inl i}
    rwa [Set.image_singleton] at this
  have hxR0 : ∀ i, xR i ≠ 0 := fun i h => hx0 i (congrArg Subtype.val h)
  have hndvd : ∀ i j, i ≠ j → ¬ xR i ∣ xR j := by
    intro i j hij hd
    have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal.notMem_span_image_of_notMem _ hf hli (S := {Sum.inl i}) (i := Sum.inl j)
      (by simp [Ne.symm hij])
    apply this
    rw [Set.image_singleton]
    exact Ideal.mem_span_singleton.2 hd
  have hxp : ∀ i, Prime (xR i) := fun i => (Ideal.span_singleton_prime (hxR0 i)).1 (hprime i)
  have hmemQ : ∀ a ∈ nonnegOrthant t, ((∏ i, unitsOfNeZero x hx0 i ^ a i : Kˣ) : K) ∈ R := fun a ha => by
    rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 a ha]
    exact monomial_mem hxR _
  have hspanx : Ideal.span (Set.range (Sum.elim xR (fun j => (⟨y j, hyR j⟩ : R)))) =
      maximalIdeal R := hspan
  refine ⟨⟨t, c, unitsOfNeZero x hx0, nonnegOrthant t, y, nonnegOrthant_fg t, mem_nonnegOrthant_of_nsmul_mem t, closure_nonnegOrthant_eq_top t, hmemQ, hyR, ?_, ?_, hdim,
    ?_, ?_, ?_⟩, fun a => Iff.rfl⟩
  · rw [spanIn_monomials_union_eq_spanIn x y hxR hx0]
    exact hmax
  · rw [nonUnitMonomialIdeal_eq_span x hxR hx0]
    exact ringKrullDim_quotient_span_eq xR _ hspanx hdim
  · intro m hm hm0 hπ
    let mR : R := ⟨m, hm⟩
    have hmR0 : mR ≠ 0 := fun h => hm0 (congrArg Subtype.val h)
    have hprod : (∏ i, x i) ∈ radicalIn R (π R) := by
      rw [hrad]
      exact ⟨Subalgebra.prod_mem _ fun i _ => hxR i, 1, by
        rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hprod
    have h2 : (∏ i, x i) ^ n ∈ radicalIn R {(mR : K)} := spanIn_subset_radicalIn_singleton mR hπ hn
    have e3 : (∏ i, x i) ^ n = (((∏ i, xR i) ^ n : R) : K) := by simp [xR]
    rw [e3] at h2
    have h4 : (∏ i, xR i) ∈ (Ideal.span {mR}).radical :=
      Ideal.mem_radical_of_pow_mem ((mem_radicalIn_singleton_iff mR _).1 h2)
    obtain ⟨b, u, hu, hmb⟩ := exists_isUnit_mul_monomial_of_prod_mem_radical xR hprime hxR0 mR hmR0 h4
    refine ⟨fun i => (b i : ℤ), fun i => by positivity, (u : K),
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff u).2 hu, ?_⟩
    rw [coe_prod_unitsOfNeZero_natCast_zpow x hx0 b, ← hxx, ← coe_monomial]
    have := congrArg Subtype.val hmb
    simpa using this
  · intro a ha b hb u hu hab
    rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 a ha, coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 b hb] at hab
    let uR : R := ⟨u, hu.1⟩
    have hab' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial xR (fun i => (a i).toNat) = uR * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial xR (fun i => (b i).toNat) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, coe_monomial, coe_monomial, hxx]
      exact hab
    have h := eq_of_monomial_eq_unit_mul xR hxp hndvd _ _ uR ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff uR).1 hu) hab'
    funext i
    have h1 : (a i).toNat = (b i).toNat := congr_fun h i
    have h2 := ha i
    have h3 := hb i
    omega
  · refine ⟨fun _ => 1, fun i => zero_le_one, fun a ha => ⟨∑ i, (a i).toNat, fun i => ?_⟩, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
      have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
        Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h2 := Int.toNat_of_nonneg (ha i)
      omega
    · rw [hrad, coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 _ (fun i => zero_le_one)]
      simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SncGenerators
