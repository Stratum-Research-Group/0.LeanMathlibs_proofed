import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeEtaleCondition
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SimpleEtaleTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SimpleEtaleTransferSupplement
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.LocalizationAtUniquePrimeIsEtale
open Polynomial IsLocalRing

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.exists_localization_ringEquiv_of_denominators {A B : Type u} [CommRing A] [CommRing B] [IsDomain B] (φ : A →+* B)
    (hφ : Function.Injective φ) (q : Ideal B) [q.IsPrime] (P : Ideal A) [P.IsPrime]
    (hPq : P = q.comap φ) (hden : ∀ b : B, ∃ u : A, φ u ∉ q ∧ ∃ c : A, φ c = φ u * b) :
    ∃ e : Localization.AtPrime P ≃+* Localization.AtPrime q,
      ∀ x : A, e (algebraMap A _ x) = algebraMap B _ (φ x) := by
  let _ : Algebra A (Localization.AtPrime q) := ((algebraMap B _).comp φ).toAlgebra
  have hinj : Function.Injective (algebraMap B (Localization.AtPrime q)) :=
    IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors
  have hmap : ∀ x : A, algebraMap A (Localization.AtPrime q) x = algebraMap B _ (φ x) :=
    fun _ => rfl
  have hmemP : ∀ x : A, x ∈ P ↔ φ x ∈ q := fun x => by rw [hPq]; rfl
  have : IsLocalization P.primeCompl (Localization.AtPrime q) := by
    refine { map_units := ?_, surj := ?_, exists_of_eq := ?_ }
    · rintro ⟨y, hy⟩
      rw [hmap]
      exact IsLocalization.map_units (Localization.AtPrime q)
        (⟨φ y, fun h => hy ((hmemP y).mpr h)⟩ : q.primeCompl)
    · intro z
      obtain ⟨⟨b, t, ht⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      obtain ⟨u, hu, c, hc⟩ := hden b
      obtain ⟨u', hu', c', hc'⟩ := hden t
      have hs : c' * u ∈ P.primeCompl := by
        intro h0
        have h : c' * u ∈ P := h0
        rw [hmemP, map_mul, hc'] at h
        rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
        · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
          · exact hu' h
          · exact ht h
        · exact hu h
      refine ⟨(c * u', ⟨c' * u, hs⟩), ?_⟩
      simp only [hmap, map_mul, hc, hc']
      have hspec := IsLocalization.mk'_spec (Localization.AtPrime q) b ⟨t, ht⟩
      simp only at hspec
      linear_combination (algebraMap B (Localization.AtPrime q) (φ u') *
        algebraMap B (Localization.AtPrime q) (φ u)) * hspec
    · intro x y hxy
      refine ⟨1, ?_⟩
      simp only [hmap] at hxy
      rw [hφ (hinj hxy)]
  refine ⟨(IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime q)).toRingEquiv, fun x => ?_⟩
  exact (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
    (Localization.AtPrime q)).commutes x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.formallyUnramified_localization_of_derivative_not_mem {O : Type u} [CommRing O] (f : O[X]) (P : Ideal (O[X] ⧸ Ideal.span {f})) [P.IsPrime]
    (hP : Ideal.Quotient.mk _ (derivative f) ∉ P) :
    Algebra.FormallyUnramified O (Localization.AtPrime P) := by
  set A := O[X] ⧸ Ideal.span {f}
  set Lc := Localization.AtPrime P
  let D := KaehlerDifferential.D O Lc
  set x : Lc := algebraMap A Lc (Ideal.Quotient.mk _ X)
  have hpoly : ∀ g : O[X], algebraMap A Lc (Ideal.Quotient.mk _ g) = aeval x g := by
    intro g
    induction g using Polynomial.induction_on with
    | C a => simp [x]; rfl
    | add p r hp hr => simp [RingHom.map_add, hp, hr]
    | monomial n a _ => simp [x]; rfl
  have hfx : aeval x f = 0 := by
    rw [← hpoly, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f), map_zero]
  have hunit : IsUnit (aeval x (derivative f)) := by
    rw [← hpoly]
    exact IsLocalization.map_units Lc (⟨_, hP⟩ : P.primeCompl)
  have hDx : D x = 0 := by
    have h := congrArg D hfx
    rw [Derivation.map_aeval, map_zero] at h
    exact (hunit.smul_eq_zero).mp h
  have hA : ∀ a : A, D (algebraMap A Lc a) = 0 := by
    intro a
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hpoly, Derivation.map_aeval, hDx, smul_zero]
  have hall : ∀ y : Lc, D y = 0 := by
    intro y
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    have hs : IsUnit (algebraMap A Lc s) := IsLocalization.map_units Lc s
    have h := congrArg D (IsLocalization.mk'_spec Lc a s)
    rw [Derivation.leibniz, hA, hA, smul_zero, zero_add] at h
    show D (IsLocalization.mk' Lc a s) = 0
    exact (hs.smul_eq_zero).mp h
  refine ⟨⟨fun m n => ?_⟩⟩
  have htop := KaehlerDifferential.span_range_derivation O Lc
  have hsub : ∀ z : Ω[Lc⁄O], z = 0 := by
    intro z
    have hz : z ∈ Submodule.span Lc (Set.range D) := by rw [htop]; trivial
    induction hz using Submodule.span_induction with
    | mem w hw => obtain ⟨y, rfl⟩ := hw; exact hall y
    | zero => rfl
    | add a b _ _ ha hb => rw [ha, hb, add_zero]
    | smul c a _ ha => rw [ha, smul_zero]
  rw [hsub m, hsub n]

end

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.unique_prime_over_etale (hOS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.{u}) (hSE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalizationIsFlatUnramified.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.{u} := by
  intro O B K L C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ VC q _ hfib hq h1 h2 hemb
  obtain ⟨S', hfin, r, hrS, hrq, hrb⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.exists_finite_subalgebra_of_unique_prime_over (O := O) q (fun q' hq' he => hfib q' hq' (he.trans hq))
  have : FaithfulSMul O S' := (faithfulSMul_iff_algebraMap_injective O S').mpr (by
    intro x y hxy
    apply FaithfulSMul.algebraMap_injective O B
    exact congrArg Subtype.val hxy)
  have hSL : ∀ s : S', algebraMap S' L s = algebraMap B L s.1 := fun _ => rfl
  have : IsScalarTower O S' L := IsScalarTower.of_algebraMap_eq (R := O) (S := S') (A := L)
    (fun x => by rw [hSL, IsScalarTower.algebraMap_apply O B L]; rfl)
  have hr0 : algebraMap B L r ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective B L)]
    rintro rfl
    exact hrq q.zero_mem
  have : FaithfulSMul S' L := (faithfulSMul_iff_algebraMap_injective S' L).mpr (by
    intro x y hxy
    rw [hSL, hSL] at hxy
    exact Subtype.ext (IsFractionRing.injective B L hxy))
  have : IsFractionRing S' L := IsFractionRing.of_field (R := S') (K := L) (fun z => by
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    have hy0 : algebraMap B L y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    obtain ⟨n, hn⟩ := hrb x
    obtain ⟨m, hm⟩ := hrb y
    refine ⟨⟨r ^ n * x, hn⟩ * ⟨r, hrS⟩ ^ m, ⟨r ^ m * y, hm⟩ * ⟨r, hrS⟩ ^ n, ?_⟩
    rw [map_mul, map_mul, map_pow, map_pow, hSL, hSL, hSL]
    simp only [map_mul, map_pow]
    field_simp)
  have hval : (S'.val.toRingHom).comp (algebraMap O S') = algebraMap O B :=
    RingHom.ext fun _ => rfl
  let qq : Ideal S' := q.comap S'.val.toRingHom
  have hqqc : qq.comap (algebraMap O S') = IsLocalRing.maximalIdeal O := by
    simp only [qq]
    rw [Ideal.comap_comap, hval]
    exact hq
  have hmax : qq.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under qq (by
      change (qq.comap (algebraMap O S')).IsMaximal
      rw [hqqc]
      infer_instance)
  have hψ : ∀ σ : L →ₐ[K] C, (∀ b ∈ qq, VC.valuation (σ (algebraMap S' L b)) < 1) →
      (∀ b : B, σ (algebraMap B L b) ∈ VC) ∧
        (∀ b ∈ q, VC.valuation (σ (algebraMap B L b)) < 1) := by
    intro σ hσ
    let ψ' : S' →+* C := (σ : L →+* C).comp (algebraMap S' L)
    have hcomp : ψ'.comp (algebraMap O S') = (algebraMap K C).comp (algebraMap O K) := by
      ext x
      show σ (algebraMap S' L (algebraMap O S' x)) = _
      rw [← IsScalarTower.algebraMap_apply O S' L, IsScalarTower.algebraMap_apply O K L,
        AlgHom.commutes]
      rfl
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.mem_valuationSubring_and_valuation_lt_one_of_pow_mul_mem VC ((σ : L →+* C).comp (algebraMap B L)) S' q hmax ?_ ?_
      r hrS hrq hrb
    · intro s hs
      obtain ⟨p, hp, hps⟩ := Algebra.IsIntegral.isIntegral (R := O) (⟨s, hs⟩ : S')
      have h0 := congrArg ψ' hps
      rw [Polynomial.hom_eval₂, map_zero, hcomp] at h0
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.mem_of_monic_eval₂_eq_zero VC ((algebraMap K C).comp (algebraMap O K)) (fun x => h1 x) p hp _ h0
    · intro s hs hsq
      exact hσ ⟨s, hs⟩ hsq
  obtain ⟨a, f, haq, hmon, hfa, hdiv, hres, hder, hgen⟩ :=
    hOS O S' K L C VC qq hmax h1 h2 (fun σ₁ σ₂ hσ₁ hσ₂ =>
      hemb σ₁ σ₂ (hψ σ₁ hσ₁).1 (hψ σ₁ hσ₁).2 (hψ σ₂ hσ₂).1 (hψ σ₂ hσ₂).2)
  have hfaB : aeval (a : B) f = 0 := by
    rw [← Polynomial.aeval_subalgebra_coe, hfa]; rfl
  have hdivB : ∀ g : O[X], aeval (a : B) g = 0 → f ∣ g := by
    intro g hg
    apply hdiv
    apply Subtype.ext
    rw [Polynomial.aeval_subalgebra_coe]
    exact hg
  have hdeg : 1 ≤ f.natDegree := by
    by_contra h
    have hf1 : f = 1 := (Polynomial.Monic.natDegree_eq_zero hmon).mp (by omega)
    rw [hf1, map_one] at hfa
    exact one_ne_zero hfa
  obtain ⟨hP, hl, hflat, hmaxO', hbij, hnoeth⟩ := hSE O f hmon hdeg hres
  let _ := hP
  let _ := hl
  have hgen' : ∀ s : S', ∃ n : ℕ, ∃ g : O[X],
      aeval (a : B) g = (aeval (a : B) (derivative f)) ^ n * s := by
    intro s
    obtain ⟨n, hn⟩ := hgen s
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hn
    obtain ⟨g, hg⟩ := hn
    refine ⟨n, g, ?_⟩
    calc aeval (a : B) g = ((aeval a g : S') : B) := (Polynomial.aeval_subalgebra_coe g S' a).symm
      _ = _ := by
        have hg' : aeval a g = _ := hg
        rw [hg', Subalgebra.coe_mul, Subalgebra.coe_pow, Polynomial.aeval_subalgebra_coe]
  have hE : aeval (a : B) (derivative f) ∉ q := by
    intro h
    apply hder
    show ((aeval a (derivative f) : S') : B) ∈ q
    rw [Polynomial.aeval_subalgebra_coe]
    exact h
  have hden : ∀ b : B, ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval (a : B) f hfaB u ∉ q ∧
      ∃ c, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval (a : B) f hfaB c = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval (a : B) f hfaB u * b := by
    intro b
    obtain ⟨m, hm⟩ := hrb b
    obtain ⟨n1, g1, hg1⟩ := hgen' ⟨_, hm⟩
    obtain ⟨n2, g2, hg2⟩ := hgen' ⟨r, hrS⟩
    refine ⟨Ideal.Quotient.mk _ (derivative f) ^ n1 * Ideal.Quotient.mk _ g2 ^ m, ?_,
      Ideal.Quotient.mk _ (derivative f) ^ (n2 * m) * Ideal.Quotient.mk _ g1, ?_⟩
    · rw [map_mul, map_pow, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk, hg2]
      intro h
      rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
      · exact hE (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h)
      · have h' := Ideal.IsPrime.mem_of_pow_mem inferInstance _ h
        rcases Ideal.IsPrime.mem_or_mem inferInstance h' with h'' | h''
        · exact hE (Ideal.IsPrime.mem_of_pow_mem inferInstance _ h'')
        · exact hrq h''
    · simp only [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk, hg1, hg2]
      ring
  have hPq : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f = q.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval (a : B) f hfaB) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.comap_quotientSpanAeval (a : B) f hfaB q hq haq).symm
  obtain ⟨e, he⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.exists_localization_ringEquiv_of_denominators (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval (a : B) f hfaB) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_injective (a : B) f hfaB hdivB) q (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f) hPq hden
  have hcomm : ∀ x : O, e (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) x) =
      algebraMap O (Localization.AtPrime q) x := by
    intro x
    have h0 : algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) x =
        algebraMap (O[X] ⧸ Ideal.span {f}) _ (Ideal.Quotient.mk _ (Polynomial.C x)) := by
      rw [IsScalarTower.algebraMap_apply O (O[X] ⧸ Ideal.span {f})
        (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))]; rfl
    rw [h0, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk, aeval_C, ← IsScalarTower.algebraMap_apply]
  let E : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f) ≃ₐ[O] Localization.AtPrime q :=
    AlgEquiv.ofRingEquiv (f := e) hcomm
  have hder' : Ideal.Quotient.mk _ (derivative f) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f := by
    rw [hPq, Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UniquePrimeOver.quotientSpanAeval_mk]; exact hE
  have hunr := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.formallyUnramified_localization_of_derivative_not_mem f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f) hder'
  have hcompe : algebraMap O (Localization.AtPrime q) =
      (e : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f) →+* Localization.AtPrime q).comp
        (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) := RingHom.ext fun x => (hcomm x).symm
  have hmapmax : ∀ z : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f),
      z ∈ maximalIdeal (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) ↔
        e z ∈ maximalIdeal (Localization.AtPrime q) := by
    intro z
    simp only [mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hz hu; exact hz (by simpa using hu.map e.symm)
    · intro hz hu; exact hz (hu.map e)
  have hmapE : Ideal.map (e : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f) →+* Localization.AtPrime q)
      (maximalIdeal (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) =
      maximalIdeal (Localization.AtPrime q) := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      exact (hmapmax z).mp hz
    · intro y hy
      have : y = e (e.symm y) := (e.apply_symm_apply y).symm
      rw [this]
      exact Ideal.mem_map_of_mem _ ((hmapmax _).mpr (by rwa [← this]))
  refine ⟨⟨fun x hx => ?_⟩, Module.Flat.of_linearEquiv E.symm.toLinearEquiv,
    Algebra.FormallyUnramified.of_equiv E, ?_, ?_⟩
  · rw [← hcomm] at hx
    have hx' := hx.map e.symm
    rw [RingEquiv.symm_apply_apply] at hx'
    exact isUnit_of_map_unit (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) x hx'
  · rw [hcompe, ← Ideal.map_map, hmaxO', hmapE]
  · intro y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨t, ht⟩ := hbij.2 (residue _ (e.symm z))
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨x, ?_⟩
    have ht' : Ideal.Quotient.mk (maximalIdeal _)
        (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) x) =
        Ideal.Quotient.mk (maximalIdeal _) (e.symm z) := ht
    rw [Ideal.Quotient.eq] at ht'
    have h2 := (hmapmax _).mp ht'
    rw [RingEquiv.map_sub, hcomm, RingEquiv.apply_symm_apply] at h2
    show Ideal.Quotient.mk _ (algebraMap O (Localization.AtPrime q) x) = Ideal.Quotient.mk _ z
    exact Ideal.Quotient.eq.mpr h2

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.LocalizationAtUniquePrimeIsEtale
