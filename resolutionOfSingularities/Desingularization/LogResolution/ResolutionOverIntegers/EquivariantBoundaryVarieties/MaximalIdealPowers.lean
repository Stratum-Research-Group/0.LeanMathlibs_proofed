import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NoetherNormalizationSpecialFiber
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
open MvPolynomial

theorem exists_not_mem_maximal_pow_mul_mem_span {k K : Type*} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k]
    [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} (hA : A.FG)
    (hF : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {ϖ : k} (hϖ : Irreducible ϖ)
    (m : Ideal A) [m.IsMaximal] (hm : algebraMap k A ϖ ∈ m) :
    ∃ r : A, r ∉ m ∧ ∃ T : Finset K, (∀ t ∈ T, IsIntegral A t) ∧
      ∀ x : K, IsIntegral A x → ∃ M : ℕ, (r : K) ^ M * x ∈ Submodule.span A (T : Set K) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K)
  have hinjA : Function.Injective (algebraMap k A) := fun a b h =>
    FaithfulSMul.algebraMap_injective k K (congrArg Subtype.val h)
  have hϖA : algebraMap k A ϖ ≠ 0 := (map_ne_zero_iff _ hinjA).2 hϖ.ne_zero
  have hJm : Ideal.span {algebraMap k A ϖ} ≤ m := (Ideal.span_singleton_le_iff_mem _).2 hm
  have hJ : Ideal.span {algebraMap k A ϖ} ≠ ⊤ := fun h =>
    (‹m.IsMaximal›.ne_top) (top_le_iff.1 (h ▸ hJm))
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨s, φ, φinj, φfin⟩ := exists_noetherNormalization_specialFiber hϖ hϖA hJ
  set J := Ideal.span {algebraMap k A ϖ}
  let P := MvPolynomial (Fin s) k
  letI : Algebra P A := φ.toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  have hfinJ : Module.Finite P (A ⧸ J) := RingHom.finite_algebraMap.1 φfin
  have hϖP : algebraMap k A ϖ = algebraMap P A (C ϖ) := (φ.commutes ϖ).symm
  have hJp : J ≤ (m.under P).map (algebraMap P A) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, hϖP]
    refine Ideal.mem_map_of_mem _ ?_
    show algebraMap P A (C ϖ) ∈ m
    rw [← hϖP]; exact hm
  have : Module.Finite P (A ⧸ (m.under P).map (algebraMap P A)) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ P hJp).toLinearMap
      (Ideal.Quotient.factor_surjective hJp)
  have : Algebra.WeaklyQuasiFiniteAt P m := by
    unfold Algebra.WeaklyQuasiFiniteAt Algebra.QuasiFiniteAt
    infer_instance
  have hZM := Algebra.ZariskisMainProperty.of_finiteType_of_weaklyQuasiFiniteAt (R := P) m
  obtain ⟨r, hrm, hri, hrx⟩ := Algebra.zariskisMainProperty_iff.1 hZM
  letI : Algebra P K := ((algebraMap A K).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective P K).2 (Subtype.val_injective.comp φinj)
  let ιK : A →ₐ[P] K := IsScalarTower.toAlgHom P A K
  have hriK : IsIntegral P (r : K) := hri.map ιK
  have hxK : ∀ a ∈ A, ∃ n : ℕ, IsIntegral P ((r : K) ^ n * a) := fun a ha => by
    obtain ⟨n, hn⟩ := hrx ⟨a, ha⟩
    exact ⟨n, by simpa [ιK] using hn.map ιK⟩
  obtain ⟨T0, hT0⟩ := hA
  have hT0A : ∀ t ∈ T0, t ∈ A := fun t ht => by rw [← hT0]; exact Algebra.subset_adjoin ht
  choose! nt hnt using fun t ht => hxK t (hT0A t ht)
  let Z : Finset K := insert (r : K) (T0.image fun t => (r : K) ^ nt t * t)
  have hZi : ∀ z ∈ Z, IsIntegral P z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hriK
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
      exact hnt t ht
  have hrZ : (r : K) ∈ Algebra.adjoin P (Z : Set K) :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hkP : ∀ c : k, algebraMap k K c = algebraMap P K (C c) := fun c => by
    show _ = ((φ (C c) : A) : K)
    rw [MvPolynomial.algHom_C]
    rfl
  have hden : ∀ a ∈ A, ∃ M : ℕ, (r : K) ^ M * a ∈ Algebra.adjoin P (Z : Set K) := by
    intro a ha
    rw [← hT0] at ha
    induction ha using Algebra.adjoin_induction with
    | mem t ht =>
      exact ⟨nt t, Algebra.subset_adjoin (Finset.mem_coe.2
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)))⟩
    | algebraMap c =>
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, hkP]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx; obtain ⟨M', hM'⟩ := hy
      refine ⟨M + M', ?_⟩
      have : (r : K) ^ (M + M') * (x + y) = (r : K) ^ M' * ((r : K) ^ M * x) +
          (r : K) ^ M * ((r : K) ^ M' * y) := by ring
      rw [this]
      exact add_mem (mul_mem (pow_mem hrZ _) hM) (mul_mem (pow_mem hrZ _) hM')
    | mul x y _ _ hx hy =>
      obtain ⟨M, hM⟩ := hx; obtain ⟨M', hM'⟩ := hy
      refine ⟨M + M', ?_⟩
      have : (r : K) ^ (M + M') * (x * y) = ((r : K) ^ M * x) * ((r : K) ^ M' * y) := by ring
      rw [this]
      exact mul_mem hM hM'
  have hr0 : (r : K) ≠ 0 := fun h => hrm (by
    have : r = 0 := Subtype.ext h
    rw [this]; exact m.zero_mem)
  have hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin P (Z : Set K), ∃ b ∈ Algebra.adjoin P (Z : Set K),
      x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF x
    obtain ⟨M, hM⟩ := hden a ha
    obtain ⟨M', hM'⟩ := hden b hb
    refine ⟨(r : K) ^ M' * ((r : K) ^ M * a), mul_mem (pow_mem hrZ _) hM,
      (r : K) ^ M * ((r : K) ^ M' * b), mul_mem (pow_mem hrZ _) hM', ?_⟩
    rw [show (r : K) ^ M' * ((r : K) ^ M * a) = ((r : K) ^ M * (r : K) ^ M') * a by ring,
      show (r : K) ^ M * ((r : K) ^ M' * b) = ((r : K) ^ M * (r : K) ^ M') * b by ring,
      mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero _ hr0) (pow_ne_zero _ hr0))]
  obtain ⟨G, hGi, hG⟩ := exists_finset_integral_span_of_charZero Z hZi hfr
  refine ⟨r, hrm, G, fun g hg => (hGi g hg).tower_top, fun x hx => ?_⟩
  obtain ⟨M, hM⟩ := exists_isIntegral_pow_mul_of_isIntegral (R := P) A hriK hxK hx
  exact ⟨M, Submodule.span_le_restrictScalars P A _ (hG _ hM)⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
