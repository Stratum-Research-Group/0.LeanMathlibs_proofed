import Foliation.AllRanks.Local.GradedData.RegularParametersUnitChange
import Foliation.AllRanks.Local.GradedData.InertiaExponentsIndependence
import Foliation.Curves.LocalToGlobal.KummerInertiaKernelLattice
import Foliation.Curves.LocalToGlobal.EssentiallyEtaleFacts
import Foliation.Algebra.UnramifiedOverNormalEtale
import Foliation.Algebra.InertiaFieldCriterion

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

open Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal

theorem mem_inertiaInvariantExponents_of_isInBaseField {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    {r : ℕ} {n : Fin r → L} (hn0 : ∀ i, n i ≠ 0) (Ot : Subalgebra k L) (M : Ideal Ot) (a : Fin r → ℤ)
    (h : IsInBaseField (K := K) (laurentMonomial n a)) : a ∈ inertiaInvariantExponents (K := K) n Ot M := by
  intro σ _
  obtain ⟨c, hc⟩ := h
  have hne : laurentMonomial n a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hn0 i)
  have hfix : σ (laurentMonomial n a) = laurentMonomial n a := by rw [← hc, AlgEquiv.commutes]
  calc ∏ i, kummerCharacter n σ i ^ a i = (∏ i, σ (n i) ^ a i) / ∏ i, n i ^ a i := by
        simp only [kummerCharacter, div_zpow, Finset.prod_div_distrib]
    _ = σ (laurentMonomial n a) / laurentMonomial n a := by
        rw [laurentMonomial, map_prod]; simp only [map_zpow₀]
    _ = 1 := by rw [hfix, div_self hne]

set_option maxHeartbeats 2000000 in

theorem kummerRootsRenormalise : KummerRootsRenormalise.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hS hW
  classical
  obtain rfl := eq_otv_of_kummerRootData hS
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have hS0 := hS
  obtain ⟨hloc, hnoeth, hic, hfrac, hm, hG, hn, hζ, hadj, -⟩ := hS0
  haveI := hloc; haveI := hnoeth; haveI := hic
  haveI : IsFractionRing y K := isFractionRing_of_forall_eq_div y hfrac
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hGal, hFin⟩ := isGalois_of_kummerRootData hS
  haveI := hGal; haveI := hFin
  obtain ⟨A, Q, hQA, f, υ, hf0, hυ, hfυ, hMIb⟩ := Foliation.Curves.LocalToGlobal.exists_inertiaKernelBasis_and_prod_zpow_eq_unit_mul essEtaleOverReducedIsReduced
    Algebra.unramifiedOverNormalIsEssentiallyEtale Algebra.unramifiedIffLeInertiaField y hfrac hm G hG L n ζ hn hn0 hζ hadj M hW.1 hW.2.1
    hW.2.2.1 hW.2.2.2
  refine ⟨υ, hυ, ?_⟩
  intro L' _ _ _ _ n0 ζ' Ot' hS'
  obtain rfl := eq_otv_of_kummerRootData hS'
  have hS'0 := hS'
  obtain ⟨-, -, -, -, -, -, hn0', hζ', hadj', -⟩ := hS'0
  obtain ⟨hGal', hFin'⟩ := isGalois_of_kummerRootData hS'
  haveI := hGal'; haveI := hFin'
  have hG0 : ∀ i, G i ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, map_zero] at this; exact hn0 i (pow_eq_zero_iff hm.ne' |>.1 this)
  have hυG0 : ∀ i, υ i * G i ≠ 0 := fun i => mul_ne_zero (hυ i).2.1 (hG0 i)
  have hn00 : ∀ i, n0 i ≠ 0 := fun i h0 => by
    have := hn0' i
    rw [h0, zero_pow hm.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L').injective] at this
    exact hυG0 i this

  let ι' : L' →ₐ[K] AlgebraicClosure L' := IsScalarTower.toAlgHom K L' (AlgebraicClosure L')
  have hρex : ∀ j, ∃ z : AlgebraicClosure L', z ^ m = algebraMap K (AlgebraicClosure L') (f j) := fun j =>
    IsAlgClosed.exists_pow_nat_eq _ hm
  choose ρ hρ using hρex
  have hρ0 : ∀ j, ρ j ≠ 0 := fun j h => by
    have := hρ j
    rw [h, zero_pow hm.ne', eq_comm, map_eq_zero] at this
    exact hf0 j this
  let nΩ : Fin r → AlgebraicClosure L' := fun i => ∏ j, ρ j ^ Q i j
  have hnΩ : ∀ i, nΩ i ^ m = algebraMap K (AlgebraicClosure L') (υ i * G i) := by
    intro i
    show (∏ j, ρ j ^ Q i j) ^ m = _
    rw [← hfυ i, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow₀, ← hρ j, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  haveI : NeZero m := ⟨hm.ne'⟩
  have hζΩ : IsPrimitiveRoot (ι' ζ') m := hζ'.map_of_injective ι'.injective
  have hratio : ∀ i, (nΩ i / ι' (n0 i)) ^ m = 1 := fun i => by
    rw [div_pow, hnΩ i, ← map_pow, hn0' i, AlgHom.commutes, div_self ((map_ne_zero _).2 (hυG0 i))]
  have hkex : ∀ i, ∃ kk : ℕ, (ι' ζ') ^ kk = nΩ i / ι' (n0 i) := fun i => by
    obtain ⟨kk, -, hkk⟩ := hζΩ.eq_pow_of_pow_eq_one (hratio i)
    exact ⟨kk, hkk⟩
  choose kk hkk using hkex
  have hζ'0 : ζ' ≠ 0 := hζ'.ne_zero hm.ne'
  let n' : Fin r → L' := fun i => ζ' ^ kk i * n0 i
  have hn'Ω : ∀ i, ι' (n' i) = nΩ i := fun i => by
    show ι' (ζ' ^ kk i * n0 i) = nΩ i
    rw [map_mul, map_pow, hkk i, div_mul_cancel₀ _ ((map_ne_zero ι').2 (hn00 i))]
  have hn' : ∀ i, n' i ^ m = algebraMap K L' (υ i * G i) := fun i => by
    apply ι'.injective
    show ι' (n' i ^ m) = ι' (algebraMap K L' (υ i * G i))
    rw [map_pow, hn'Ω i, hnΩ i, AlgHom.commutes]
  have hn'0 : ∀ i, n' i ≠ 0 := fun i => mul_ne_zero (pow_ne_zero _ hζ'0) (hn00 i)
  have hadjn' : IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤ := by
    rw [eq_top_iff, ← hadj']
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (rfl | ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
    · have e : n0 i = (ζ' ^ kk i)⁻¹ * n' i := by
        show n0 i = (ζ' ^ kk i)⁻¹ * (ζ' ^ kk i * n0 i)
        rw [inv_mul_cancel_left₀ (pow_ne_zero _ hζ'0)]
      rw [e]
      have hz : ζ' ∈ IntermediateField.adjoin K (insert ζ' (Set.range n')) :=
        IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)
      have hni : n' i ∈ IntermediateField.adjoin K (insert ζ' (Set.range n')) :=
        IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      exact mul_mem (inv_mem (pow_mem hz _)) hni
  have hSn : KummerRootData y m (fun i => υ i * G i) n' ζ' (normalizationInExtension (L := L') y) :=
    ⟨hloc, hnoeth, hic, hfrac, hm, fun i => y.mul_mem (hυ i).1 (hG i), hn', hζ', hadjn', coe_normalizationInExtension y⟩

  have h1 : ∀ a ∈ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M, IsInBaseField (K := K) (laurentMonomial n' a) := by
    intro a ha
    obtain ⟨c, hc⟩ := hMIb a (fun τ hτ => by
      have hI : InInertiaAt (normalizationInExtension (L := L) y) M τ := fun x =>
        ⟨algEquiv_apply_mem_otv y τ x.2, hτ x ⟨τ x, algEquiv_apply_mem_otv y τ x.2⟩ rfl⟩
      exact ha τ hI)
    refine ⟨∏ j, f j ^ c j, ι'.injective ?_⟩
    show ι' (algebraMap K L' (∏ j, f j ^ c j)) = ι' (laurentMonomial n' a)
    have e := prod_kummerRoot_zpow_eq_prod_zpow m hm.ne' A Q hQA ρ (fun j => algebraMap K (AlgebraicClosure L') (f j)) hρ0 hρ
      c a hc
    rw [AlgHom.commutes, laurentMonomial, map_prod, map_prod]
    simp only [map_zpow₀, hn'Ω]
    exact e.symm

  let ι : L →ₐ[K] AlgebraicClosure L' := IsAlgClosed.lift
  haveI : IsGalois K ι.fieldRange := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField ι)
  haveI : IsGalois K ι'.fieldRange := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField ι')
  haveI : FiniteDimensional K ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional K ι'.fieldRange := (AlgEquiv.ofInjectiveField ι').toLinearEquiv.finiteDimensional
  let e1 := toFieldRangeSupLeft ι ι'
  let e2 := toFieldRangeSupRight ι ι'
  have hw : ∀ i, (e2 (n' i) / e1 (n i)) ^ m = algebraMap K ↥(ι.fieldRange ⊔ ι'.fieldRange) (υ i) := by
    intro i
    rw [div_pow, ← map_pow, ← map_pow, hn' i, hn i, AlgHom.commutes, AlgHom.commutes, map_mul]
    exact mul_div_cancel_right₀ _ ((map_ne_zero _).2 (hG0 i))
  have hnw : ∀ i, e2 (n' i) = e1 (n i) * (e2 (n' i) / e1 (n i)) := fun i =>
    (mul_div_cancel₀ _ ((map_ne_zero e1).2 (hn0 i))).symm

  have hMIall : ∀ M' : Ideal (normalizationInExtension (L := L') y), M'.IsMaximal →
      inertiaInvariantExponents (K := K) n' (normalizationInExtension (L := L') y) M' = inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M := by
    intro M' hM'
    obtain ⟨NN, hNN, hNNc⟩ := exists_maximal_comap_normalizationMapOfEmbedding y e2 M' hM'
    haveI := hNN.isPrime
    have hc := inertiaInvariantExponents_compositum_eq y e1 e2 NN hm n n' (fun i => e2 (n' i) / e1 (n i)) υ hυ hw hn0 hn'0 hnw
    rw [hNNc] at hc
    rw [hc]
    exact inertiaInvariantExponents_eq_of_isMaximal hS hn0 M _ hW.1 (isMaximal_comap_normalizationMapOfEmbedding y e1 NN hNN)

  obtain ⟨M0, hM0⟩ := Ideal.exists_maximal (normalizationInExtension (L := L') y)
  have h5 : ∀ a, IsInBaseField (K := K) (laurentMonomial n' a) → a ∈ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M := by
    intro a ha
    rw [← hMIall M0 hM0]
    exact mem_inertiaInvariantExponents_of_isInBaseField hn'0 _ _ a ha
  refine ⟨n', hSn, h1, h5, fun M' hM' => ⟨⟨hSn, ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩, hMIall M' hM'⟩⟩
  · exact partOfRegularParametersAt_unit_multiple y G hm n ζ hn hζ hadj (normalizationInExtension (L := L) y) (coe_normalizationInExtension y)
      (partOfRegularParametersAt_all_of_one hS hW) υ hυ n' ζ' hn' hζ' hadjn' (normalizationInExtension (L := L') y) (coe_normalizationInExtension y) M' hM'
  · rw [hMIall M' hM']; exact h5 a ha
  · rw [hMIall M' hM'] at ha; exact h1 a ha

end Foliation.AllRanks.Local.GradedData
