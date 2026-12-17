import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Foundations.WeightedReesRing

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

theorem gRingPolynomial_localRingHom_surjective {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Surjective f) (Q : Ideal T) [Q.IsPrime] :
    Function.Surjective (Localization.localRingHom (Q.comap f) Q f rfl) := by
  intro z
  obtain ⟨⟨t, ⟨u, hu⟩⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl z
  obtain ⟨s, rfl⟩ := hf t
  obtain ⟨v, rfl⟩ := hf u
  have hv : v ∈ (Q.comap f).primeCompl := hu
  refine ⟨IsLocalization.mk' (Localization.AtPrime (Q.comap f)) s ⟨v, hv⟩, ?_⟩
  rw [Localization.localRingHom_mk']

theorem gRingPolynomial_ker_localRingHom_le {S T : Type*} [CommRing S] [CommRing T]
    (f : S →+* T) (hf : Function.Surjective f) (Q : Ideal T) [Q.IsPrime] :
    RingHom.ker (Localization.localRingHom (Q.comap f) Q f rfl) ≤
      (RingHom.ker f).map (algebraMap S (Localization.AtPrime (Q.comap f))) := by
  intro z hz
  obtain ⟨⟨s, ⟨v, hv⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Q.comap f).primeCompl z
  rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
  obtain ⟨⟨c, hc⟩, hcs⟩ := hz
  obtain ⟨c', rfl⟩ := hf c
  have hc' : c' ∈ (Q.comap f).primeCompl := hc
  have hmem : c' * s ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_mul]; exact hcs
  have hunit : IsUnit (algebraMap S (Localization.AtPrime (Q.comap f)) c') :=
    IsLocalization.map_units _ (⟨c', hc'⟩ : (Q.comap f).primeCompl)
  have heq : IsLocalization.mk' (Localization.AtPrime (Q.comap f)) s
      (⟨v, hv⟩ : (Q.comap f).primeCompl) =
      hunit.unit⁻¹ * (algebraMap S _ (c' * s) *
        IsLocalization.mk' (Localization.AtPrime (Q.comap f)) (1 : S)
          (⟨v, hv⟩ : (Q.comap f).primeCompl)) := by
    rw [map_mul, ← mul_assoc, ← mul_assoc, IsUnit.val_inv_mul, one_mul, ← IsLocalization.mk'_one
      (M := (Q.comap f).primeCompl), ← IsLocalization.mk'_mul, one_mul, mul_one]
  change IsLocalization.mk' (Localization.AtPrime (Q.comap f)) s
    (⟨v, hv⟩ : (Q.comap f).primeCompl) ∈ _
  rw [heq]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hmem))

section Cohen

variable {p : ℕ} [Fact p.Prime] {D : Type*} [CommRing D] [IsNoetherianRing D] [IsLocalRing D]
  [IsAdicComplete (maximalIdeal D) D]

theorem gRingPolynomial_exists_surjective_mvPowerSeries [CharP D p] [CharP (ResidueField D) p] :
    ∃ (n : ℕ) (Φ : MvPowerSeries (Fin n) (ResidueField D) →+* D), Function.Surjective Φ := by
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D)
  obtain ⟨n, t, ht⟩ := (Submodule.fg_iff_exists_fin_generating_family).1
    (IsNoetherian.noetherian (maximalIdeal D))
  have htm : ∀ i, t i ∈ maximalIdeal D := fun i => ht ▸ Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨Φ, ⟨hΦ, hΦX, -⟩, -⟩ := substitution_existsUnique ι (maximalIdeal D) t htm
  have hspan : Ideal.span (Set.range t) = maximalIdeal D := ht
  have hart : IsArtinianRing (D ⧸ Ideal.span (Set.range t)) := by
    rw [hspan]
    let := Ideal.Quotient.field (maximalIdeal D)
    infer_instance
  have hfin : Φ.Finite := finite_of_coefficientField ι hι t htm hart Φ hΦ hΦX
  refine ⟨n, Φ, ?_⟩
  let := Φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hfin
  have hmle : maximalIdeal D ≤
      (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map Φ := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← hΦX i]
    refine Ideal.mem_map_of_mem Φ ((mem_maximalIdeal _).2 fun hu => ?_)
    have := hu.map (MvPowerSeries.constantCoeff (R := ResidueField D) (σ := Fin n))
    simp at this
  have hN : (⊤ : Submodule (MvPowerSeries (Fin n) (ResidueField D)) D) ≤
      Submodule.span (MvPowerSeries (Fin n) (ResidueField D)) {1} ⊔
        maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) • ⊤ := by
    intro d _
    have hd : d = ι (residue D d) + (d - ι (residue D d)) := by ring
    rw [hd]
    refine Submodule.add_mem_sup ?_ ?_
    · refine Submodule.mem_span_singleton.2 ⟨MvPowerSeries.C (residue D d), ?_⟩
      rw [Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra, ← hΦ, RingHom.comp_apply]
    · rw [Ideal.smul_top_eq_map, RingHom.algebraMap_toAlgebra, Submodule.restrictScalars_mem]
      apply hmle
      rw [← residue_eq_zero_iff, map_sub, hι, sub_self]
  have htop := Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge hN
  intro d
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.1 (htop (Submodule.mem_top : d ∈ ⊤))
  exact ⟨v, by rw [← hv, Algebra.smul_def, mul_one, RingHom.algebraMap_toAlgebra]⟩

end Cohen

section CompletionEquiv

variable {A A' : Type*} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A']
  [IsNoetherianRing A] [IsNoetherianRing A'] [Algebra A A'] [IsLocalHom (algebraMap A A')]
  [Module.Flat A A']

theorem gRingPolynomial_completion_equiv
    (hm : (maximalIdeal A).map (algebraMap A A') = maximalIdeal A')
    (hres : Function.Bijective (ResidueField.map (algebraMap A A'))) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
      ∀ a : A, e (algebraMap A _ a) = algebraMap A' _ (algebraMap A A' a) := by
  have hb := flatLocal_quotient_pow_bijective (A := A) (B := A') hm hres
  have hle : ∀ n, maximalIdeal A ^ n ≤ (maximalIdeal A' ^ n).comap (algebraMap A A') :=
    fun n => (hb n).1.ge
  let q : ∀ n, A ⧸ maximalIdeal A ^ n →+* A' ⧸ maximalIdeal A' ^ n := fun n =>
    Ideal.quotientMap (maximalIdeal A' ^ n) (algebraMap A A') (hle n)
  have hq : ∀ n, Function.Bijective (q n) := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
      rw [Ideal.Quotient.eq_zero_iff_mem, ← (hb n).1]
      exact hz
    · intro z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha⟩ := (hb n).2 b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, ← neg_sub]
      exact neg_mem ha
  let φ : ∀ n, A ⧸ maximalIdeal A ^ n ≃+* A' ⧸ maximalIdeal A' ^ n := fun n =>
    RingEquiv.ofBijective (q n) (hq n)
  have hφ : ∀ {a b : ℕ} (hab : a ≤ b) (x : A ⧸ maximalIdeal A ^ b),
      φ a (Ideal.Quotient.factorPow (maximalIdeal A) hab x) =
        Ideal.Quotient.factorPow (maximalIdeal A') hab (φ b x) := by
    intro a b hab x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [φ, RingEquiv.ofBijective_apply, q, Ideal.Quotient.factorPow,
      Ideal.Quotient.factor_mk, Ideal.quotientMap_mk]
  obtain ⟨E, hE⟩ := weightedRees_adicCompletion_ringEquiv (maximalIdeal A) (maximalIdeal A') φ hφ
  refine ⟨E, fun a => AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [hE, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, AdicCompletion.evalₐ_of,
    AdicCompletion.evalₐ_of]
  simp only [φ, RingEquiv.ofBijective_apply, q, Ideal.quotientMap_mk]

end CompletionEquiv

end Excellent

end LargeCharacteristic

end
