import LargeCharacteristic.Invariant.Genericity
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.PBasisCompletion
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Descent.CompletionEquiv

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

section CompletionIso

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {ψ : A →+* B} (hψ : LocalInvariant.IsLocalCompletion ψ)

private theorem invAtPrimeCompletion_quotientMap_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal B ^ n) ψ (hψ.comap_pow n).ge) := by
  refine ⟨Ideal.quotientMap_injective' (hψ.comap_pow n).le, fun y => ?_⟩
  obtain ⟨a, ha⟩ := hψ.surjective_mod_pow n y
  exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact ha⟩

private def invAtPrimeCompletion_quot (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  RingEquiv.ofBijective _ (invAtPrimeCompletion_quotientMap_bijective hψ n)

private theorem invAtPrimeCompletion_quot_mk (n : ℕ) (a : A) :
    invAtPrimeCompletion_quot hψ n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ψ a) := by
  show Ideal.quotientMap (maximalIdeal B ^ n) ψ (hψ.comap_pow n).ge (Ideal.Quotient.mk _ a) = _
  rw [Ideal.quotientMap_mk]

private theorem invAtPrimeCompletion_factorPow_mk {S : Type*} [CommRing S] (I : Ideal S) {m n : ℕ}
    (hle : m ≤ n) (s : S) :
    Ideal.Quotient.factorPow I hle (Ideal.Quotient.mk (I ^ n) s) = Ideal.Quotient.mk (I ^ m) s := by
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private def invAtPrimeCompletion_toFamily (n : ℕ) :
    AdicCompletion (maximalIdeal A) A →+* B ⧸ maximalIdeal B ^ n :=
  (invAtPrimeCompletion_quot hψ n).toRingHom.comp
    (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom

private theorem invAtPrimeCompletion_toFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp (invAtPrimeCompletion_toFamily hψ n) =
      invAtPrimeCompletion_toFamily hψ m := by
  refine RingHom.ext fun z => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n z)
  have hm : AdicCompletion.evalₐ (maximalIdeal A) m z = Ideal.Quotient.mk _ a := by
    rw [← CompletionEquiv.factorPow_evalₐ _ hle z, ← ha, invAtPrimeCompletion_factorPow_mk]
  simp only [RingHom.comp_apply, invAtPrimeCompletion_toFamily, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
  rw [← ha, hm, invAtPrimeCompletion_quot_mk, invAtPrimeCompletion_quot_mk,
    invAtPrimeCompletion_factorPow_mk]

private def invAtPrimeCompletion_ofFamily (n : ℕ) : B →+* A ⧸ maximalIdeal A ^ n :=
  (invAtPrimeCompletion_quot hψ n).symm.toRingHom.comp (Ideal.Quotient.mk (maximalIdeal B ^ n))

private theorem invAtPrimeCompletion_ofFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hle).comp (invAtPrimeCompletion_ofFamily hψ n) =
      invAtPrimeCompletion_ofFamily hψ m := by
  refine RingHom.ext fun y => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (invAtPrimeCompletion_ofFamily hψ n y)
  have hn : Ideal.Quotient.mk (maximalIdeal B ^ n) (ψ a) = Ideal.Quotient.mk _ y := by
    rw [← invAtPrimeCompletion_quot_mk hψ, ha]
    simp [invAtPrimeCompletion_ofFamily]
  have hm : Ideal.Quotient.mk (maximalIdeal B ^ m) (ψ a) = Ideal.Quotient.mk _ y := by
    rw [← invAtPrimeCompletion_factorPow_mk _ hle, hn, invAtPrimeCompletion_factorPow_mk]
  rw [RingHom.comp_apply, ← ha, invAtPrimeCompletion_factorPow_mk]
  apply (invAtPrimeCompletion_quot hψ m).injective
  rw [invAtPrimeCompletion_quot_mk, hm]
  simp [invAtPrimeCompletion_ofFamily]

include hψ in

private theorem invAtPrimeCompletion_exists_equiv :
    ∃ χ : AdicCompletion (maximalIdeal A) A ≃+* B,
      ∀ a : A, χ (AdicCompletion.of (maximalIdeal A) A a) = ψ a := by
  have := hψ.isAdicComplete
  let h : AdicCompletion (maximalIdeal A) A →+* B :=
    IsAdicComplete.liftRingHom (maximalIdeal B) (invAtPrimeCompletion_toFamily hψ)
      (invAtPrimeCompletion_toFamily_compat hψ)
  let j : B →+* AdicCompletion (maximalIdeal A) A :=
    AdicCompletion.liftRingHom (maximalIdeal A) (invAtPrimeCompletion_ofFamily hψ)
      (invAtPrimeCompletion_ofFamily_compat hψ)
  have hh : ∀ (n : ℕ) z, Ideal.Quotient.mk (maximalIdeal B ^ n) (h z) =
      invAtPrimeCompletion_quot hψ n (AdicCompletion.evalₐ (maximalIdeal A) n z) := by
    intro n z
    exact IsAdicComplete.mk_liftRingHom _ _ _ n z
  have hj : ∀ (n : ℕ) y, AdicCompletion.evalₐ (maximalIdeal A) n (j y) =
      (invAtPrimeCompletion_quot hψ n).symm (Ideal.Quotient.mk _ y) := by
    intro n y
    exact AdicCompletion.evalₐ_liftRingHom _ _ _ n y
  have heq : ∀ y y' : B, (∀ n : ℕ, Ideal.Quotient.mk (maximalIdeal B ^ n) y =
      Ideal.Quotient.mk (maximalIdeal B ^ n) y') → y = y' := by
    intro y y' hyy
    refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal B)).2 fun n => ?_
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq]
    exact hyy n
  have hhj : h.comp j = RingHom.id B := by
    refine RingHom.ext fun y => heq _ _ fun n => ?_
    rw [RingHom.comp_apply, hh, hj, RingEquiv.apply_symm_apply, RingHom.id_apply]
  have hjh : j.comp h = RingHom.id _ := by
    refine RingHom.ext fun z => AdicCompletion.ext_evalₐ fun n => ?_
    rw [RingHom.comp_apply, hj, hh, RingEquiv.symm_apply_apply, RingHom.id_apply]
  refine ⟨RingEquiv.ofRingHom h j hhj hjh, fun a => heq _ _ fun n => ?_⟩
  show Ideal.Quotient.mk _ (h _) = _
  rw [hh, AdicCompletion.evalₐ_of, invAtPrimeCompletion_quot_mk]

end CompletionIso

section Invariant

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {R : Type*} [CommRing R] [IsNoetherianRing R] [CharP R p]
  {β : Type*} {b : β → R}

private theorem invAtPrimeCompletion_term (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] {ι : Type*}
    (F : MonicSystem R ι) (g : Gauge N) {σ κ : Type*} [Fintype σ] [Field κ]
    (ψ : Localization.AtPrime x →+* MvPowerSeries σ κ) (hψ : LocalInvariant.IsLocalCompletion ψ)
    (B₀ : Set β) (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i))
    [hF : Fintype (B₀ᶜ : Set β)] :
    (F.map ((MvPowerSeries.map (algebraMap R x.ResidueField)).comp (taylorMap b B₀ᶜ))).inv g =
      (F.map (ψ.comp (algebraMap R (Localization.AtPrime x)))).inv g := by
  obtain ⟨φ, hφ⟩ := pBasisCompletion_exists_equiv hb x B₀ hB₀
  obtain ⟨χ, hχ⟩ := invAtPrimeCompletion_exists_equiv hψ
  let α : MvPowerSeries (B₀ᶜ : Set β) x.ResidueField ≃+* MvPowerSeries σ κ := φ.symm.trans χ
  have hcard : Fintype.card (B₀ᶜ : Set β) = Fintype.card σ := by
    have h := ringKrullDim_eq_of_ringEquiv α
    rw [ringKrullDim_mvPowerSeries, ringKrullDim_mvPowerSeries] at h
    exact_mod_cast h
  have hcomp : ψ.comp (algebraMap R (Localization.AtPrime x)) =
      α.toRingHom.comp ((MvPowerSeries.map (algebraMap R x.ResidueField)).comp
        (taylorMap b B₀ᶜ)) := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply]
    rw [← hφ r]
    show _ = χ (φ.symm (φ _))
    rw [RingEquiv.symm_apply_apply, hχ]
  have hmm := (MonicSystem.map_map F ((MvPowerSeries.map (algebraMap R x.ResidueField)).comp
    (taylorMap b B₀ᶜ)) α.toRingHom).symm
  rw [hcomp, hmm, MonicSystem.inv_map_ringEquiv _ α (Fintype.equivOfCardEq hcard)]

end Invariant

theorem invAtPrime_eq_inv_of_isLocalCompletion {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N] {R : Type*}
    [CommRing R] [IsNoetherianRing R] [CharP R p] {β : Type*} {b : β → R} (hb : IsPBasis p b)
    (x : Ideal R) [x.IsPrime] {ι : Type*} [Fintype ι] (F : MonicSystem R ι) (g : Gauge N)
    (hg : g.Good p) {σ κ : Type*} [Fintype σ] [Field κ]
    (ψ : Localization.AtPrime x →+* MvPowerSeries σ κ) (hψ : LocalInvariant.IsLocalCompletion ψ) :
    invAtPrime p b x F g = (F.map (ψ.comp (algebraMap R (Localization.AtPrime x)))).inv g := by
  unfold invAtPrime
  apply le_antisymm
  · obtain ⟨B₀, hB₀⟩ := hb.exists_residueField_isPBasis x
    have hfin := hb.finite_compl_of_residueField_isPBasis x B₀ hB₀
    exact (iInf₂_le B₀ hB₀).trans ((iInf_le _ hfin.fintype).trans
      (invAtPrimeCompletion_term hb x F g ψ hψ B₀ hB₀ (hF := hfin.fintype)).le)
  · exact le_iInf₂ fun B₀ hB₀ => le_iInf fun hF =>
      (invAtPrimeCompletion_term hb x F g ψ hψ B₀ hB₀ (hF := hF)).ge

end LargeCharacteristic

end
