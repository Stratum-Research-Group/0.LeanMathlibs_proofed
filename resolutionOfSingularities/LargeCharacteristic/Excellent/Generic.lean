import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.MonicSystem
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Descent.CompletionEquiv
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Excellent.GenericParts
import LargeCharacteristic.Excellent.GenericTay
import LargeCharacteristic.Invariant.GenericityLimit

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

open IsLocalRing

section CompletionIso

variable {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  {ψ : A →+* B} (hψ : LocalInvariant.IsLocalCompletion ψ)

private theorem excGeneric_quotientMap_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal B ^ n) ψ (hψ.comap_pow n).ge) := by
  refine ⟨Ideal.quotientMap_injective' (hψ.comap_pow n).le, fun y => ?_⟩
  obtain ⟨a, ha⟩ := hψ.surjective_mod_pow n y
  exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact ha⟩

private def excGeneric_quot (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  RingEquiv.ofBijective _ (excGeneric_quotientMap_bijective hψ n)

private theorem excGeneric_quot_mk (n : ℕ) (a : A) :
    excGeneric_quot hψ n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (ψ a) := by
  show Ideal.quotientMap (maximalIdeal B ^ n) ψ (hψ.comap_pow n).ge (Ideal.Quotient.mk _ a) = _
  rw [Ideal.quotientMap_mk]

private theorem excGeneric_factorPow_mk {S : Type*} [CommRing S] (I : Ideal S) {m n : ℕ}
    (hle : m ≤ n) (s : S) :
    Ideal.Quotient.factorPow I hle (Ideal.Quotient.mk (I ^ n) s) = Ideal.Quotient.mk (I ^ m) s := by
  rw [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]

private def excGeneric_toFamily (n : ℕ) :
    AdicCompletion (maximalIdeal A) A →+* B ⧸ maximalIdeal B ^ n :=
  (excGeneric_quot hψ n).toRingHom.comp
    (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom

private theorem excGeneric_toFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp (excGeneric_toFamily hψ n) =
      excGeneric_toFamily hψ m := by
  refine RingHom.ext fun z => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n z)
  have hm : AdicCompletion.evalₐ (maximalIdeal A) m z = Ideal.Quotient.mk _ a := by
    rw [← CompletionEquiv.factorPow_evalₐ _ hle z, ← ha, excGeneric_factorPow_mk]
  simp only [RingHom.comp_apply, excGeneric_toFamily, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.toRingHom_eq_coe]
  rw [← ha, hm, excGeneric_quot_mk, excGeneric_quot_mk,
    excGeneric_factorPow_mk]

private def excGeneric_ofFamily (n : ℕ) : B →+* A ⧸ maximalIdeal A ^ n :=
  (excGeneric_quot hψ n).symm.toRingHom.comp (Ideal.Quotient.mk (maximalIdeal B ^ n))

private theorem excGeneric_ofFamily_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hle).comp (excGeneric_ofFamily hψ n) =
      excGeneric_ofFamily hψ m := by
  refine RingHom.ext fun y => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (excGeneric_ofFamily hψ n y)
  have hn : Ideal.Quotient.mk (maximalIdeal B ^ n) (ψ a) = Ideal.Quotient.mk _ y := by
    rw [← excGeneric_quot_mk hψ, ha]
    simp [excGeneric_ofFamily]
  have hm : Ideal.Quotient.mk (maximalIdeal B ^ m) (ψ a) = Ideal.Quotient.mk _ y := by
    rw [← excGeneric_factorPow_mk _ hle, hn, excGeneric_factorPow_mk]
  rw [RingHom.comp_apply, ← ha, excGeneric_factorPow_mk]
  apply (excGeneric_quot hψ m).injective
  rw [excGeneric_quot_mk, hm]
  simp [excGeneric_ofFamily]

include hψ in

theorem excGeneric_exists_equiv :
    ∃ χ : AdicCompletion (maximalIdeal A) A ≃+* B,
      ∀ a : A, χ (AdicCompletion.of (maximalIdeal A) A a) = ψ a := by
  have := hψ.isAdicComplete
  let h : AdicCompletion (maximalIdeal A) A →+* B :=
    IsAdicComplete.liftRingHom (maximalIdeal B) (excGeneric_toFamily hψ)
      (excGeneric_toFamily_compat hψ)
  let j : B →+* AdicCompletion (maximalIdeal A) A :=
    AdicCompletion.liftRingHom (maximalIdeal A) (excGeneric_ofFamily hψ)
      (excGeneric_ofFamily_compat hψ)
  have hh : ∀ (n : ℕ) z, Ideal.Quotient.mk (maximalIdeal B ^ n) (h z) =
      excGeneric_quot hψ n (AdicCompletion.evalₐ (maximalIdeal A) n z) := by
    intro n z
    exact IsAdicComplete.mk_liftRingHom _ _ _ n z
  have hj : ∀ (n : ℕ) y, AdicCompletion.evalₐ (maximalIdeal A) n (j y) =
      (excGeneric_quot hψ n).symm (Ideal.Quotient.mk _ y) := by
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
  rw [hh, AdicCompletion.evalₐ_of, excGeneric_quot_mk]

end CompletionIso

namespace Excellent

def excInvAtPrime {R : Type u} [CommRing R] {ι : Type*} {N : ℕ} (F : MonicSystem R ι)
    (g : Gauge N) (x : Ideal R) [x.IsPrime] : ℝ≥0∞ :=
  ⨅ (n : ℕ) (ψ : Localization.AtPrime x →+* MvPowerSeries (Fin n) x.ResidueField)
    (_ : LocalInvariant.IsLocalCompletion ψ),
    (F.map (ψ.comp (algebraMap R (Localization.AtPrime x)))).inv g

theorem excInvAtPrime_eq_of_isLocalCompletion' {R : Type u} [CommRing R] {ι : Type*} {N : ℕ}
    (F : MonicSystem R ι) (g : Gauge N) (x : Ideal R) [x.IsPrime] {σ : Type*} [Fintype σ]
    (ψ : Localization.AtPrime x →+* MvPowerSeries σ x.ResidueField)
    (hψ : LocalInvariant.IsLocalCompletion ψ) :
    excInvAtPrime F g x = (F.map (ψ.comp (algebraMap R (Localization.AtPrime x)))).inv g := by
  unfold excInvAtPrime
  obtain ⟨χ, hχ⟩ := excGeneric_exists_equiv hψ
  have key : ∀ (n' : ℕ) (ψ' : Localization.AtPrime x →+* MvPowerSeries (Fin n') x.ResidueField),
      LocalInvariant.IsLocalCompletion ψ' →
      (F.map (ψ'.comp (algebraMap R (Localization.AtPrime x)))).inv g =
        (F.map (ψ.comp (algebraMap R (Localization.AtPrime x)))).inv g := by
    intro n' ψ' hψ'
    obtain ⟨χ', hχ'⟩ := excGeneric_exists_equiv hψ'
    let α : MvPowerSeries σ x.ResidueField ≃+* MvPowerSeries (Fin n') x.ResidueField :=
      χ.symm.trans χ'
    have hcard : Fintype.card σ = Fintype.card (Fin n') := by
      have h := ringKrullDim_eq_of_ringEquiv α
      rw [ringKrullDim_mvPowerSeries, ringKrullDim_mvPowerSeries] at h
      exact_mod_cast h
    have hcomp : ψ'.comp (algebraMap R (Localization.AtPrime x)) =
        α.toRingHom.comp (ψ.comp (algebraMap R (Localization.AtPrime x))) := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply]
      rw [← hχ, ← hχ']
      show _ = χ' (χ.symm (χ _))
      rw [RingEquiv.symm_apply_apply]
    rw [hcomp, ← MonicSystem.map_map F (ψ.comp (algebraMap R (Localization.AtPrime x))) α.toRingHom,
      MonicSystem.inv_map_ringEquiv _ α (Fintype.equivOfCardEq hcard)]
  apply le_antisymm
  · let e := Fintype.equivFin σ
    let α : MvPowerSeries σ x.ResidueField ≃+* MvPowerSeries (Fin (Fintype.card σ)) x.ResidueField :=
      (MvPowerSeries.renameEquiv x.ResidueField e).toRingEquiv
    have hψα : LocalInvariant.IsLocalCompletion (α.toRingHom.comp ψ) :=
      excGeneric_isLocalCompletion_ringEquiv hψ α
    refine iInf_le_of_le (Fintype.card σ) (iInf_le_of_le (α.toRingHom.comp ψ)
      (iInf_le_of_le hψα ?_))
    rw [key _ _ hψα]
  · exact le_iInf fun n' => le_iInf fun ψ' => le_iInf fun hψ' => (key n' ψ' hψ').ge

theorem excInvAtPrime_eq_of_isLocalCompletion {R : Type u} [CommRing R] {ι : Type*} {N : ℕ}
    (F : MonicSystem R ι) (g : Gauge N) (x : Ideal R) [x.IsPrime] {n : ℕ}
    (ψ : Localization.AtPrime x →+* MvPowerSeries (Fin n) x.ResidueField)
    (hψ : LocalInvariant.IsLocalCompletion ψ) :
    excInvAtPrime F g x = (F.map (ψ.comp (algebraMap R (Localization.AtPrime x)))).inv g := by
  unfold excInvAtPrime
  apply le_antisymm
  · exact iInf_le_of_le n (iInf_le_of_le ψ (iInf_le_of_le hψ le_rfl))
  · refine le_iInf fun n' => le_iInf fun ψ' => le_iInf fun hψ' => ?_
    obtain ⟨χ, hχ⟩ := excGeneric_exists_equiv hψ
    obtain ⟨χ', hχ'⟩ := excGeneric_exists_equiv hψ'
    let α : MvPowerSeries (Fin n) x.ResidueField ≃+* MvPowerSeries (Fin n') x.ResidueField :=
      χ.symm.trans χ'
    have hcard : Fintype.card (Fin n) = Fintype.card (Fin n') := by
      have h := ringKrullDim_eq_of_ringEquiv α
      rw [ringKrullDim_mvPowerSeries, ringKrullDim_mvPowerSeries] at h
      exact_mod_cast h
    have hcomp : ψ'.comp (algebraMap R (Localization.AtPrime x)) =
        α.toRingHom.comp (ψ.comp (algebraMap R (Localization.AtPrime x))) := by
      refine RingHom.ext fun r => ?_
      simp only [RingHom.comp_apply]
      rw [← hχ, ← hχ']
      show _ = χ' (χ.symm (χ _))
      rw [RingEquiv.symm_apply_apply]
    rw [hcomp, ← MonicSystem.map_map F (ψ.comp (algebraMap R (Localization.AtPrime x))) α.toRingHom,
      MonicSystem.inv_map_ringEquiv _ α (Fintype.equivOfCardEq hcard)]

theorem excGeneric_exists_not_mem {p N : ℕ} [Fact p.Prime] [NeZero N] {R : Type u} [CommRing R]
    [CharP R p] [IsRegularRing R] (hR : IsExcellentRing R) {ι : Type*} [Finite ι]
    (y : Ideal R) [y.IsPrime] {h : ℕ} (z : Fin h → R) (hyz : y = Ideal.span (Set.range z))
    (hh : y.height = h) (hC : IsRegularRing (R ⧸ y)) (hinf : Infinite y.ResidueField)
    (F : MonicSystem R ι) (g : Gauge N) (hg : g.Good p) (hinv : excInvAtPrime F g y ≠ ⊤) :
    ∃ a : R, a ∉ y ∧ ∀ (x : Ideal R) (_ : x.IsPrime), y ≤ x →
      ringKrullDim (Localization.AtPrime x) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) →
      excInvAtPrime F g x < excInvAtPrime F g y → a ∈ x := by
  classical
  have hp : p.Prime := Fact.out
  by_contra hcon
  push Not at hcon
  let I : Type u := {x : PrimeSpectrum R // y ≤ x.asIdeal ∧
    ringKrullDim (Localization.AtPrime x.asIdeal) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) ∧
    excInvAtPrime F g x.asIdeal < excInvAtPrime F g y}
  let S : {a : R // a ∉ y} → Set I := fun a => {x | a.1 ∉ x.1.asIdeal}
  have hS : ∀ a, (S a).Nonempty := by
    intro a
    obtain ⟨x, hxp, hyx, hdim, hlt, hax⟩ := hcon a.1 a.2
    exact ⟨⟨⟨x, hxp⟩, hyx, hdim, hlt⟩, hax⟩
  haveI : Nonempty {a : R // a ∉ y} :=
    ⟨⟨1, fun h => (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one y).mpr h)⟩⟩
  have hdir : Directed (· ≥ ·) fun a => Filter.principal (S a) := by
    intro a a'
    refine ⟨⟨a.1 * a'.1, fun h => ?_⟩, ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h' | h'
      · exact a.2 h'
      · exact a'.2 h'
    · exact Filter.principal_mono.mpr fun x hx h => hx (Ideal.mul_mem_right _ _ h)
    · exact Filter.principal_mono.mpr fun x hx h => hx (Ideal.mul_mem_left _ _ h)
  haveI : (⨅ a, Filter.principal (S a)).NeBot :=
    Filter.iInf_neBot_of_directed' hdir fun a => Filter.principal_neBot_iff.mpr (hS a)
  let U : Ultrafilter I := Ultrafilter.of (⨅ a, Filter.principal (S a))
  have hU : ∀ a : R, a ∉ y → ∀ᶠ x in (U : Filter I), a ∉ x.1.asIdeal := fun a ha =>
    Ultrafilter.of_le _ (Filter.mem_iInf_of_mem ⟨a, ha⟩ (Filter.mem_principal_self _))

  have hid : ∀ i : I, ∃ (e : ℕ) (ψ : Localization.AtPrime i.1.asIdeal →+*
      MvPowerSeries (Fin h ⊕ Fin e) i.1.asIdeal.ResidueField),
      LocalInvariant.IsLocalCompletion ψ ∧
      (∀ j, ψ (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j)) = MvPowerSeries.X (Sum.inl j)) ∧
      ringKrullDim (Localization.AtPrime i.1.asIdeal) = ((h + e : ℕ) : WithBot ℕ∞) :=
    fun i => excGeneric_exists_identification hR y z hyz hh hC i.1.asIdeal i.2.1
  choose e ψ hψc hψz hψd using hid
  have heN : ∀ i : I, h + e i ≤ N - 1 := by
    intro i
    have h2 := i.2.2.1
    rw [hψd i] at h2
    exact_mod_cast h2
  obtain ⟨e₀, -, he₀⟩ := genericity_eventually_eq_of_finite U (f := e) (S := Set.Iic N)
    (Set.finite_Iic N) (Filter.Eventually.of_forall fun i => by
      show e i ≤ N
      have := heN i
      omega)
  obtain ⟨i₁, hi₁⟩ := he₀.exists
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : h + e₀ + 1 ≤ N := by
    have := heN i₁
    rw [hi₁] at this
    omega

  let ψ' : ∀ i : I, Localization.AtPrime i.1.asIdeal →+*
      MvPowerSeries (Fin h ⊕ Fin e₀) i.1.asIdeal.ResidueField := fun i =>
    if hi : e i = e₀ then hi ▸ ψ i else MvPowerSeries.C.comp (IsLocalRing.residue _)
  have htr : ∀ i : I, ∀ (m : ℕ) (hm : e i = m),
      LocalInvariant.IsLocalCompletion (hm ▸ ψ i) ∧
      (∀ j, (hm ▸ ψ i) (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j)) =
        MvPowerSeries.X (Sum.inl j)) ∧
      (F.map ((hm ▸ ψ i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))).inv g =
        (F.map ((ψ i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))).inv g := by
    intro i m hm
    subst hm
    exact ⟨hψc i, hψz i, rfl⟩
  have hψ' : ∀ᶠ i in (U : Filter I), LocalInvariant.IsLocalCompletion (ψ' i) ∧
      ∀ j, ψ' i (algebraMap R (Localization.AtPrime i.1.asIdeal) (z j)) =
        MvPowerSeries.X (Sum.inl j) := by
    filter_upwards [he₀] with i hi
    simp only [ψ', dif_pos hi]
    exact ⟨(htr i e₀ hi).1, (htr i e₀ hi).2.1⟩
  have hKp : ∀ i : I, CharP i.1.asIdeal.ResidueField p := fun i => by
    have h0 := congrArg (algebraMap R i.1.asIdeal.ResidueField) (CharP.cast_eq_zero R p)
    rw [map_natCast, map_zero] at h0
    exact (CharP.charP_iff_prime_eq_zero hp).mpr h0
  have hinvx : ∀ᶠ i in (U : Filter I),
      (F.map ((ψ' i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal)))).inv g <
        ENNReal.ofReal (excInvAtPrime F g y).toReal := by
    rw [ENNReal.ofReal_toReal hinv]
    filter_upwards [he₀] with i hi
    simp only [ψ', dif_pos hi]
    rw [(htr i e₀ hi).2.2, ← excInvAtPrime_eq_of_isLocalCompletion' F g i.1.asIdeal (ψ i) (hψc i)]
    exact i.2.2.2
  obtain ⟨Φ, hΦ⟩ := ultraproduct_exists_powerSeriesHom (U := U)
    (K := fun i : I => i.1.asIdeal.ResidueField) (Fin h ⊕ Fin e₀)
  have hV : Fintype.card (Fin h ⊕ Fin e₀) ≤ N := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hlim := genericity_inv_ultraproduct_lt U F g hg hV
    (fun i => (ψ' i).comp (algebraMap R (Localization.AtPrime i.1.asIdeal))) hΦ _ hinvx
  obtain ⟨n, ψy, hψy, hle⟩ := excGeneric_exists_tay hR y z hyz hh hC hinf F g hg U
    (fun i : I => i.1) (fun i => i.2.1) hU hN1 ψ' hψ' Φ hΦ
  have hy1 : excInvAtPrime F g y ≤
      (F.map (ψy.comp (algebraMap R (Localization.AtPrime y)))).inv g :=
    iInf_le_of_le n (iInf_le_of_le ψy (iInf_le_of_le hψy le_rfl))
  rw [ENNReal.ofReal_toReal hinv] at hlim
  exact lt_irrefl _ ((hy1.trans hle).trans_lt hlim)

end Excellent

end LargeCharacteristic

end
