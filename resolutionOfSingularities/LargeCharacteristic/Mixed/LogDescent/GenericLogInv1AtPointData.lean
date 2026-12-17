import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Mixed.LogDescent.GenericLogSpread
import LargeCharacteristic.Mixed.LogDescent.Steps
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.AwayToCompletion
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1ConeKer
import LargeCharacteristic.Mixed.LogDescent.PowerSeriesSum
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1PolyCompletion
import LargeCharacteristic.Mixed.LogDescent.EvalZeroAway
import LargeCharacteristic.Mixed.LogDescent.HeightEvalZero
import LargeCharacteristic.Excellent.GenericParts
import LargeCharacteristic.Foundations.CoefficientFields
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Mixed.LogGerm.BasicMu
import LargeCharacteristic.Mixed.LogDescent.GenericLogInv1AtPointSys

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

theorem genericLogInv1AtPointData_ringChar {p₀ d : ℕ} {B : Type u} [CommRing B] {ι : Type} [Fintype ι] (e : ι → B)
    (q z : Ideal B) [q.IsPrime] [z.IsPrime] (hqz : q ≤ z) [IsNoetherianRing (Localization.AtPrime z)]
    (hq : LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
    (hz : LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) :
    ringChar (ResidueField (logCompletion (Localization.AtPrime z))) =
      ringChar (ResidueField (Localization.AtPrime q)) := by
  rw [(logLocal_completion_isLogGerm hz).2]
  have hp := hq.prime_residueChar
  obtain ⟨j⟩ := hq.nonempty
  have h1 : ((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : Localization.AtPrime q) ∈
      maximalIdeal (Localization.AtPrime q) :=
    (Ideal.span_singleton_le_iff_mem _).2 (hq.mem_maximalIdeal j) (hq.residueChar_mem j)
  have h2 : ((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : B) ∈ q := by
    rw [← map_natCast (algebraMap B (Localization.AtPrime q))] at h1
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).1 h1
  have h3 : ((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : Localization.AtPrime z) ∈
      maximalIdeal (Localization.AtPrime z) := by
    rw [← map_natCast (algebraMap B (Localization.AtPrime z))]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z _).2 (hqz h2)
  have h4 : ((ringChar (ResidueField (Localization.AtPrime q)) : ℕ) : ResidueField (Localization.AtPrime z)) = 0 := by
    rw [← map_natCast (residue (Localization.AtPrime z)), residue_eq_zero_iff]
    exact h3
  exact CharP.ringChar_of_prime_eq_zero hp h4

theorem genericLogInv1AtPointData_cancel (n f : ℕ) (X : WithBot ℕ∞)
    (h : ((n : ℕ∞) : WithBot ℕ∞) + X = ((n : ℕ∞) : WithBot ℕ∞) + ((f : ℕ∞) : WithBot ℕ∞)) :
    X = ((f : ℕ∞) : WithBot ℕ∞) := by
  induction X using WithBot.recBotCoe with
  | bot =>
    rw [← WithBot.coe_add] at h
    exact absurd h (WithBot.bot_ne_coe)
  | coe k =>
    induction k using ENat.recTopCoe with
    | top =>
      exfalso
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
      simp at h
      exact absurd h.symm (ENat.coe_ne_top _)
    | coe k =>
      rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_inj] at h
      norm_cast at h ⊢
      omega

theorem genericLogInv1AtPointData_map_maximalIdeal {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) :
    (maximalIdeal R).map f = maximalIdeal S := by
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf (maximalIdeal.isMaximal R) with h | h
  · exfalso
    have h1 : (1 : S) ∈ (maximalIdeal R).map f := h ▸ Submodule.mem_top
    obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective f hf).1 h1
    have hker : x - 1 ∈ maximalIdeal R := by
      have hk : x - 1 ∈ RingHom.ker f := by rw [RingHom.mem_ker, map_sub, hx1, map_one, sub_self]
      have hne : RingHom.ker f ≠ ⊤ := RingHom.ker_ne_top f
      exact IsLocalRing.le_maximalIdeal hne hk
    have : (1 : R) ∈ maximalIdeal R := by
      have := (maximalIdeal R).sub_mem hx hker
      simp at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  · exact IsLocalRing.eq_maximalIdeal h

theorem genericLogInv1AtPointData_isLocalCompletion_comp {A A' C : Type*} [CommRing A] [IsLocalRing A]
    [CommRing A'] [IsLocalRing A'] [CommRing C] [IsLocalRing C] {ψ : A' →+* C}
    (hψ : LocalInvariant.IsLocalCompletion ψ) (α : A ≃+* A') :
    LocalInvariant.IsLocalCompletion (ψ.comp α.toRingHom) := by
  have h1 : (maximalIdeal A').comap α.toRingHom = (maximalIdeal A').map α.symm.toRingHom :=
    (Ideal.map_symm α).symm
  have hm : (maximalIdeal A').comap α.toRingHom = maximalIdeal A := by
    rw [h1]
    exact genericLogInv1AtPointData_map_maximalIdeal _ α.symm.surjective
  refine ⟨hψ.isAdicComplete, fun k => ?_, fun k => ?_⟩
  · rw [← Ideal.comap_comap, hψ.comap_pow k]
    have h2 : (maximalIdeal A' ^ k).comap α.toRingHom = (maximalIdeal A' ^ k).map α.symm.toRingHom :=
      (Ideal.map_symm α).symm
    rw [h2, Ideal.map_pow, ← hm, h1]
  · intro y
    obtain ⟨x, hx⟩ := hψ.surjective_mod_pow k y
    refine ⟨α.symm x, ?_⟩
    simpa using hx

private theorem genericLogInv1AtPointData_factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {k n : ℕ}
    (hle : k ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I k x := by
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq]
  have h := SModEq.sub_mem.1 (s.2 hle)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at h
  rw [← neg_sub]
  exact neg_mem h

private theorem genericLogInv1AtPointData_eq_of_mk {B : Type*} [CommRing B] (I : Ideal B) (hH : IsHausdorff I B)
    {x y : B} (h : ∀ n, Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) : x = y := by
  rw [← sub_eq_zero]
  refine hH.haus _ fun n => ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, h n, sub_self]

private def genericLogInv1AtPointData_lvl {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    {f : A →+* B} (hf : LocalInvariant.IsLocalCompletion f) (n : ℕ) :
    A ⧸ maximalIdeal A ^ n ≃+* B ⧸ maximalIdeal B ^ n :=
  RingEquiv.ofBijective (Ideal.quotientMap _ f (hf.comap_pow n).ge)
    ⟨Ideal.quotientMap_injective' (hf.comap_pow n).le, fun y => by
      obtain ⟨a, ha⟩ := hf.surjective_mod_pow n y
      exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact ha⟩⟩

private theorem genericLogInv1AtPointData_lvl_mk {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] {f : A →+* B} (hf : LocalInvariant.IsLocalCompletion f) (n : ℕ) (a : A) :
    genericLogInv1AtPointData_lvl hf n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) :=
  rfl

theorem genericLogInv1AtPointData_completion_equiv {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] {f : A →+* B} (hf : LocalInvariant.IsLocalCompletion f) :
    ∃ e : AdicCompletion (maximalIdeal A) A ≃+* B, ∀ a, e (algebraMap A _ a) = f a := by
  have := hf.isAdicComplete
  set L := genericLogInv1AtPointData_lvl hf with hL
  have hLmk : ∀ n a, L n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := fun n a =>
    genericLogInv1AtPointData_lvl_mk hf n a
  have hcompΨ : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow (maximalIdeal A) hle).comp
      (((L n).symm : B ⧸ maximalIdeal B ^ n →+* A ⧸ maximalIdeal A ^ n).comp (Ideal.Quotient.mk _)) =
      ((L k).symm : B ⧸ maximalIdeal B ^ k →+* A ⧸ maximalIdeal A ^ k).comp (Ideal.Quotient.mk _) := by
    intro k n hle
    refine RingHom.ext fun b => ?_
    obtain ⟨a, ha⟩ := hf.surjective_mod_pow n b
    simp only [RingHom.comp_apply] at ha
    have h1 : (L n).symm (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq, hLmk]
      exact ha.symm
    have hb : Ideal.Quotient.mk (maximalIdeal B ^ k) b = Ideal.Quotient.mk _ (f a) := by
      rw [Ideal.Quotient.eq] at ha ⊢
      rw [← neg_sub]
      exact neg_mem (Ideal.pow_le_pow_right hle ha)
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
    rw [h1, hb, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, eq_comm, RingEquiv.symm_apply_eq, hLmk]
  have hcompΦ : ∀ {k n : ℕ} (hle : k ≤ n), (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp
      (((L n) : A ⧸ maximalIdeal A ^ n →+* B ⧸ maximalIdeal B ^ n).comp
        (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom) =
      ((L k) : A ⧸ maximalIdeal A ^ k →+* B ⧸ maximalIdeal B ^ k).comp
        (AdicCompletion.evalₐ (maximalIdeal A) k).toRingHom := by
    intro k n hle
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← genericLogInv1AtPointData_factorPow_evalₐ (maximalIdeal A) hle x]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal A) n x)
    rw [← ha, hLmk, Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.Quotient.factorPow,
      Ideal.Quotient.factor_mk, hLmk]
  let Ψ : B →+* AdicCompletion (maximalIdeal A) A :=
    AdicCompletion.liftRingHom (maximalIdeal A)
      (fun n => ((L n).symm : B ⧸ maximalIdeal B ^ n →+* A ⧸ maximalIdeal A ^ n).comp (Ideal.Quotient.mk _))
      hcompΨ
  let Φ : AdicCompletion (maximalIdeal A) A →+* B :=
    IsAdicComplete.liftRingHom (maximalIdeal B)
      (fun n => ((L n) : A ⧸ maximalIdeal A ^ n →+* B ⧸ maximalIdeal B ^ n).comp
        (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom) hcompΦ
  have hΨ : ∀ n b, AdicCompletion.evalₐ (maximalIdeal A) n (Ψ b) = (L n).symm (Ideal.Quotient.mk _ b) :=
    fun n b => AdicCompletion.evalₐ_liftRingHom (maximalIdeal A) _ hcompΨ n b
  have hΦ : ∀ n x, Ideal.Quotient.mk (maximalIdeal B ^ n) (Φ x) =
      L n (AdicCompletion.evalₐ (maximalIdeal A) n x) :=
    fun n x => IsAdicComplete.mk_liftRingHom (maximalIdeal B) _ hcompΦ n x
  have hH : IsHausdorff (maximalIdeal B) B := hf.isAdicComplete.toIsHausdorff
  have h1 : ∀ x, Ψ (Φ x) = x := fun x => AdicCompletion.ext_evalₐ fun n => by
    rw [hΨ, hΦ, RingEquiv.symm_apply_apply]
  have h2 : ∀ b, Φ (Ψ b) = b := fun b =>
    genericLogInv1AtPointData_eq_of_mk _ hH fun n => by rw [hΦ, hΨ, RingEquiv.apply_symm_apply]
  refine ⟨RingEquiv.ofRingHom Φ Ψ (RingHom.ext h2) (RingHom.ext h1), fun a => ?_⟩
  show Φ _ = _
  refine genericLogInv1AtPointData_eq_of_mk _ hH fun n => ?_
  rw [hΦ, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalₐ_of, hLmk]

theorem genericLogInv1AtPointData_quotient_completion {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (I : Ideal O) [IsLocalRing (O ⧸ I)] (K : Ideal (AdicCompletion (maximalIdeal O) O))
    (hK : I.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) = K) :
    ∃ Ψ : AdicCompletion (maximalIdeal (O ⧸ I)) (O ⧸ I) ≃+* (AdicCompletion (maximalIdeal O) O ⧸ K),
      ∀ c : O, Ψ (algebraMap (O ⧸ I) _ (Ideal.Quotient.mk I c)) =
        Ideal.Quotient.mk K (algebraMap O _ c) := by
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (maximalIdeal O) (maximalIdeal (O ⧸ I))
    (genericLogInv1AtPointData_map_maximalIdeal _ Ideal.Quotient.mk_surjective)
  have hK' : (RingHom.ker (Ideal.Quotient.mk I)).map (algebraMap O (AdicCompletion (maximalIdeal O) O)) = K := by
    rw [Ideal.mk_ker]
    exact hK
  refine ⟨E.symm.trans (Ideal.quotEquivOfEq hK'), fun c => ?_⟩
  rw [RingEquiv.trans_apply, ← hE c, RingEquiv.symm_apply_apply]
  rfl

def genericLogInv1AtPointData_mvPowerSeriesCongr (σ : Type*) {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : MvPowerSeries σ R ≃+* MvPowerSeries σ S :=
  RingEquiv.ofRingHom (MvPowerSeries.map (σ := σ) e.toRingHom) (MvPowerSeries.map (σ := σ) e.symm.toRingHom)
    (by ext φ n; simp) (by ext φ n; simp)

section LocQuot

variable {B : Type u} [CommRing B] (t : B) (P z : Ideal B) [P.IsPrime] [z.IsPrime]

private theorem genericLogInv1AtPointData_powers_unit (htz : t ∉ z) (y : Submonoid.powers t) :
    IsUnit (algebraMap B (Localization.AtPrime z) (y : B)) := by
  obtain ⟨s, hs⟩ := y
  obtain ⟨n, rfl⟩ := hs
  have hmem : t ^ n ∈ z.primeCompl := fun h => htz (Ideal.IsPrime.mem_of_pow_mem inferInstance n h)
  exact IsLocalization.map_units (Localization.AtPrime z) (⟨t ^ n, hmem⟩ : z.primeCompl)

private def genericLogInv1AtPointData_awayToAt (htz : t ∉ z) :
    Localization.Away t →+* Localization.AtPrime z :=
  IsLocalization.lift (M := Submonoid.powers t) (S := Localization.Away t)
    (genericLogInv1AtPointData_powers_unit t z htz)

private theorem genericLogInv1AtPointData_awayToAt_eq (htz : t ∉ z) (b : B) :
    genericLogInv1AtPointData_awayToAt t z htz (algebraMap B (Localization.Away t) b) =
      algebraMap B (Localization.AtPrime z) b :=
  IsLocalization.lift_eq _ b

private theorem genericLogInv1AtPointData_map_le (htz : t ∉ z) :
    P.map (algebraMap B (Localization.Away t)) ≤
      (P.map (algebraMap B (Localization.AtPrime z))).comap (genericLogInv1AtPointData_awayToAt t z htz) := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_map]
  have h : (genericLogInv1AtPointData_awayToAt t z htz).comp (algebraMap B (Localization.Away t)) =
      algebraMap B (Localization.AtPrime z) :=
    RingHom.ext (genericLogInv1AtPointData_awayToAt_eq t z htz)
  rw [h]

private def genericLogInv1AtPointData_chi (htz : t ∉ z) :
    (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) →+*
      (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) :=
  Ideal.quotientMap _ (genericLogInv1AtPointData_awayToAt t z htz) (genericLogInv1AtPointData_map_le t P z htz)

private theorem genericLogInv1AtPointData_chi_algebraMap (htz : t ∉ z) (b : B) :
    genericLogInv1AtPointData_chi t P z htz
        (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b) =
      Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime z) b) := by
  rw [← Ideal.Quotient.mk_algebraMap, genericLogInv1AtPointData_chi, Ideal.quotientMap_mk,
    genericLogInv1AtPointData_awayToAt_eq]

private theorem genericLogInv1AtPointData_chi_injective (hPz : P ≤ z) (htz : t ∉ z) :
    Function.Injective (genericLogInv1AtPointData_chi t P z htz) := by
  rw [RingHom.injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  obtain ⟨⟨b0, s⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t) b
  simp only at hb
  rw [genericLogInv1AtPointData_chi, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem] at hv
  have h1 : genericLogInv1AtPointData_awayToAt t z htz b * algebraMap B (Localization.AtPrime z) (s : B) =
      algebraMap B (Localization.AtPrime z) b0 := by
    have := congrArg (genericLogInv1AtPointData_awayToAt t z htz) hb
    rwa [map_mul, genericLogInv1AtPointData_awayToAt_eq, genericLogInv1AtPointData_awayToAt_eq] at this
  have h2 : algebraMap B (Localization.AtPrime z) b0 ∈ P.map (algebraMap B (Localization.AtPrime z)) := by
    rw [← h1]; exact Ideal.mul_mem_right _ _ hv
  have hdisj : Disjoint (z.primeCompl : Set B) (P : Set B) :=
    Set.disjoint_left.mpr fun x hx hxP => hx (hPz hxP)
  have h3 : b0 ∈ P := by
    rw [← IsLocalization.under_map_of_isPrime_disjoint z.primeCompl (Localization.AtPrime z) (inferInstance : P.IsPrime) hdisj]
    exact h2
  have hu : IsUnit (algebraMap B (Localization.Away t) (s : B)) := IsLocalization.map_units _ s
  rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mul_unit_mem_iff_mem _ hu, hb]
  exact Ideal.mem_map_of_mem _ h3

private theorem genericLogInv1AtPointData_chi_isLocalization (hPz : P ≤ z) (htz : t ∉ z)
    [(z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime] :
    let := (genericLogInv1AtPointData_chi t P z htz).toAlgebra
    IsLocalization (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).primeCompl (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) := by
  let := (genericLogInv1AtPointData_chi t P z htz).toAlgebra
  have hcomap := (evalZeroAway_map_quotient t P z hPz htz).2
  have hnot : ∀ b : B, b ∉ z → algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b ∉ z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))) :=
    fun b hb h => hb (by rw [← hcomap]; exact h)
  have hpow : ∀ s : Submonoid.powers t, (s : B) ∉ z := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    exact fun h => htz (Ideal.IsPrime.mem_of_pow_mem inferInstance n h)
  refine (isLocalization_iff _ _).mpr ⟨fun ⟨y, hy⟩ => ?_, fun w => ?_, fun {x y} hxy => ?_⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨b0, s⟩, hb⟩ := IsLocalization.surj (Submonoid.powers t) b
    simp only at hb
    have hb0 : b0 ∉ z := by
      intro h0
      have h1 : algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b0 ∈ z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))) := Ideal.mem_map_of_mem _ h0
      rw [← Ideal.Quotient.mk_algebraMap, ← hb, map_mul, Ideal.Quotient.mk_algebraMap] at h1
      rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h | h
      · exact hy h
      · exact hnot _ (hpow s) h
    have hu : IsUnit (genericLogInv1AtPointData_chi t P z htz (Ideal.Quotient.mk _ b) *
        genericLogInv1AtPointData_chi t P z htz (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) (s : B))) := by
      rw [← map_mul, ← Ideal.Quotient.mk_algebraMap, ← map_mul, hb, Ideal.Quotient.mk_algebraMap,
        genericLogInv1AtPointData_chi_algebraMap]
      exact (IsLocalization.map_units (Localization.AtPrime z) (⟨b0, hb0⟩ : z.primeCompl)).map _
    exact isUnit_of_mul_isUnit_left hu
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨⟨b0, s⟩, hc⟩ := IsLocalization.surj z.primeCompl c
    simp only at hc
    refine ⟨⟨algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b0, ⟨algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) (s : B), hnot _ s.2⟩⟩, ?_⟩
    show Ideal.Quotient.mk _ c * genericLogInv1AtPointData_chi t P z htz (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) (s : B)) =
      genericLogInv1AtPointData_chi t P z htz (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b0)
    rw [genericLogInv1AtPointData_chi_algebraMap, genericLogInv1AtPointData_chi_algebraMap, ← map_mul, hc]
  · exact ⟨1, by rw [genericLogInv1AtPointData_chi_injective t P z hPz htz hxy]⟩

theorem genericLogInv1AtPointData_locQuot (hPz : P ≤ z) (htz : t ∉ z)
    [(z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime] :
    ∃ α : Localization.AtPrime (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) ≃+* (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))),
      ∀ b : B, α (algebraMap _ _ (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b)) =
        Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime z) b) := by
  let := (genericLogInv1AtPointData_chi t P z htz).toAlgebra
  have := genericLogInv1AtPointData_chi_isLocalization t P z hPz htz
  refine ⟨(IsLocalization.algEquiv (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).primeCompl
    (Localization.AtPrime (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))) (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))).toRingEquiv, fun b => ?_⟩
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
  exact genericLogInv1AtPointData_chi_algebraMap t P z htz b

theorem genericLogInv1AtPointData_dim_le [IsNoetherianRing B] (hPz : P ≤ z) (htz : t ∉ z)
    [(z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).IsPrime] {a f d : ℕ}
    (hQ : ringKrullDim (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) = f) (hfa : f + a ≤ d + 1)
    [(Ideal.map ((MvPolynomial.C).comp (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))).IsPrime] :
    ringKrullDim (Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))))) ≤
        ((d + 2 - 1 : ℕ) : WithBot ℕ∞) := by
  obtain ⟨α, -⟩ := genericLogInv1AtPointData_locQuot t P z hPz htz
  have h1 : ringKrullDim (Localization.AtPrime (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))) = f := by
    rw [ringKrullDim_eq_of_ringEquiv α, hQ]
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))] at h1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Ideal.map ((MvPolynomial.C).comp (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
      Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))), ← Ideal.map_map, heightEvalZero_height]
  have h2 : (z.map (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))).height = f := by exact_mod_cast h1
  rw [h2]
  have h3 : d + 2 - 1 = d + 1 := by omega
  rw [h3]
  exact_mod_cast hfa

end LocQuot

theorem genericLogInv1AtPointData_polyCompletion {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
    [IsNoetherianRing A] (z : Ideal B) [(z.map (algebraMap B A)).IsPrime] {a : ℕ} {C : Type u} [CommRing C]
    [IsLocalRing C] (ψ : Localization.AtPrime (z.map (algebraMap B A)) →+* C)
    (hψ : LocalInvariant.IsLocalCompletion ψ) [IsLocalRing (MvPowerSeries (Fin a) C)] :
    ∀ [(Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))).IsPrime],
    ∃ θ : Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z ⊔
        Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) A))) →+* MvPowerSeries (Fin a) C,
      LocalInvariant.IsLocalCompletion θ ∧
      ∀ f : MvPolynomial (Fin a) A, θ (algebraMap _ _ f) =
        (MvPolynomial.map (ψ.comp (algebraMap A (Localization.AtPrime (z.map (algebraMap B A))))) f :
          MvPolynomial (Fin a) C) := by
  have heq : Ideal.map ((MvPolynomial.C).comp (algebraMap B A)) z =
      Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin a) A) (z.map (algebraMap B A)) := by
    rw [Ideal.map_map]
  rw [heq]
  intro _
  exact genericLogInv1PolyCompletion_exists _ ψ hψ

theorem genericLogInv1AtPointData_theta {B : Type u} [CommRing B] [IsNoetherianRing B] (t : B) (P z : Ideal B)
    [P.IsPrime] [z.IsPrime] (hPz : P ≤ z) (htz : t ∉ z) {a : ℕ} [IsLocalRing (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))]
    {C : Type u} [CommRing C] [IsLocalRing C] (Γ : AdicCompletion (maximalIdeal (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))) (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) ≃+* C)
    [(Ideal.map ((MvPolynomial.C).comp (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔ Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))).IsPrime] :
    ∃ (θ : Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔ Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))))) →+* MvPowerSeries (Fin a) C) (φA : (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) →+* C),
      LocalInvariant.IsLocalCompletion θ ∧
      (∀ f : MvPolynomial (Fin a) (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))), θ (algebraMap _ _ f) = (MvPolynomial.map φA f : MvPolynomial (Fin a) C)) ∧
      ∀ b : B, φA (algebraMap B (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) b) =
        Γ (algebraMap (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) _ (Ideal.Quotient.mk _ (algebraMap B (Localization.AtPrime z) b))) := by
  have hzA0 := (evalZeroAway_map_quotient t P z hPz htz).1
  obtain ⟨α, hα⟩ := genericLogInv1AtPointData_locQuot t P z hPz htz
  have hψ : LocalInvariant.IsLocalCompletion (Γ.toRingHom.comp
      ((algebraMap (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) (AdicCompletion (maximalIdeal (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))) (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))))).comp α.toRingHom)) :=
    Excellent.excGeneric_isLocalCompletion_ringEquiv
      (genericLogInv1AtPointData_isLocalCompletion_comp (LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))) α) Γ
  have : IsNoetherianRing (Localization.Away t) :=
    IsLocalization.isNoetherianRing (Submonoid.powers t) _ inferInstance
  have : IsNoetherianRing (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t))) := inferInstance
  obtain ⟨θ, hθ, hθf⟩ := genericLogInv1AtPointData_polyCompletion (A := (Localization.Away t ⧸ P.map (algebraMap B (Localization.Away t)))) z _ hψ (a := a)
  refine ⟨θ, _, hθ, hθf, fun b => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hα]

set_option maxHeartbeats 1000000 in

theorem genericLogInv1AtPointData_atPoint {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p) {B : Type u} [CommRing B] (hB : IsExcellentRing B)
    {ι : Type} [Fintype ι] (e : ι → B) (q : Ideal B) [q.IsPrime]
    (hq : LogLocal p₀ d (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
    (P : Ideal B) [P.IsPrime] (hPq : P ≤ q) {m a f : ℕ} (x' : Fin m → B) (Y' : Fin a → B)
    (u : Fin f → Localization.AtPrime q) (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hLq : IsLogLift (logOIdeal gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
      (logOCentre gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) (fun j => algebraMap B _ (e j))
      (logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)))
      (fun i => algebraMap B (Localization.AtPrime q) (x' i)) (fun j => algebraMap B (Localization.AtPrime q) (Y' j)) u w)
    (hμε : 1 < logOMu (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ∧
      logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) ≠ 0)
    (t : B) (htq : t ∉ q) [(P.map (algebraMap B (Localization.Away t))).IsPrime] (Ng : ℕ) (hN : 0 < Ng) (nYg : Fin a → ℕ) (hnY : ∀ j, (nYg j : ℚ) = Ng * w j) (nEι : ι → ℕ)
    (hnE : ∀ j, 0 < nEι j ∧ (Ng : ℚ) * logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j)) j ≤ nEι j)
    (hzs : ∀ (z : Ideal B) [z.IsPrime], q ≤ z → t ∉ z →
        (∀ i, ∃ (n : ℕ) (c : ℕ → Localization.AtPrime z), 1 ≤ n ∧
          (∀ l : ℕ, c l ∈ logMonomialIdeal (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) w
            (fun j => algebraMap B (Localization.AtPrime z) (e j))
            (logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) (l : ℝ)) ∧
          algebraMap B (Localization.AtPrime z) (x' i) ^ n +
            ∑ l ∈ Finset.Icc 1 n, c l * algebraMap B (Localization.AtPrime z) (x' i) ^ (n - l) = 0) ∧
        logGenSpread_centreAt z x' Y' e = P.map (algebraMap B (Localization.AtPrime z)) ∧
        (logGenSpread_centreAt z x' Y' e).IsPrime ∧
        (logGenSpread_centreAt z x' Y' e).height = ((a + Fintype.card ι : ℕ) : ℕ∞) ∧
        IsRegularLocalRing (Localization.AtPrime z ⧸ logGenSpread_centreAt z x' Y' e))
    (hker : logConeKer (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) = P.map (algebraMap B (Localization.Away t)))
    [IsDomain (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))]
    (hfin : letI := (logConeMap (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))).toModule;
      Module.Finite (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
        (logGr (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))))
    (Fg : MonicSystem (MvPolynomial (LogConeVar a (fun k => nEι ((Fintype.equivFin ι).symm k))) (logConeBase (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)))) (Fin m))
    (hFg : IsLogConeSystem (fun i => algebraMap B (Localization.Away t) (x' i)) (fun j => algebraMap B (Localization.Away t) (Y' j)) (fun k => algebraMap B (Localization.Away t) (e ((Fintype.equivFin ι).symm k))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)) Fg) :
    ∀ (z : Ideal B) [z.IsPrime] [IsNoetherianRing (Localization.AtPrime z)], q ≤ z → t ∉ z →
      LogLocal p₀ d (Localization.AtPrime z) (fun j => algebraMap B _ (e j)) →
      ∀ (_ : (Ideal.map ((MvPolynomial.C).comp (algebraMap B ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t)))))).IsPrime),
        ringKrullDim (Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
              Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))))) ≤ ((d + 2 - 1 : ℕ) : WithBot ℕ∞) ∧
          ∃ (f : ℕ) (x : Fin m → logCompletion (Localization.AtPrime z)) (Y : Fin a → logCompletion (Localization.AtPrime z))
            (u : Fin f → logCompletion (Localization.AtPrime z)) (N : ℕ) (nY : Fin a → ℕ)
            (nE : Fin (Fintype.card ι) → ℕ) (w : Fin a → ℚ)
            (_ : IsDomain (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              N nY nE))
            (Fz : MonicSystem (MvPolynomial (LogConeVar a nE)
              (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)) (Fin m))
            (_ : IsLocalRing (MvPowerSeries (Fin a)
              (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)))
            (θ : Localization.AtPrime (Ideal.map ((MvPolynomial.C).comp (algebraMap B ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t))))) z ⊔
                Ideal.span (Set.range (MvPolynomial.X : Fin a → MvPolynomial (Fin a) ((Localization.Away t) ⧸ P.map (algebraMap B (Localization.Away t)))))) →+*
              MvPowerSeries (Fin a)
                (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE)),
            IsLogConeData (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              p₀ (d + 2) x Y u N nY nE ∧
            IsLogConeSystem x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE Fz ∧
            (∀ j, 0 < nE j) ∧ (∀ j, w j = (nY j : ℚ) / N) ∧ (∀ j, 0 < w j ∧ w j ≤ 1) ∧
            (z = q → IsLogConeSetting (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
              gau p₀ (d + 2) x Y u w N nY nE) ∧
            ringChar (ResidueField (logCompletion (Localization.AtPrime z))) = ringChar (ResidueField (Localization.AtPrime q)) ∧
            LocalInvariant.IsLocalCompletion θ ∧
            (Fg.map (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (Ideal.quotEquivOfEq hker).toRingHom)
          (Sum.elim (fun j => MvPolynomial.X j) (fun _ => 0)))).map (θ.comp (algebraMap _ _)) =
              Fz.map (logConeRestrict x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j)))
                N nY nE) ∧
            ∃ (κ : Type u) (_ : Field κ) (τ : Type) (_ : Fintype τ),
              Nonempty (MvPowerSeries (Fin a)
                (logConeBase x Y (logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) N nY nE) ≃+*
                  MvPowerSeries τ κ)  := by
  intro z _ _ hqz htz hzL hzA
  have hBn : IsNoetherianRing B := hB.1
  have := hzL.isDomain
  have hcat : IsCatenaryRing (Localization.AtPrime z) := hzL.excellent.2.2.2 (Localization.AtPrime z)
  have hPz : P ≤ z := hPq.trans hqz
  have hzA0 := (evalZeroAway_map_quotient t P z hPz htz).1
  obtain ⟨φ, hφc, hφf⟩ := awayToCompletion_exists_flat t z htz
  have hK := genericLogInv1AtPointSys_coneKer_eq t P z hPz htz e x' Y' Ng nYg nEι hker φ hφc hφf
  have hK' := genericLogInv1AtPointSys_coneKer_comap t P z hPz htz e x' Y' Ng nYg nEι hker φ hφc hφf
  obtain ⟨heqnz, hcz, hcprime, hcht, hcreg⟩ := hzs z hqz htz
  rw [logGenSpread_centreAt_eq_span] at hcz hcprime hcht hcreg
  have := hcprime
  have := hcreg
  obtain ⟨f', u', hspan', hdim'⟩ := logGenSpread_params hcat (Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪ Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j)))
  rw [hcht] at hdim'

  have hdimz : ringKrullDim (Localization.AtPrime z) = ((a + f' + Fintype.card ι : ℕ) : WithBot ℕ∞) := by
    rw [hdim']
    push_cast
    ring
  have hm' : Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪ Set.range u' ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j))) = maximalIdeal (Localization.AtPrime z) := by
    rw [← hspan', Set.union_right_comm]

  have hQdim : ringKrullDim (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) = ((f' : ℕ∞) : WithBot ℕ∞) := by
    have h1 := logBasicMu_height_add_ringKrullDim hcat (Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪
      Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪ Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j))))
    rw [hcht, hdim'] at h1
    rw [hcz] at h1
    exact genericLogInv1AtPointData_cancel _ _ _ h1
  have hPne : P.map (algebraMap B (Localization.AtPrime z)) ≠ ⊤ := by
    rw [← hcz]; exact Ideal.IsPrime.ne_top inferInstance
  have : Nontrivial (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) := Ideal.Quotient.nontrivial_iff.mpr hPne
  have : IsLocalRing (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

  have hp := hzL.prime_residueChar
  have : Fact (ringChar (ResidueField (Localization.AtPrime z))).Prime := ⟨hp⟩
  obtain ⟨j₀⟩ := hzL.nonempty
  have hpP : ((ringChar (ResidueField (Localization.AtPrime z)) : ℕ) : (Localization.AtPrime z)) ∈ P.map (algebraMap B (Localization.AtPrime z)) := by
    rw [← hcz]
    refine (Ideal.span_singleton_le_iff_mem _).2 ?_ (hzL.residueChar_mem j₀)
    exact Ideal.subset_span (Or.inr ⟨j₀, rfl⟩)
  have : CharP (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) (ringChar (ResidueField (Localization.AtPrime z))) := by
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk (P.map (algebraMap B (Localization.AtPrime z))))]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpP

  have hu'm : ∀ k, u' k ∈ maximalIdeal (Localization.AtPrime z) := fun k => by
    rw [← hspan']; exact Ideal.subset_span (Or.inr ⟨k, rfl⟩)
  have hQspan : Ideal.span (Set.range (fun k => Ideal.Quotient.mk (P.map (algebraMap B (Localization.AtPrime z))) (u' k))) =
      maximalIdeal (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [← genericLogInv1AtPointData_map_maximalIdeal _ Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ (hu'm k)
    · rw [← genericLogInv1AtPointData_map_maximalIdeal _ Ideal.Quotient.mk_surjective, ← hspan', Ideal.map_span,
        Ideal.span_le]
      rintro _ ⟨v, hv, rfl⟩
      rcases hv with hv | ⟨k, rfl⟩
      · have : Ideal.Quotient.mk (P.map (algebraMap B (Localization.AtPrime z))) v = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, ← hcz]
          exact Ideal.subset_span hv
        rw [SetLike.mem_coe, this]
        exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨k, rfl⟩
  have hQdim' : ringKrullDim (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) = (f' : WithBot ℕ∞) := by
    rw [hQdim]; rfl
  obtain ⟨ψ₁, hψ₁, -⟩ := Excellent.excGeneric_completion_ident (p := ringChar (ResidueField (Localization.AtPrime z)))
    (O := (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))) _ hQspan hQdim'
  obtain ⟨e₁, -⟩ := genericLogInv1AtPointData_completion_equiv hψ₁

  obtain ⟨Ψ, hΨ⟩ := genericLogInv1AtPointData_quotient_completion (P.map (algebraMap B (Localization.AtPrime z))) _ hK.symm
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AdicCompletion (maximalIdeal (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))) (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) ≃+* logConeBase (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i))) (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j))) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k)),
      ∀ c : (Localization.AtPrime z), Γ (algebraMap (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))) _ (Ideal.Quotient.mk _ c)) =
        Ideal.Quotient.mk _ (algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) c) := ⟨Ψ, hΨ⟩
  have : Nontrivial (logConeBase (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i))) (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j))) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))) := Γ.symm.toEquiv.nontrivial
  have : IsLocalRing (logConeBase (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i))) (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j))) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))) := IsLocalRing.of_surjective' Γ.toRingHom Γ.surjective
  have : IsDomain (MvPowerSeries (Fin f') (ResidueField (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))))) :=
    (mvPowerSeries_isRegularLocalRing_isDomain (k := ResidueField (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))) (Fin f')).2.1
  have hdomz : IsDomain (logConeBase (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i))) (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j))) (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j))) Ng nYg (fun k => nEι ((Fintype.equivFin ι).symm k))) :=
    Function.Injective.isDomain ((Γ.symm.trans e₁).toRingHom) (Γ.symm.trans e₁).injective

  obtain ⟨θ, φA, hθ, hθf, hφAB⟩ := genericLogInv1AtPointData_theta t P z hPz htz (a := a) Γ
  have hφA : ∀ b : Localization.Away t, φA (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (φ b) := by
    have h := IsLocalization.ringHom_ext (Submonoid.powers t)
      (j := φA.comp (Ideal.Quotient.mk (P.map (algebraMap B (Localization.Away t)))))
      (k := (Ideal.Quotient.mk _).comp φ) (RingHom.ext fun b => ?_)
    · exact fun b => RingHom.congr_fun h b
    simp only [RingHom.comp_apply]
    have hb := RingHom.congr_fun hφc b
    simp only [RingHom.comp_apply] at hb
    rw [Ideal.Quotient.mk_algebraMap, hφAB, hb]
    exact hΓ _
  obtain ⟨Fz, hFz, hsys⟩ := genericLogInv1AtPointSys_exists t P e x' Y' Ng nYg nEι hker hfin Fg hFg φ hφf
    (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i)))
    (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j)))
    (logOFamily (Localization.AtPrime z) (fun j => algebraMap B (Localization.AtPrime z) (e j)))
    (fun i => by have h := RingHom.congr_fun hφc (x' i); simp only [RingHom.comp_apply] at h; exact h.symm)
    (fun j => by have h := RingHom.congr_fun hφc (Y' j); simp only [RingHom.comp_apply] at h; exact h.symm)
    (fun k => by
      have h := RingHom.congr_fun hφc (e ((Fintype.equivFin ι).symm k))
      simp only [RingHom.comp_apply] at h
      exact h.symm) hK' θ φA hφA hθf

  have hu : ∃ (f₁ : ℕ) (u₁ : Fin f₁ → (Localization.AtPrime z)),
      Ideal.span (Set.range (fun i => algebraMap B (Localization.AtPrime z) (x' i)) ∪ Set.range (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) ∪
        Set.range u₁ ∪ Set.range (fun j => algebraMap B (Localization.AtPrime z) (e j))) = maximalIdeal (Localization.AtPrime z) ∧
      ringKrullDim (Localization.AtPrime z) = ((a + f₁ + Fintype.card ι : ℕ) : WithBot ℕ∞) ∧
      (z = q → IsLogGermLift (e := logOFamily (Localization.AtPrime z) (fun j => algebraMap B _ (e j))) gau
        (fun i => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (x' i)))
        (fun j => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (algebraMap B (Localization.AtPrime z) (Y' j)))
        (fun k => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (u₁ k)) w) := by
    by_cases hzq : z = q
    · subst hzq
      exact ⟨f, u, hLq.2.1, hLq.2.2.1, fun _ =>
        (logLift_of_isLogLift gau hg _ hq hμε.1 hμε.2 _ _ u w hLq).1⟩
    · exact ⟨f', u', hm', hdimz, fun h => absurd h hzq⟩
  obtain ⟨f₁, u₁, hm₁, hdim₁, hlift₁⟩ := hu
  have hdata := logGenSpread_isLogConeData hzL (fun i => algebraMap B (Localization.AtPrime z) (x' i))
    (fun j => algebraMap B (Localization.AtPrime z) (Y' j)) u₁ w
    (logOWeights gau (Localization.AtPrime q) (fun j => algebraMap B _ (e j))) hm₁ hdim₁ hw heqnz Ng hN nYg hnY nEι hnE
  have hweq : ∀ j, w j = (nYg j : ℚ) / Ng := fun j => by
    rw [hnY j]
    field_simp
  have hfa : f' + a ≤ d + 1 := by
    have h1 := hzL.dim_le
    rw [hdimz] at h1
    have h2 : a + f' + Fintype.card ι ≤ d + 1 := by exact_mod_cast h1
    omega
  refine ⟨genericLogInv1AtPointData_dim_le t P z hPz htz (f := f') hQdim' hfa, f₁, _, _,
    fun k => algebraMap (Localization.AtPrime z) (logCompletion (Localization.AtPrime z)) (u₁ k), Ng, nYg, _, w, hdomz, Fz, inferInstance, θ,
    hdata, hFz, fun k => (hnE _).1, hweq, hw, fun hzq => ⟨hdata, hlift₁ hzq, hweq⟩,
    genericLogInv1AtPointData_ringChar e q z hqz hq hzL, hθ, hsys, ResidueField (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z))), inferInstance,
    Fin a ⊕ Fin f', inferInstance,
    ⟨(genericLogInv1AtPointData_mvPowerSeriesCongr (Fin a) (Γ.symm.trans e₁)).trans
      (powerSeriesSumEquiv (Fin a) (Fin f') (ResidueField (Localization.AtPrime z ⧸ P.map (algebraMap B (Localization.AtPrime z)))))⟩⟩

end LargeCharacteristic.Mixed

end
