import LargeCharacteristic.Mixed.LogDescent.GenericLogDefs
import LargeCharacteristic.Mixed.LogDescent.Completion
import LargeCharacteristic.Mixed.LogDescent.FormalFibreSep
import LargeCharacteristic.Mixed.LogGerm.Special
import LargeCharacteristic.Excellent.UnmixedAux
import LargeCharacteristic.Excellent.Unmixed
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Excellent.FormalFibre
import LargeCharacteristic.Mixed.LogGerm.Transport

noncomputable section

universe u

open scoped Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logLocalize_le_sub_iff (x : WithBot ℕ∞) (n k : ℕ) (hk : k ≤ n) :
    x ≤ ((n - k : ℕ) : WithBot ℕ∞) ↔ x + (k : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe c =>
    rw [← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_natCast, ← WithBot.coe_add,
      WithBot.coe_le_coe, WithBot.coe_le_coe]
    induction c using ENat.recTopCoe with
    | top => simp
    | coe m =>
      norm_cast
      omega

theorem logLocalize_dim_quot_prime {R : Type*} [CommRing R] (Q : PrimeSpectrum R) :
    ringKrullDim (R ⧸ Q.asIdeal) = Order.coheight Q := by
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici]
  have : PrimeSpectrum.zeroLocus (R := R) (Q.asIdeal : Set R) = Set.Ici Q := by
    ext z
    simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Set.mem_Ici]
    rfl
  rw [this]

theorem logLocalize_height_add {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] (hc : IsCatenaryRing R) (P : Ideal R) [hP : P.IsPrime] :
    (P.height : WithBot ℕ∞) + ringKrullDim (R ⧸ P) = ringKrullDim R := by
  let x : PrimeSpectrum R := ⟨P, hP⟩
  refine le_antisymm ?_ ?_
  · have h1 : ringKrullDim (R ⧸ P) = Order.coheight x := logLocalize_dim_quot_prime x
    have h2 : P.height = Order.height x := PrimeSpectrum.height_eq_orderHeight x
    rw [h1, h2]
    show ((Order.height x : ℕ∞) : WithBot ℕ∞) + ((Order.coheight x : ℕ∞) : WithBot ℕ∞) ≤
      Order.krullDim (PrimeSpectrum R)
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty, ← WithBot.coe_add]
    exact WithBot.coe_le_coe.mpr (le_iSup (fun a => Order.height a + Order.coheight a) x)
  · have : IsLocalRing (R ⧸ P) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have h := Excellent.unmixedAux_height_le_of_isCatenary hc P (maximalIdeal R)
      (le_maximalIdeal hP.ne_top)
    have hm : (maximalIdeal R).map (Ideal.Quotient.mk P) = maximalIdeal (R ⧸ P) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    rw [hm] at h
    rw [← maximalIdeal_height_eq_ringKrullDim (R := R),
      ← maximalIdeal_height_eq_ringKrullDim (R := R ⧸ P)]
    exact_mod_cast h

theorem logLocalize_dim_quotient_add_le {R : Type*} [CommRing R] (I : Ideal R) (k n : ℕ)
    (hn : ringKrullDim R = n) (hk : k ≤ n)
    (h : ∀ Q : PrimeSpectrum R, I ≤ Q.asIdeal → (Order.coheight Q : WithBot ℕ∞) + k ≤ n) :
    ringKrullDim (R ⧸ I) + k ≤ ringKrullDim R := by
  rw [hn, ← logLocalize_le_sub_iff _ n k hk, ringKrullDim_quotient, Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun a => ?_
  have h1 := Order.coheight_le_coheight_apply_of_strictMono (Subtype.val :
    PrimeSpectrum.zeroLocus (R := R) (I : Set R) → PrimeSpectrum R) (fun _ _ h => h) a
  have hmem : I ≤ a.1.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).mp a.2
  have h2 := (logLocalize_le_sub_iff _ n k hk).mpr (h a.1 hmem)
  exact (WithBot.coe_le_coe.mpr h1).trans h2

theorem logLocalize_card_le_height {p₀ d : ℕ} {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e)
    (J : Finset ι) (q : Ideal O) [hq' : q.IsPrime] (hq : ∀ j ∈ J, e j ∈ q) :
    ((J.card : ℕ) : ℕ∞) ≤ q.height := by
  classical
  have := hO.isDomain
  have hcat : IsCatenaryRing O := hO.excellent.2.2.2 O
  have : IsLocalRing (O ⧸ q) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk q) Ideal.Quotient.mk_surjective
  set E : Ideal O := Ideal.span (Set.range e) with hE
  have hEm : E ≤ maximalIdeal O :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hO.mem_maximalIdeal j)
  have : Nontrivial (O ⧸ E) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hEm)
  have : IsLocalRing (O ⧸ E) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk E) Ideal.Quotient.mk_surjective
  obtain ⟨n, hn⟩ := Excellent.unmixed_exists_nat_dim O
  obtain ⟨a, ha⟩ := Excellent.unmixed_exists_nat_dim (O ⧸ E)
  obtain ⟨b, hb⟩ := Excellent.unmixed_exists_nat_dim (O ⧸ q)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℕ∞) = q.height :=
    ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hq'.ne_top)
  set s : Set (O ⧸ q) := (Ideal.Quotient.mk q) '' (e '' ((Jᶜ : Finset ι) : Set ι)) with hs
  have hs_sub : s ⊆ (maximalIdeal (O ⧸ q) : Set (O ⧸ q)) := by
    rintro _ ⟨_, ⟨j, -, rfl⟩, rfl⟩
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ (hO.mem_maximalIdeal j)
  have h1 := Ideal.height_le_ringKrullDim_quotient_add_encard (p := maximalIdeal (O ⧸ q)) s hs_sub
  rw [maximalIdeal_height_eq_ringKrullDim] at h1
  let f : O →+* (O ⧸ q) ⧸ Ideal.span s := (Ideal.Quotient.mk (Ideal.span s)).comp (Ideal.Quotient.mk q)
  have hf : Function.Surjective f :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hker : ∀ x ∈ E, f x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      by_cases hj : j ∈ J
      · simp [f, Ideal.Quotient.eq_zero_iff_mem.mpr (hq j hj)]
      · show Ideal.Quotient.mk (Ideal.span s) (Ideal.Quotient.mk q (e j)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨e j, ⟨j, by simpa using hj, rfl⟩, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro r x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]
  have h2 := ringKrullDim_le_of_surjective (Ideal.Quotient.lift E f hker)
    (Ideal.Quotient.lift_surjective_of_surjective E hker hf)
  have hsenc : s.encard ≤ ((Fintype.card ι - J.card : ℕ) : ℕ∞) := by
    calc s.encard ≤ (e '' ((Jᶜ : Finset ι) : Set ι)).encard := Set.encard_image_le _ _
      _ ≤ (((Jᶜ : Finset ι) : Set ι)).encard := Set.encard_image_le _ _
      _ = ((Jᶜ : Finset ι).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ = _ := by rw [Finset.card_compl]
  have h3 : ((b : ℕ∞) : WithBot ℕ∞) ≤ (((a + (Fintype.card ι - J.card) : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    calc ((b : ℕ∞) : WithBot ℕ∞) = ringKrullDim (O ⧸ q) := by rw [hb]; rfl
      _ ≤ ringKrullDim ((O ⧸ q) ⧸ Ideal.span s) + (s.encard : WithBot ℕ∞) := h1
      _ ≤ ((a : ℕ∞) : WithBot ℕ∞) + (((Fintype.card ι - J.card : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          add_le_add (h2.trans (by rw [ha]; rfl)) (WithBot.coe_le_coe.mpr hsenc)
      _ = _ := by rw [← WithBot.coe_add]; norm_cast
  have h3' : b ≤ a + (Fintype.card ι - J.card) := by exact_mod_cast h3
  have hf' := logLocalize_height_add hcat q
  rw [← ht, hb, hn] at hf'
  have hf'' : t + b = n := by exact_mod_cast hf'
  have hd := hO.dim_quotient
  rw [ha, hn] at hd
  have hd' : a + Fintype.card ι = n := by exact_mod_cast hd
  have hJ : J.card ≤ Fintype.card ι := Finset.card_le_univ J
  rw [← ht]
  exact_mod_cast (show J.card ≤ t by omega)

theorem logLocalize_logLocal_loc {p₀ d : ℕ} {O : Type u} [CommRing O] [IsLocalRing O]
    {ι : Type} [Fintype ι] {e : ι → O} (hO : LogLocal p₀ d O e) (y : Ideal O) [hy : y.IsPrime]
    (hj : ∃ j, e j ∈ y) : LogLocal p₀ d (Localization.AtPrime y) (logSub e y) := by
  classical
  have := hO.excellent.1
  have := hO.isDomain
  set R := Localization.AtPrime y
  obtain ⟨j₀, hj₀⟩ := hj
  have hmem : ∀ x : O, algebraMap O R x ∈ maximalIdeal R ↔ x ∈ y := fun x =>
    IsLocalization.AtPrime.to_map_mem_maximal_iff R y x
  set p := ringChar (ResidueField O) with hp
  have hpy : ((p : ℕ) : O) ∈ y := by
    have h := hO.residueChar_mem j₀
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
    rw [← hc]
    exact y.mul_mem_left c hj₀
  have hchar : ringChar (ResidueField R) = p := by
    have h0 : ((p : ℕ) : ResidueField R) = 0 := by
      have : ((p : ℕ) : R) ∈ maximalIdeal R := by
        rw [← map_natCast (algebraMap O R)]
        exact (hmem _).mpr hpy
      rw [← map_natCast (residue R)]
      exact (residue_eq_zero_iff _).mpr this
    have hdvd := ringChar.dvd h0
    rcases (Nat.dvd_prime hO.prime_residueChar).mp hdvd with h | h
    · exact absurd h (CharP.ringChar_ne_one)
    · exact h
  refine ⟨inferInstance, Excellent.isExcellentRing_localization y.primeCompl R hO.excellent,
    ?_, ⟨⟨j₀, hj₀⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height y R]
    exact y.height_le_ringKrullDim_of_isPrime.trans hO.dim_le
  · let f : O →+* ResidueField R := (residue R).comp (algebraMap O R)
    have hker : RingHom.ker f = y := by
      ext x
      rw [RingHom.mem_ker]
      show residue R (algebraMap O R x) = 0 ↔ x ∈ y
      rw [residue_eq_zero_iff]
      exact hmem x
    have hinf : Infinite (O ⧸ y) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have hfield : IsField (O ⧸ y) := Finite.isField_of_domain _
      have hmax : y.IsMaximal := Ideal.Quotient.maximal_of_isField y hfield
      have hym : y = maximalIdeal O := IsLocalRing.eq_maximalIdeal hmax
      subst hym
      exact hO.infinite_residueField.not_finite hfin
    exact Infinite.of_injective ((RingHom.kerLift f).comp (Ideal.quotEquivOfEq hker.symm).toRingHom)
      ((RingHom.kerLift_injective f).comp (Ideal.quotEquivOfEq hker.symm).injective)
  · rw [hchar]; exact hO.prime_residueChar
  · rw [hchar]; exact hO.le_residueChar
  · intro j
    rw [hchar]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hO.residueChar_mem j.1)
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap O R c, ?_⟩
    rw [← map_natCast (algebraMap O R), ← hc, map_mul]
    rfl
  · intro j
    exact (hmem _).mpr j.2
  · obtain ⟨n, hn⟩ := Excellent.unmixed_exists_nat_dim R
    set K := Fintype.card {j // e j ∈ y} with hK
    have hcatO : IsCatenaryRing O := hO.excellent.2.2.2 O
    have hcat : IsCatenaryRing R :=
      Excellent.finiteTypeStable_isCatenaryRing_of_isLocalization y.primeCompl hcatO
    have hge : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span (Set.range (logSub e y))) + K := by
      refine (ringKrullDim_le_ringKrullDim_quotient_add_encard (Set.range (logSub e y)) ?_).trans ?_
      · rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
        rintro _ ⟨j, rfl⟩
        exact (hmem _).mpr j.2
      · have hE : (Set.range (logSub e y)).encard ≤ (K : ℕ∞) := by
          calc (Set.range (logSub e y)).encard ≤ (Set.univ : Set {j // e j ∈ y}).encard := by
                rw [← Set.image_univ]; exact Set.encard_image_le _ _
            _ = K := by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
        gcongr
        exact_mod_cast hE
    have hKQ : ∀ Q : PrimeSpectrum R, Ideal.span (Set.range (logSub e y)) ≤ Q.asIdeal →
        ((K : ℕ) : ℕ∞) ≤ Q.asIdeal.height := by
      intro Q hQ
      rw [← IsLocalization.height_under y.primeCompl Q.asIdeal]
      have hcard : (Finset.univ.filter (fun j => e j ∈ y)).card = K := by
        rw [hK, Fintype.card_subtype]
      rw [← hcard]
      refine logLocalize_card_le_height hO _ _ fun j hj => ?_
      have hj' : e j ∈ y := (Finset.mem_filter.mp hj).2
      show algebraMap O R (e j) ∈ Q.asIdeal
      exact hQ (Ideal.subset_span ⟨⟨j, hj'⟩, rfl⟩)
    have hKn : K ≤ n := by
      have hm := hKQ ⟨maximalIdeal R, inferInstance⟩ (Ideal.span_le.mpr (by
        rintro _ ⟨j, rfl⟩; exact (hmem _).mpr j.2))
      have h2 : (maximalIdeal R).height = n := by
        have := hn
        rw [← maximalIdeal_height_eq_ringKrullDim] at this
        exact_mod_cast this
      have : ((K : ℕ) : ℕ∞) ≤ (n : ℕ∞) := h2 ▸ hm
      exact_mod_cast this
    have hle : ringKrullDim (R ⧸ Ideal.span (Set.range (logSub e y))) + K ≤ ringKrullDim R := by
      refine logLocalize_dim_quotient_add_le _ K n hn hKn fun Q hQ => ?_
      have hF := logLocalize_height_add hcat Q.asIdeal
      rw [logLocalize_dim_quot_prime Q, hn] at hF
      rw [← hF, add_comm]
      exact add_le_add (by exact_mod_cast hKQ Q hQ) le_rfl
    exact le_antisymm hle hge

theorem logLocalize_exists_coheight_one {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (y : Ideal O) [hy : y.IsPrime] (hym : y ≠ maximalIdeal O) :
    ∃ y₁ : Ideal O, y₁.IsPrime ∧ y ≤ y₁ ∧ ringKrullDim (O ⧸ y₁) = 1 := by
  let S : Set (Ideal O) := {I | I.IsPrime ∧ y ≤ I ∧ I ≠ maximalIdeal O}
  obtain ⟨y₁, ⟨hp₁, hyy₁, hm₁⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian O O) S ⟨y, hy, le_rfl, hym⟩
  refine ⟨y₁, hp₁, hyy₁, ?_⟩
  let x : PrimeSpectrum O := ⟨y₁, hp₁⟩
  rw [logLocalize_dim_quot_prime x]
  have hlt : y₁ < maximalIdeal O := lt_of_le_of_ne (le_maximalIdeal hp₁.ne_top) hm₁
  have hc : Order.coheight x = 1 := by
    apply le_antisymm
    · rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Order.coheight_le_coe_iff]
      intro z hz
      have hz' : z.asIdeal = maximalIdeal O := by
        by_contra hne
        exact hmax z.asIdeal ⟨z.isPrime, hyy₁.trans hz.le, hne⟩ hz
      have hzmax : IsMax z := by
        intro b _
        show b.asIdeal ≤ z.asIdeal
        rw [hz']
        exact le_maximalIdeal b.isPrime.ne_top
      rw [Order.coheight_eq_zero.mpr hzmax]
      exact zero_lt_one
    · have hnot : ¬ IsMax x := by
        intro h
        have := h (show x ≤ ⟨maximalIdeal O, inferInstance⟩ from hlt.le)
        exact hlt.not_ge this
      exact Order.one_le_iff_pos.mpr (Order.coheight_pos.mpr hnot)
  rw [hc]
  rfl

theorem logLocalize_io_atMaximal {d p₀ : ℕ} (gau : Gauge (d + 2))
    (hmap : LogOMapRingEquivProp.{u} gau p₀) (hre : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] {e : ι → O}
    (hO : LogLocal p₀ d O e) :
    logIoValue (logOMu (Localization.AtPrime (maximalIdeal O)) (logSub e (maximalIdeal O)))
        (logOVal gau (Localization.AtPrime (maximalIdeal O)) (logSub e (maximalIdeal O))) =
      logIoValue (logOMu O e) (logOVal gau O e) := by
  set R := Localization.AtPrime (maximalIdeal O)
  have hunits : (maximalIdeal O).primeCompl ≤ IsUnit.submonoid O := fun x hx =>
    (IsLocalRing.notMem_maximalIdeal.mp hx)
  let φ : O ≃ₐ[O] R := IsLocalization.atUnits O (maximalIdeal O).primeCompl hunits
  have hφ : ∀ x, φ x = algebraMap O R x := fun x => φ.commutes x
  have hall : ∀ j, e j ∈ maximalIdeal O := hO.mem_maximalIdeal
  let σ : {j // e j ∈ maximalIdeal O} ≃ ι := Equiv.subtypeUnivEquiv hall
  have h1 := hmap O R e φ.toRingEquiv hO
  have := hO.nonempty
  have hR : LogLocal p₀ d R (logSub e (maximalIdeal O)) :=
    logLocalize_logLocal_loc hO _ ⟨Classical.arbitrary ι, hall _⟩
  have h2 := hre R (logSub e (maximalIdeal O)) σ.symm hR
  have hfam : (logSub e (maximalIdeal O)) ∘ σ.symm = fun j => φ.toRingEquiv (e j) := by
    funext j
    simp only [Function.comp_apply, AlgEquiv.coe_ringEquiv, hφ]
    rfl
  rw [hfam] at h2
  unfold logIoValue
  rw [← h2.1, ← h2.2.1, h1.1, h1.2.1]

theorem logLocalize_fibre {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsDomain O] (hO : IsExcellentRing O) (hp : (ringChar (ResidueField O)).Prime)
    (y₁ : Ideal O) [hy₁ : y₁.IsPrime] (hpy : ((ringChar (ResidueField O) : ℕ) : O) ∈ y₁)
    (y' : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy' : y' ∈ (y₁.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes) :
    y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y₁ ∧
      ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y') = ringKrullDim (O ⧸ y₁) := by
  classical
  set p := ringChar (ResidueField O) with hpdef
  have : Fact p.Prime := ⟨hp⟩
  have : IsLocalRing (O ⧸ y₁) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk y₁) Ideal.Quotient.mk_surjective
  have : CharP (O ⧸ y₁) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk y₁), Ideal.Quotient.eq_zero_iff_mem]
    exact hpy)
  have hO' : IsExcellentRing (O ⧸ y₁) := ⟨inferInstance, Excellent.gRingStable_quotient y₁ hO.2.1,
    Excellent.finiteTypeStable_jTwo hO.2.2.1, Excellent.finiteTypeStable_universallyCatenary hO.2.2.2⟩
  have hK : (maximalIdeal O).map (Ideal.Quotient.mk y₁) = maximalIdeal (O ⧸ y₁) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk y₁)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ y₁)) hK
  set D := AdicCompletion (maximalIdeal O) O
  set D' := AdicCompletion (maximalIdeal (O ⧸ y₁)) (O ⧸ y₁)
  have : IsNoetherianRing D' := Excellent.completionFacts_isNoetherianRing (O ⧸ y₁)
  have hIy : (RingHom.ker (Ideal.Quotient.mk y₁)).map (algebraMap O D) =
      y₁.map (algebraMap O D) := by
    rw [Ideal.mk_ker]
  let π : D →+* D' := E.toRingHom.comp (Ideal.Quotient.mk _)
  have hπs : Function.Surjective π := E.surjective.comp Ideal.Quotient.mk_surjective
  have hπker : RingHom.ker π = y₁.map (algebraMap O D) := by
    rw [← hIy]
    ext z
    simp [π, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.rfl
  have hπalg : ∀ o : O, π (algebraMap O D o) =
      algebraMap (O ⧸ y₁) D' (Ideal.Quotient.mk y₁ o) := fun o => hE o
  have hIle : y₁.map (algebraMap O D) ≤ y' := hy'.1.2
  have : y'.IsPrime := hy'.1.1
  set yb := y'.map π with hyb
  have hcomapπ : yb.comap π = y' := by
    rw [hyb, Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, hπker]
    exact sup_eq_left.mpr hIle
  have hybp : yb.IsPrime := Ideal.map_isPrime_of_surjective hπs (by rw [hπker]; exact hIle)
  have hybmin : yb ∈ ((⊥ : Ideal (O ⧸ y₁)).map (algebraMap (O ⧸ y₁) D')).minimalPrimes := by
    rw [Ideal.map_bot]
    refine ⟨⟨hybp, bot_le⟩, ?_⟩
    intro q hq hqle
    have := hq.1
    have h1 : q.comap π = y' := by
      apply le_antisymm
      · rw [← hcomapπ]
        exact Ideal.comap_mono hqle
      · refine hy'.2 ⟨Ideal.comap_isPrime π q, ?_⟩ (by rw [← hcomapπ]; exact Ideal.comap_mono hqle)
        rw [← hπker, RingHom.ker_eq_comap_bot]
        exact Ideal.comap_mono bot_le
    rw [hyb, ← h1, Ideal.map_comap_of_surjective _ hπs]
  have hass : yb ∈ associatedPrimes D' (D' ⧸ (⊥ : Ideal (O ⧸ y₁)).map (algebraMap (O ⧸ y₁) D')) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rw [Ideal.annihilator_quotient]
    exact hybmin
  obtain ⟨-, hyb0, hdimb⟩ := Excellent.excFormalFibre_associatedPrimes (O := O ⧸ y₁) hO' ⊥ yb hass
  refine ⟨?_, ?_⟩
  · ext o
    rw [Ideal.mem_comap, ← hcomapπ, Ideal.mem_comap, hπalg, ← Ideal.mem_comap, hyb0, Ideal.mem_bot,
      Ideal.Quotient.eq_zero_iff_mem]
  · let ψ : D →+* D' ⧸ yb := (Ideal.Quotient.mk yb).comp π
    have hψs : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hπs
    have hψker : RingHom.ker ψ = y' := by
      rw [← hcomapπ]
      ext z
      simp [ψ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
    rw [ringKrullDim_eq_of_ringEquiv ((Ideal.quotEquivOfEq hψker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hψs)), hdimb,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (O ⧸ y₁))]

theorem logLocalize_isLogGerm_comp {D : Type u} [CommRing D] [IsLocalRing D] {s s' : ℕ}
    (τ : Fin s' ≃ Fin s) (e : Fin s → D) {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) :
    IsLogGerm D (e ∘ τ) p₀ N₀ := by
  have hs : s' = s := by simpa using Fintype.card_congr τ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hD
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, fun j => h9 (τ j), ?_⟩
  · rcases h8 with h | ⟨hpos, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨by omega, fun j => h (τ j)⟩
  · rw [logTransport_span_comp τ e, hs]
    exact h10

theorem logLocalize_residueChar_loc {O : Type u} [CommRing O] [IsLocalRing O]
    (hp : (ringChar (ResidueField O)).Prime) (y : Ideal O) [hy : y.IsPrime]
    (hpy : ((ringChar (ResidueField O) : ℕ) : O) ∈ y) :
    ringChar (ResidueField (Localization.AtPrime y)) = ringChar (ResidueField O) := by
  set R := Localization.AtPrime y
  have h0 : ((ringChar (ResidueField O) : ℕ) : ResidueField R) = 0 := by
    have : ((ringChar (ResidueField O) : ℕ) : R) ∈ maximalIdeal R := by
      rw [← map_natCast (algebraMap O R)]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R y _).mpr hpy
    rw [← map_natCast (residue R)]
    exact (residue_eq_zero_iff _).mpr this
  rcases (Nat.dvd_prime hp).mp (ringChar.dvd h0) with h | h
  · exact absurd h CharP.ringChar_ne_one
  · exact h

theorem logLocalize_exists_completion_map {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] :
    ∃ θ : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B,
      θ.comp (algebraMap A _) = (algebraMap B _).comp ρ := by
  have hmax : (maximalIdeal A).map ρ ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal x).mp hx (isUnit_of_map_unit ρ x h)
  have hle : ∀ n : ℕ, maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap ρ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hmax n
  let f : (n : ℕ) → AdicCompletion (maximalIdeal A) A →+* B ⧸ maximalIdeal B ^ n := fun n =>
    (Ideal.quotientMap (maximalIdeal B ^ n) ρ (hle n)).comp
      (AdicCompletion.evalₐ (maximalIdeal A) n : AdicCompletion (maximalIdeal A) A →+* _)
  have hf : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal B) hmn).comp (f n) = f m := by
    intro m n hmn
    refine RingHom.ext fun x => ?_
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal A) A x
    have hs : s.val m - s.val n ∈ maximalIdeal A ^ m := by
      have h := SModEq.sub_mem.mp (s.property hmn)
      simpa [smul_eq_mul, Ideal.mul_top] using h
    have h2 : ρ (s.val n) - ρ (s.val m) ∈ maximalIdeal B ^ m := by
      have h := hle m hs
      rw [Ideal.mem_comap, map_sub] at h
      simpa [neg_sub] using (maximalIdeal B ^ m).neg_mem h
    simp only [f, RingHom.comp_apply, AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk,
      Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.mpr h2
  refine ⟨AdicCompletion.liftRingHom (maximalIdeal B) f hf, RingHom.ext fun a => ?_⟩
  simp only [RingHom.comp_apply]
  apply AdicCompletion.ext_evalₐ
  intro n
  simp [f, AdicCompletion.algebraMap_apply]

theorem logLocalize_io_double {d p₀ : ℕ} (gau : Gauge (d + 2))
    (hmap : LogOMapRingEquivProp.{u} gau p₀) (hre : LogOReindexProp.{u} gau p₀) {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] {e : ι → O}
    (hO : LogLocal p₀ d O e) (y y₁ : Ideal O) [hy : y.IsPrime] [hy₁ : y₁.IsPrime] (hyy : y ≤ y₁)
    (hj : ∃ j, e j ∈ y) :
    ∃ (_ : (y.map (algebraMap O (Localization.AtPrime y₁))).IsPrime),
      LogLocal p₀ d (Localization.AtPrime y₁) (logSub e y₁) ∧
      (∃ k, logSub e y₁ k ∈ y.map (algebraMap O (Localization.AtPrime y₁))) ∧
      logIoValue (logOMu (Localization.AtPrime (y.map (algebraMap O (Localization.AtPrime y₁))))
          (logSub (logSub e y₁) (y.map (algebraMap O (Localization.AtPrime y₁)))))
        (logOVal gau (Localization.AtPrime (y.map (algebraMap O (Localization.AtPrime y₁))))
          (logSub (logSub e y₁) (y.map (algebraMap O (Localization.AtPrime y₁))))) =
      logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
        (logOVal gau (Localization.AtPrime y) (logSub e y)) := by
  set R₁ := Localization.AtPrime y₁
  have hdisj : Disjoint (y₁.primeCompl : Set O) y := by
    rw [Set.disjoint_left]
    intro a ha hay
    exact ha (hyy hay)
  set y'' : Ideal R₁ := y.map (algebraMap O R₁) with hy''
  have hp'' : y''.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint y₁.primeCompl R₁ y hy hdisj
  have hc : y''.comap (algebraMap O R₁) = y :=
    IsLocalization.under_map_of_isPrime_disjoint y₁.primeCompl R₁ hy hdisj
  obtain ⟨j₀, hj₀⟩ := hj
  have hR₁ : LogLocal p₀ d R₁ (logSub e y₁) := logLocalize_logLocal_loc hO y₁ ⟨j₀, hyy hj₀⟩
  have hk : ∃ k, logSub e y₁ k ∈ y'' := ⟨⟨j₀, hyy hj₀⟩, Ideal.mem_map_of_mem _ hj₀⟩
  refine ⟨hp'', hR₁, hk, ?_⟩
  set L := Localization.AtPrime y''
  have hL : LogLocal p₀ d L (logSub (logSub e y₁) y'') := logLocalize_logLocal_loc hR₁ y'' hk
  have hOy : LogLocal p₀ d (Localization.AtPrime y) (logSub e y) := logLocalize_logLocal_loc hO y ⟨j₀, hj₀⟩
  have hinst : IsLocalization.AtPrime L (y''.comap (algebraMap O R₁)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization y₁.primeCompl L y''
  have hpc : (y''.comap (algebraMap O R₁)).primeCompl = y.primeCompl := by
    ext x
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hc]
  have hinst' : IsLocalization y.primeCompl L := by
    have h : IsLocalization (y''.comap (algebraMap O R₁)).primeCompl L := hinst
    rw [hpc] at h
    exact h
  let φ : L ≃ₐ[O] Localization.AtPrime y :=
    IsLocalization.algEquiv y.primeCompl L (Localization.AtPrime y)
  have hmemc : ∀ x : O, algebraMap O R₁ x ∈ y'' ↔ x ∈ y := fun x => by
    rw [← Ideal.mem_comap, hc]
  let τ : {k : {j // e j ∈ y₁} // logSub e y₁ k ∈ y''} ≃ {j // e j ∈ y} :=
    { toFun := fun k => ⟨k.1.1, (hmemc _).mp k.2⟩
      invFun := fun j => ⟨⟨j.1, hyy j.2⟩, (hmemc _).mpr j.2⟩
      left_inv := fun k => rfl
      right_inv := fun j => rfl }
  have h1 := hmap L (Localization.AtPrime y) (logSub (logSub e y₁) y'') φ.toRingEquiv hL
  have h2 := hre (Localization.AtPrime y) (logSub e y) τ hOy
  have hfam : (logSub e y) ∘ τ = fun k => φ.toRingEquiv (logSub (logSub e y₁) y'' k) := by
    funext k
    show algebraMap O (Localization.AtPrime y) (e k.1.1) =
      φ (algebraMap R₁ L (algebraMap O R₁ (e k.1.1)))
    rw [← IsScalarTower.algebraMap_apply, φ.commutes]
  rw [hfam] at h2
  unfold logIoValue
  rw [← h1.1, ← h1.2.1, h2.1, h2.2.1]

theorem logLocalize_step {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)
    {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] {e : ι → O}
    (hO : LogLocal p₀ d O e) (y₁ : Ideal O) [hy₁p : y₁.IsPrime] (hy₁ : ringKrullDim (O ⧸ y₁) = 1)
    (hj : ∃ j, e j ∈ y₁) :
    logIoValue (logOMu O e) (logOVal gau O e) ≤
      logIoValue (logOMu (Localization.AtPrime y₁) (logSub e y₁))
        (logOVal gau (Localization.AtPrime y₁) (logSub e y₁)) := by
  classical
  have := hO.excellent.1
  have := hO.isDomain
  set p := ringChar (ResidueField O) with hpdef
  have hp : p.Prime := hO.prime_residueChar
  obtain ⟨j₀, hj₀⟩ := hj
  have hpy : ((p : ℕ) : O) ∈ y₁ := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hO.residueChar_mem j₀)
    rw [← hc]
    exact y₁.mul_mem_left c hj₀
  have : IsNoetherianRing (logCompletion O) := Excellent.completionFacts_isNoetherianRing O
  obtain ⟨hDg, -⟩ := logLocal_completion_isLogGerm hO
  have hle : y₁.map (algebraMap O (logCompletion O)) ≤ maximalIdeal (logCompletion O) := by
    rw [Ideal.map_le_iff_le_comap, IsLocalRing.maximalIdeal_comap]
    exact le_maximalIdeal hy₁p.ne_top
  obtain ⟨y', hy'⟩ := Ideal.nonempty_minimalPrimes
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hle)
  have hy'p : y'.IsPrime := hy'.1.1
  obtain ⟨hc, hdimy'⟩ := logLocalize_fibre hO.excellent hp y₁ hpy y' hy'
  rw [hy₁] at hdimy'
  have hJ : ∃ k, logOFamily O e k ∈ y' := ⟨Fintype.equivFin ι j₀, by
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j₀))) ∈ y'
    rw [Equiv.symm_apply_apply]
    exact hy'.1.2 (Ideal.mem_map_of_mem _ hj₀)⟩
  have hS := (logSpecial_io gau hg hDg y' hJ (Or.inl hdimy')).1
  have hcs : y₁ = y'.comap (algebraMap O (logCompletion O)) := hc.symm
  obtain ⟨hflatρ, hmax, hsep⟩ := logFormalFibreSep_main hO.excellent hp y₁ hpy y' hy' hcs
  set ρ := Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hcs with hρ
  have hR₁ : LogLocal p₀ d (Localization.AtPrime y₁) (logSub e y₁) :=
    logLocalize_logLocal_loc hO y₁ ⟨j₀, hj₀⟩
  have : IsNoetherianRing (Localization.AtPrime y₁) := hR₁.excellent.1
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y₁)
  have hι₂ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y')
  have hflatι₂ : (algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))).Flat :=
    RingHom.flat_algebraMap_iff.mpr (AdicCompletion.flat_of_isNoetherian _)
  have hflat : ((algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))).comp
      ρ).Flat := RingHom.Flat.comp hflatρ hflatι₂
  obtain ⟨θ, hθ⟩ := logLocalize_exists_completion_map ρ
  have hchar₁ : ringChar (ResidueField (Localization.AtPrime y₁)) = p :=
    logLocalize_residueChar_loc hp y₁ hpy
  have hsep' : IsPSeparable (ringChar (ResidueField (Localization.AtPrime y₁)))
      (ResidueField.map ρ) := by
    rw [hchar₁]
    exact hsep
  set A := {j // e j ∈ y₁}
  let e₁ : Fin (Fintype.card A) → Localization.AtPrime y₁ :=
    fun k => logSub e y₁ ((Fintype.equivFin A).symm k)
  have hD₁ : IsLogGerm (logCompletion (Localization.AtPrime y₁))
      (fun k => algebraMap _ (logCompletion (Localization.AtPrime y₁)) (e₁ k)) p₀ (d + 2) :=
    (logLocal_completion_isLogGerm hR₁).1
  have hDy' := logSpecial_isLogGerm hDg y' hJ

  have hmemJ : ∀ j : ι, Fintype.equivFin ι j ∈ logSupportIn (logOFamily O e) y' ↔ e j ∈ y₁ := by
    intro j
    rw [logSupportIn, Finset.mem_filter, hcs, Ideal.mem_comap]
    simp only [Finset.mem_univ, true_and]
    show algebraMap O (logCompletion O) (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι j))) ∈ y' ↔ _
    rw [Equiv.symm_apply_apply]
  let σ : A ≃ {k : Fin (Fintype.card ι) // k ∈ logSupportIn (logOFamily O e) y'} :=
    { toFun := fun j => ⟨Fintype.equivFin ι j.1, (hmemJ j.1).mpr j.2⟩
      invFun := fun k => ⟨(Fintype.equivFin ι).symm k.1, by
        have h := (hmemJ ((Fintype.equivFin ι).symm k.1)).mp
        rw [Equiv.apply_symm_apply] at h
        exact h k.2⟩
      left_inv := fun j => by simp
      right_inv := fun k => by simp }
  let τ : Fin (Fintype.card A) ≃ Fin (logSupportIn (logOFamily O e) y').card :=
    ((Fintype.equivFin A).symm.trans σ).trans
      ((logSupportIn (logOFamily O e) y').orderIsoOfFin rfl).symm.toEquiv
  have hfam : (fun k => algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
      (ρ (e₁ k))) = logSubFamily (logOFamily O e) y' ∘ τ := by
    funext k
    simp only [Function.comp_apply, logSubFamily]
    have hk : ((logSupportIn (logOFamily O e) y').orderEmbOfFin rfl (τ k)) =
        Fintype.equivFin ι ((Fintype.equivFin A).symm k).1 := by
      rw [← Finset.coe_orderIsoOfFin_apply]
      simp [τ, σ]
    rw [hk]
    show algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
        (ρ (algebraMap O (Localization.AtPrime y₁) (e ((Fintype.equivFin A).symm k).1))) = _
    rw [hρ, Localization.localRingHom_to_map]
    show _ = algebraMap (logCompletion O) (logCompletion (Localization.AtPrime y'))
      (algebraMap O (logCompletion O)
        (e ((Fintype.equivFin ι).symm (Fintype.equivFin ι ((Fintype.equivFin A).symm k).1))))
    rw [Equiv.symm_apply_apply, IsScalarTower.algebraMap_apply (logCompletion O)
      (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))]
  have hD₂ : IsLogGerm (logCompletion (Localization.AtPrime y'))
      (fun k => algebraMap (Localization.AtPrime y') (logCompletion (Localization.AtPrime y'))
        (ρ (e₁ k))) p₀ (d + 2) := by
    rw [hfam]
    exact logLocalize_isLogGerm_comp τ _ hDy'
  obtain ⟨hmu, hval, -⟩ := logBaseChange_sep gau hg ρ hι₁ hι₂ hflat hθ hmax hsep' e₁ hD₁ hD₂
  rw [hfam, logTransport_mu_comp] at hmu
  rw [hfam, logTransport_val_comp] at hval
  rw [logOMu_eq_logMu e, logOVal_eq_logVal e gau, logOMu_eq_logMu (logSub e y₁),
    logOVal_eq_logVal (logSub e y₁) gau]
  show _ ≤ logIoValue (logMu (logCompletion (Localization.AtPrime y₁))
      (fun k => algebraMap _ (logCompletion (Localization.AtPrime y₁)) (e₁ k)))
    (logVal (logCompletion (Localization.AtPrime y₁))
      (fun k => algebraMap _ (logCompletion (Localization.AtPrime y₁)) (e₁ k)) gau gau)
  rw [← hmu, ← hval]
  exact hS

theorem logLocalize_io_le {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)
    (hmap : LogOMapRingEquivProp.{u} gau p₀) (hre : LogOReindexProp.{u} gau p₀) :
    ∀ (n : ℕ) (O : Type u) [CommRing O] [IsLocalRing O] {ι : Type} [Fintype ι] (e : ι → O),
      LogLocal p₀ d O e → ringKrullDim O ≤ (n : WithBot ℕ∞) → ∀ (y : Ideal O) [y.IsPrime],
      (∃ j, e j ∈ y) →
      logIoValue (logOMu O e) (logOVal gau O e) ≤
        logIoValue (logOMu (Localization.AtPrime y) (logSub e y))
          (logOVal gau (Localization.AtPrime y) (logSub e y)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro O _ _ ι _ e hO hdim y hy hj
  have := hO.excellent.1
  have := hO.isDomain
  by_cases hym : y = maximalIdeal O
  · subst hym
    exact (logLocalize_io_atMaximal gau hmap hre hO).symm.le
  obtain ⟨y₁, hp₁, hyy₁, hdim₁⟩ := logLocalize_exists_coheight_one y hym
  obtain ⟨j₀, hj₀⟩ := hj
  have hstep := logLocalize_step gau hg hO y₁ hdim₁ ⟨j₀, hyy₁ hj₀⟩
  obtain ⟨hp'', hR₁, hk, heq⟩ := logLocalize_io_double gau hmap hre hO y y₁ hyy₁ ⟨j₀, hj₀⟩

  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℕ∞) = y₁.height :=
    ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hp₁.ne_top)
  have hcat : IsCatenaryRing O := hO.excellent.2.2.2 O
  have hF := logLocalize_height_add hcat y₁
  rw [hdim₁, ← ht] at hF
  have htn : t + 1 ≤ n := by
    have h := hF.le.trans hdim
    have h' : (((t + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add]; exact h
    rwa [← WithBot.coe_natCast, WithBot.coe_le_coe, Nat.cast_le] at h'
  have hdimR : ringKrullDim (Localization.AtPrime y₁) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height y₁ (Localization.AtPrime y₁), ← ht]
    rw [← WithBot.coe_natCast, WithBot.coe_le_coe, Nat.cast_le]
    omega
  have hIH := IH (n - 1) (by omega) (Localization.AtPrime y₁) (logSub e y₁) hR₁ hdimR
    (y.map (algebraMap O (Localization.AtPrime y₁))) hk
  exact hstep.trans (hIH.trans heq.le)

theorem logLocalize_ineq {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)
    (hmap : LogOMapRingEquivProp.{u} gau p₀) (hre : LogOReindexProp.{u} gau p₀) :
    LogOIneqProp.{u} gau p₀ := by
  intro O _ _ ι _ e hO y _ hj
  refine ⟨logLocalize_logLocal_loc hO y hj, ?_⟩
  have := hO.excellent.1
  obtain ⟨n, hn⟩ := Excellent.unmixed_exists_nat_dim O
  exact logLocalize_io_le gau hg hmap hre n O e hO hn.le y hj

end LargeCharacteristic.Mixed
