import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.UnmixedAux
import LargeCharacteristic.Excellent.UnmixedCaseHeight
import LargeCharacteristic.Excellent.GRingTransport
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Foundations.CompletionQuotient

noncomputable section

universe u

open IsLocalRing

open scoped TensorProduct

namespace LargeCharacteristic

namespace Excellent

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O]

theorem unmixed_algebraMap_mem_nonZeroDivisors [IsNoetherianRing O] {a : O} (ha : a ≠ 0) :
    algebraMap O (AdicCompletion (maximalIdeal O) O) a ∈
      nonZeroDivisors (AdicCompletion (maximalIdeal O) O) := by
  have hreg : IsSMulRegular (AdicCompletion (maximalIdeal O) O) a :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)
  refine mem_nonZeroDivisors_iff.2 ⟨fun d hd => hreg ?_, fun d hd => hreg ?_⟩
  · change a • d = a • 0
    rw [smul_zero, Algebra.smul_def]; exact hd
  · change a • d = a • 0
    rw [smul_zero, Algebra.smul_def, mul_comm]; exact hd

theorem unmixed_comap_eq_bot_of_minimal [IsNoetherianRing O]
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O)) :
    y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  by_contra h0
  exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hy) ha
    (unmixed_algebraMap_mem_nonZeroDivisors h0)

theorem unmixed_isReduced (hO : IsExcellentRing O) :
    IsReduced (AdicCompletion (maximalIdeal O) O) := by
  have : IsNoetherianRing O := hO.1
  let e : O ≃ₐ[O] Localization.AtPrime (maximalIdeal O) :=
    IsLocalization.atUnits O (maximalIdeal O).primeCompl
      (fun x hx => IsLocalRing.notMem_maximalIdeal.1 hx)
  have hG : GRingTransportCondition O :=
    gRingTransport_condition_ringEquiv e.toRingEquiv.symm
      ((isGRing_iff_gRingTransportCondition O).1 hO.2.1 (maximalIdeal O))
  have hbot : (⊥ : Ideal O).IsPrime := Ideal.isPrime_bot
  have hreg := hG ⊥ (⊥ : Ideal O).ResidueField
  have hred : IsReduced (TensorProduct O (AdicCompletion (maximalIdeal O) O)
      (⊥ : Ideal O).ResidueField) := by
    apply isReduced_ofLocalizationMaximal
    intro J hJ
    have := hreg.isRegularLocalRing_localization J
    have := IsRegularLocalRing.isDomain (Localization.AtPrime J)
    infer_instance
  have hinj : Function.Injective (algebraMap O (⊥ : Ideal O).ResidueField) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_algebraMap_residueField]
  exact isReduced_of_injective
    (Algebra.TensorProduct.includeLeft (R := O) (S := O)
      (A := AdicCompletion (maximalIdeal O) O) (B := (⊥ : Ideal O).ResidueField))
    (Algebra.TensorProduct.includeLeft_injective hinj)

theorem unmixed_associatedPrimes (hO : IsExcellentRing O)
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ associatedPrimes (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O)) :
    y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O) ∧
      y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = ⊥ := by
  have : IsNoetherianRing O := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have hred := unmixed_isReduced hO
  obtain ⟨hyp, x, hx⟩ := isAssociatedPrime_iff.1 hy
  have hmem : ∀ r, r ∈ y ↔ r * x = 0 := fun r => by
    rw [hx, Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
  have hmin : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O) := by
    have hx0 : x ∉ (⊥ : Ideal (AdicCompletion (maximalIdeal O) O)).radical := by
      intro h
      obtain ⟨n, hn⟩ := h
      have : x = 0 := IsReduced.eq_zero x ⟨n, by simpa using hn⟩
      subst this
      exact hyp.ne_top (Ideal.eq_top_iff_one _ |>.2 ((hmem 1).2 (mul_zero 1)))
    rw [← Ideal.sInf_minimalPrimes] at hx0
    obtain ⟨p, hp, hxp⟩ : ∃ p ∈ (⊥ : Ideal (AdicCompletion (maximalIdeal O) O)).minimalPrimes,
        x ∉ p := by
      by_contra h
      push Not at h
      exact hx0 (Ideal.mem_sInf.2 fun {I} hI => h I hI)
    have hyp' : y ≤ p := fun r hr => by
      have : r * x = 0 := (hmem r).1 hr
      exact (hp.1.1.mem_or_mem (this ▸ p.zero_mem)).resolve_right hxp
    refine ⟨⟨hyp, bot_le⟩, fun q hq hqy => ?_⟩
    exact hyp'.trans (hp.2 hq (hqy.trans hyp'))
  exact ⟨hmin, unmixed_comap_eq_bot_of_minimal y hmin⟩

theorem unmixed_exists_nat_dim (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ k : ℕ, ringKrullDim R = k := by
  have h1 : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  have h2 : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.1 h2
  have : a ≠ ⊤ := by rintro rfl; exact h1 ha.symm
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 this
  exact ⟨k, ha.symm⟩

theorem unmixed_dim_of_zero (hO : IsExcellentRing O)
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O))
    (h0 : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = 0) : ringKrullDim O = 0 := by
  have : IsNoetherianRing O := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have hyp : y.IsPrime := hy.1.1
  have hym : y = maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    by_contra hne
    have hlt : y < maximalIdeal (AdicCompletion (maximalIdeal O) O) :=
      lt_of_le_of_ne (IsLocalRing.le_maximalIdeal hyp.ne_top) hne
    have := unmixedAux_dim_quotient_lt y _ hlt
    rw [h0] at this
    have hn : (0 : WithBot ℕ∞) ≤ ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸
        maximalIdeal (AdicCompletion (maximalIdeal O) O)) := ringKrullDim_nonneg_of_nontrivial
    have h1 : (0 : WithBot ℕ∞) + 1 ≤ ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸
        maximalIdeal (AdicCompletion (maximalIdeal O) O)) + 1 := by gcongr
    have : (0 : WithBot ℕ∞) + 1 ≤ 0 := h1.trans this
    norm_num at this
  have hc := unmixed_comap_eq_bot_of_minimal y hy
  rw [hym, IsLocalRing.maximalIdeal_comap] at hc
  rw [← maximalIdeal_height_eq_ringKrullDim, hc, Ideal.height_bot]
  rfl

theorem unmixed_map_mem_minimalPrimes {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {p : Ideal R} (hp : p ∈ minimalPrimes R) : p.map (e : R →+* S) ∈ minimalPrimes S := by
  have h := Ideal.comap_minimalPrimes_eq_of_surjective (f := (e : R →+* S)) e.surjective ⊥
  have hb : Ideal.comap (e : R →+* S) ⊥ = ⊥ := by
    ext x
    simp
  rw [hb] at h
  change p ∈ (⊥ : Ideal R).minimalPrimes at hp
  rw [h] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [Ideal.map_comap_of_surjective (e : R →+* S) e.surjective]
  exact hq

theorem unmixed_dim_of_two_le (hO : IsExcellentRing O)
    (IH : ∀ (O' : Type u) [CommRing O'] [IsLocalRing O'] [IsDomain O'], IsExcellentRing O' →
      ringKrullDim O' < ringKrullDim O →
      ∀ y' ∈ minimalPrimes (AdicCompletion (maximalIdeal O') O'),
        ringKrullDim (AdicCompletion (maximalIdeal O') O' ⧸ y') = ringKrullDim O')
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O))
    (h2 : 2 ≤ ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y)) :
    ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim O := by
  classical
  have : IsNoetherianRing O := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have hyp : y.IsPrime := hy.1.1
  have hdimD : ringKrullDim (AdicCompletion (maximalIdeal O) O) = ringKrullDim O :=
    completionFacts_ringKrullDim O
  have hnat : ∀ q : Ideal (AdicCompletion (maximalIdeal O) O), q.IsPrime →
      ∃ k : ℕ, ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ q) = k := fun q hq => by
    have := unmixedAux_isLocalRing_quotient q hq.ne_top
    exact unmixed_exists_nat_dim _
  obtain ⟨n, hn⟩ := unmixed_exists_nat_dim O
  obtain ⟨r, hr⟩ := hnat y hyp
  have hr2 : 2 ≤ r := by rw [hr] at h2; exact_mod_cast h2
  have hrn : r ≤ n := by
    have h := ringKrullDim_quotient_le y
    rw [hdimD, hr, hn] at h
    exact_mod_cast h
  have hy0 := unmixed_comap_eq_bot_of_minimal y hy
  let T : Set (Ideal (AdicCompletion (maximalIdeal O) O)) :=
    {q | ∃ yj ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O), yj ≠ y ∧
      q ∈ (y ⊔ yj).minimalPrimes ∧
      ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ q) = ((r - 1 : ℕ) : WithBot ℕ∞)}
  have hTfin : T.Finite := by
    refine ((minimalPrimes.finite_of_isNoetherianRing _).biUnion
      fun yj _ => Ideal.finite_minimalPrimes_of_isNoetherianRing _ (y ⊔ yj)).subset ?_
    rintro q ⟨yj, hyj, -, hq, -⟩
    exact Set.mem_biUnion hyj hq
  have hm0 : maximalIdeal O ≠ ⊥ := by
    intro h
    have h' : ringKrullDim O = 0 := by
      rw [← maximalIdeal_height_eq_ringKrullDim, h, Ideal.height_bot]
      rfl
    rw [hn] at h'
    have : n = 0 := by exact_mod_cast h'
    omega
  let f : Option (Ideal (AdicCompletion (maximalIdeal O) O)) → Ideal O :=
    fun i => i.elim ⊥ (fun q => q.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)))
  let s : Finset (Option (Ideal (AdicCompletion (maximalIdeal O) O))) :=
    insert none (hTfin.toFinset.image some)
  have hsprime : ∀ i ∈ s, i ≠ none → i ≠ none → (f i).IsPrime := by
    intro i hi h1 _
    simp only [s, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | ⟨q, hq, rfl⟩
    · exact absurd rfl h1
    · obtain ⟨yj, -, -, hq', -⟩ := hq
      have := hq'.1.1
      exact Ideal.comap_isPrime _ q
  have havoid : ¬ ((maximalIdeal O : Set O) ⊆ ⋃ i ∈ (s : Set _), (f i : Set O)) := by
    rw [Ideal.subset_union_prime none none hsprime]
    rintro ⟨i, hi, hle⟩
    simp only [s, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | ⟨q, hq, rfl⟩
    · exact hm0 (le_bot_iff.1 hle)
    · obtain ⟨yj, -, -, hq', hqd⟩ := hq
      have hqp := hq'.1.1
      have hmq : maximalIdeal (AdicCompletion (maximalIdeal O) O) ≤ q := by
        rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap]
        exact hle
      have hqm : q = maximalIdeal _ := le_antisymm (IsLocalRing.le_maximalIdeal hqp.ne_top) hmq
      have h0 : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ q) = 0 := by
        rw [hqm]
        exact ringKrullDim_eq_zero_of_isField
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
            (IsLocalRing.maximalIdeal.isMaximal _))
      rw [h0] at hqd
      have : r - 1 = 0 := by exact_mod_cast hqd.symm
      omega
  obtain ⟨a, ham, ha⟩ : ∃ a ∈ maximalIdeal O, a ∉ ⋃ i ∈ (s : Set _), (f i : Set O) := by
    by_contra h
    push Not at h
    exact havoid h
  have ha0 : a ≠ 0 := fun h => ha (Set.mem_biUnion (x := none) (by simp [s]) (by simp [f, h]))
  have haT : ∀ q ∈ T, algebraMap O (AdicCompletion (maximalIdeal O) O) a ∉ q := fun q hq haq =>
    ha (Set.mem_biUnion (x := some q) (by simp [s, hq]) (by simpa [f] using haq))
  obtain ⟨α, hα⟩ : ∃ α, α = algebraMap O (AdicCompletion (maximalIdeal O) O) a := ⟨_, rfl⟩
  have hαy : α ∉ y := fun h => ha0 (by
    have : a ∈ y.comap (algebraMap O _) := by rw [Ideal.mem_comap, ← hα]; exact h
    rwa [hy0, Ideal.mem_bot] at this)
  have hαm : α ∈ maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    rw [AdicCompletion.maximalIdeal_eq_map, hα]
    exact Ideal.mem_map_of_mem _ ham
  have hI1 : y ⊔ Ideal.span {α} ≠ ⊤ := by
    intro h
    apply (IsLocalRing.maximalIdeal.isMaximal (AdicCompletion (maximalIdeal O) O)).ne_top
    rw [eq_top_iff, ← h]
    exact sup_le (IsLocalRing.le_maximalIdeal hyp.ne_top) ((Ideal.span_singleton_le_iff_mem _).2 hαm)
  obtain ⟨w, hw, hwdim⟩ := unmixedAux_exists_minimalPrime_dim _ hI1
  have hwp : w.IsPrime := hw.1.1
  have hyw : y ≤ w := le_sup_left.trans hw.1.2
  have hαw : α ∈ w := hw.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self α))
  have hyw' : y < w := lt_of_le_of_ne hyw (fun h => hαy (h ▸ hαw))
  obtain ⟨kw, hkw⟩ := hnat w hwp
  have hkw1 : kw + 1 ≤ r := by
    have := unmixedAux_dim_quotient_lt y w hyw'
    rw [hkw, hr] at this
    exact_mod_cast this
  have hkw2 : r ≤ kw + 1 := by
    have := unmixedAux_isLocalRing_quotient y hyp.ne_top
    have hk := Ideal.height_le_ringKrullDim_quotient_add_one
      (p := maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y))
      (r := Ideal.Quotient.mk y α) (by
        rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk y)
          Ideal.Quotient.mk_surjective]
        exact Ideal.mem_map_of_mem _ hαm)
    rw [maximalIdeal_height_eq_ringKrullDim, hr] at hk
    have e1 : Ideal.span {Ideal.Quotient.mk y α} = (Ideal.span {α}).map (Ideal.Quotient.mk y) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [e1, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup y (Ideal.span {α}))] at hk
    have := hk.trans (add_le_add_left hwdim 1)
    rw [hkw] at this
    exact_mod_cast this
  have hwmin : ∀ yj ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O), yj ≤ w → yj = y := by
    intro yj hyj hyjw
    by_contra hne
    obtain ⟨q, hq, hqw⟩ := Ideal.exists_minimalPrimes_le (sup_le hyw hyjw)
    have hqp : q.IsPrime := hq.1.1
    have hyq : y < q := by
      refine lt_of_le_of_ne (le_sup_left.trans hq.1.2) fun h => hne ?_
      have hyjy : yj ≤ y := h ▸ (le_sup_right.trans hq.1.2)
      exact le_antisymm hyjy (hy.2 ⟨hyj.1.1, bot_le⟩ hyjy)
    obtain ⟨kq, hkq⟩ := hnat q hqp
    have hq1 : kq + 1 ≤ r := by
      have := unmixedAux_dim_quotient_lt y q hyq
      rw [hkq, hr] at this
      exact_mod_cast this
    have hqw' : q = w := by
      by_contra hqw''
      have := unmixedAux_dim_quotient_lt q w (lt_of_le_of_ne hqw hqw'')
      rw [hkw, hkq] at this
      have : kw + 1 ≤ kq := by exact_mod_cast this
      omega
    subst hqw'
    have hkk : kq = kw := by
      rw [hkq] at hkw
      exact_mod_cast hkw
    have hqT : q ∈ T := ⟨yj, hyj, hne, hq, by rw [hkq]; congr 1; omega⟩
    exact haT q hqT (hα ▸ hαw)
  have hall : ∀ p : Ideal (AdicCompletion (maximalIdeal O) O), p.IsPrime → p ≤ w → y ≤ p := by
    intro p hp hpw
    obtain ⟨yj, hyj, hyjp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
    rw [hwmin yj hyj (hyjp.trans hpw)] at hyjp
    exact hyjp
  have hwh : w.height ≤ 1 := (unmixedAux_height_le_map_height y w hall).trans
    (Ideal.map_height_le_one_of_mem_minimalPrimes hw)
  obtain ⟨P, hP⟩ : ∃ P, P = w.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) := ⟨_, rfl⟩
  have hPp : P.IsPrime := hP ▸ Ideal.comap_isPrime _ w
  have haP : a ∈ P := by rw [hP, Ideal.mem_comap, ← hα]; exact hαw
  have hP0 : P ≠ ⊥ := fun h => ha0 (by rw [h, Ideal.mem_bot] at haP; exact haP)
  have hPh1 : P.height ≠ 0 := fun h => hP0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have : w.LiesOver P := ⟨by rw [hP, Ideal.under_def]⟩
  have hflat := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P w
  have hPDw : P.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ w := by
    rw [hP]; exact Ideal.map_comap_le
  have hwbp : (w.map (Ideal.Quotient.mk (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPDw)
  have hPh : P.height = 1 ∧
      (w.map (Ideal.Quotient.mk (P.map (algebraMap O (AdicCompletion (maximalIdeal O) O))))).height = 0 := by
    rw [hflat] at hwh
    have hP1 : 1 ≤ P.height := Order.one_le_iff_ne_zero.2 hPh1
    have hPle : P.height ≤ 1 := le_trans le_self_add hwh
    have hPeq : P.height = 1 := le_antisymm hPle hP1
    refine ⟨hPeq, ?_⟩
    rw [hPeq] at hwh
    by_contra hx
    have := add_le_add (le_refl (1 : ℕ∞)) (Order.one_le_iff_ne_zero.2 hx)
    have h22 := this.trans hwh
    norm_num at h22
  have hwbmin := Ideal.height_eq_zero_iff.1 hPh.2
  have hcat : IsCatenaryRing O := hO.2.2.2 O
  have hc := unmixedAux_height_le_of_isCatenary hcat P (maximalIdeal O)
    (IsLocalRing.le_maximalIdeal hPp.ne_top)
  have hOPloc := unmixedAux_isLocalRing_quotient P hPp.ne_top
  have hmOP : (maximalIdeal O).map (Ideal.Quotient.mk P) = maximalIdeal (O ⧸ P) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [hmOP, hPh.1] at hc
  obtain ⟨kP, hkP⟩ := unmixed_exists_nat_dim (O ⧸ P)
  have hnkP : n ≤ 1 + kP := by
    have h1 : ((maximalIdeal O).height : WithBot ℕ∞) ≤
        (((1 : ℕ∞) + (maximalIdeal (O ⧸ P)).height : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast hc
    rw [maximalIdeal_height_eq_ringKrullDim, hn, WithBot.coe_add,
      maximalIdeal_height_eq_ringKrullDim, hkP] at h1
    exact_mod_cast h1
  have hOPexc : IsExcellentRing (O ⧸ P) := ⟨inferInstance, gRingStable_quotient P hO.2.1,
    finiteTypeStable_jTwo hO.2.2.1, finiteTypeStable_universallyCatenary hO.2.2.2⟩
  have hOPlt : ringKrullDim (O ⧸ P) < ringKrullDim O := by
    have := unmixedAux_dim_quotient_lt ⊥ P (bot_lt_iff_ne_bot.2 hP0)
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot O), hkP, hn] at this
    rw [hkP, hn]
    have : kP + 1 ≤ n := by exact_mod_cast this
    exact_mod_cast (show kP < n by omega)
  obtain ⟨e, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk P)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ P)) hmOP
  rw [Ideal.mk_ker] at e
  have hw' := unmixed_map_mem_minimalPrimes e hwbmin
  have hIH := IH (O ⧸ P) hOPexc hOPlt _ hw'
  rw [← ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv _ _ e rfl),
    ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPDw), hkw, hkP] at hIH
  have hkwP : kw = kP := by exact_mod_cast hIH
  rw [hr, hn]
  have : r = n := by omega
  rw [this]

theorem unmixed_one_data (hO : IsExcellentRing O) (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O))
    (h1 : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = 1) {b : O}
    (hb : b ∈ maximalIdeal O) (hb0 : b ≠ 0) :
    ∃ (N : ℕ) (c δ : AdicCompletion (maximalIdeal O) O) (c' t : O),
      c * c = algebraMap O (AdicCompletion (maximalIdeal O) O) b ^ N * c ∧
      (∀ d ∈ y, c * d = 0) ∧
      c - algebraMap O (AdicCompletion (maximalIdeal O) O) b ^ N ∈ y ∧
      c = algebraMap O (AdicCompletion (maximalIdeal O) O) c' +
        algebraMap O (AdicCompletion (maximalIdeal O) O) b ^ (2 * N + 1) * δ ∧
      c' * c' - b ^ N * c' = b ^ (2 * N + 1) * t := by
  classical
  have : IsNoetherianRing O := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have : Module.FaithfullyFlat O (AdicCompletion (maximalIdeal O) O) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hyp : y.IsPrime := hy.1.1
  have hred := unmixed_isReduced hO
  have hy0 := unmixed_comap_eq_bot_of_minimal y hy
  obtain ⟨β, hβ⟩ : ∃ β, β = algebraMap O (AdicCompletion (maximalIdeal O) O) b := ⟨_, rfl⟩
  have hβy : β ∉ y := fun h => hb0 (by
    have : b ∈ y.comap (algebraMap O _) := by rw [Ideal.mem_comap, ← hβ]; exact h
    rwa [hy0, Ideal.mem_bot] at this)
  have hβm : β ∈ maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    rw [AdicCompletion.maximalIdeal_eq_map, hβ]
    exact Ideal.mem_map_of_mem _ hb
  have habove : ∀ q : Ideal (AdicCompletion (maximalIdeal O) O), q.IsPrime → y < q →
      q = maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    intro q hq hyq
    by_contra hne
    have hlt : q < maximalIdeal _ := lt_of_le_of_ne (le_maximalIdeal hq.ne_top) hne
    have e1 := unmixedAux_dim_quotient_lt y q hyq
    have e2 := unmixedAux_dim_quotient_lt q _ hlt
    have := unmixedAux_isLocalRing_quotient q hq.ne_top
    obtain ⟨kq, hkq⟩ := unmixed_exists_nat_dim (AdicCompletion (maximalIdeal O) O ⧸ q)
    have h0 : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸
        maximalIdeal (AdicCompletion (maximalIdeal O) O)) = 0 :=
      ringKrullDim_eq_zero_of_isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 (maximalIdeal.isMaximal _))
    rw [h1, hkq] at e1
    rw [h0, hkq] at e2
    have a1 : kq + 1 ≤ 1 := by exact_mod_cast e1
    have a2 : 0 + 1 ≤ kq := by exact_mod_cast e2
    omega

  have hF : (minimalPrimes (AdicCompletion (maximalIdeal O) O) \ {y}).Finite :=
    (minimalPrimes.finite_of_isNoetherianRing _).sdiff
  let I : Ideal (AdicCompletion (maximalIdeal O) O) := hF.toFinset.inf id
  have hyI : ∀ z, z ∈ y → z ∈ I → z = 0 := by
    intro z hzy hzI
    have hrad : z ∈ (⊥ : Ideal (AdicCompletion (maximalIdeal O) O)).radical := by
      rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
      intro p hp
      by_cases hpy : p = y
      · rw [hpy]; exact hzy
      · exact (Finset.inf_le (f := id) (by simp [hp, hpy] : p ∈ hF.toFinset)) hzI
    obtain ⟨n, hn⟩ := hrad
    exact IsReduced.eq_zero z ⟨n, by simpa using hn⟩
  have hβrad : β ∈ (y ⊔ I).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hJp⟩
    obtain ⟨p, hp, hpJ⟩ := (Ideal.IsPrime.inf_le' hJp).1 (le_sup_right.trans hJ)
    rw [Set.Finite.mem_toFinset] at hp
    have hyJ : y < J := by
      refine lt_of_le_of_ne (le_sup_left.trans hJ) fun h => hp.2 ?_
      have hpy : p ≤ y := h ▸ hpJ
      exact le_antisymm hpy (hy.2 ⟨hp.1.1.1, bot_le⟩ hpy)
    rw [habove J hJp hyJ]
    exact hβm
  obtain ⟨N, hN⟩ := hβrad
  obtain ⟨e, he, c, hc, hec⟩ := Submodule.mem_sup.1 hN
  have hcy : ∀ d ∈ y, c * d = 0 := fun d hd =>
    hyI _ (Ideal.mul_mem_left _ _ hd) (Ideal.mul_mem_right _ _ hc)
  have hcb : c - β ^ N ∈ y := by
    have : c - β ^ N = -e := by rw [← hec]; ring
    rw [this]; exact y.neg_mem he
  have hcc : c * c = β ^ N * c := by
    have : c * (-e) = 0 := hcy _ (y.neg_mem he)
    linear_combination this + c * hec

  have hKrad : maximalIdeal (AdicCompletion (maximalIdeal O) O) ≤
      (y ⊔ Ideal.span {β ^ (2 * N + 1)}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro J ⟨hJ, hJp⟩
    have hβJ : β ∈ J := hJp.mem_of_pow_mem _
      (hJ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
    have hyJ : y < J := lt_of_le_of_ne (le_sup_left.trans hJ) (fun h => hβy (h ▸ hβJ))
    rw [habove J hJp hyJ]
  obtain ⟨L, hL⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hKrad (IsNoetherian.noetherian _)
  have hcol : ∀ g ∈ maximalIdeal O ^ L, algebraMap O (AdicCompletion (maximalIdeal O) O) g * c ∈
      Ideal.span {algebraMap O (AdicCompletion (maximalIdeal O) O) (b ^ (2 * N + 1))} := by
    intro g hg
    have hg' : algebraMap O (AdicCompletion (maximalIdeal O) O) g ∈
        y ⊔ Ideal.span {β ^ (2 * N + 1)} := by
      apply hL
      rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hg
    obtain ⟨e1, he1, s1, hs1, hes⟩ := Submodule.mem_sup.1 hg'
    rw [← hes, add_mul, mul_comm e1, hcy e1 he1, zero_add, map_pow, ← hβ]
    exact Ideal.mul_mem_right _ _ hs1
  obtain ⟨k, v, s, hv, hcs⟩ := unmixedAux_exists_colon (maximalIdeal O ^ L)
    (IsNoetherian.noetherian _) (b ^ (2 * N + 1)) c hcol
  have ho : ∀ j, ∃ o : O, s j - algebraMap O (AdicCompletion (maximalIdeal O) O) o ∈
      (maximalIdeal O ^ L).map (algebraMap O (AdicCompletion (maximalIdeal O) O)) := fun j =>
    unmixedAux_exists_sub_mem (maximalIdeal O) (IsNoetherian.noetherian _) L (s j)
  choose o ho using ho
  let c' : O := ∑ j, v j * o j
  have hcc' : c - algebraMap O (AdicCompletion (maximalIdeal O) O) c' ∈
      Ideal.span {β ^ (2 * N + 1)} := by
    have e : c - algebraMap O (AdicCompletion (maximalIdeal O) O) c' =
        ∑ j, algebraMap O (AdicCompletion (maximalIdeal O) O) (v j) *
          (s j - algebraMap O (AdicCompletion (maximalIdeal O) O) (o j)) := by
      rw [hcs]
      simp only [c', map_sum, map_mul, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine Ideal.sum_mem _ fun j _ => ?_
    have hle : Ideal.span {v j} * maximalIdeal O ^ L ≤ Ideal.span {b ^ (2 * N + 1)} := by
      refine Ideal.mul_le.2 fun r hr g hg => ?_
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      have := hv j g hg
      rw [show a * v j * g = a * (g * v j) by ring]
      exact Ideal.mul_mem_left _ _ this
    have hmem := Ideal.mul_mem_mul
      (Ideal.mem_map_of_mem (algebraMap O (AdicCompletion (maximalIdeal O) O))
        (Ideal.mem_span_singleton_self (v j))) (ho j)
    rw [← Ideal.map_mul] at hmem
    have := Ideal.map_mono (f := algebraMap O (AdicCompletion (maximalIdeal O) O)) hle hmem
    rwa [Ideal.map_span, Set.image_singleton, map_pow, ← hβ] at this
  obtain ⟨δ, hδ⟩ := Ideal.mem_span_singleton'.1 hcc'
  have hcdef : c = algebraMap O (AdicCompletion (maximalIdeal O) O) c' + β ^ (2 * N + 1) * δ := by
    linear_combination -hδ
  have hrel : c' * c' - b ^ N * c' ∈ Ideal.span {b ^ (2 * N + 1)} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := AdicCompletion (maximalIdeal O) O)
      (Ideal.span {b ^ (2 * N + 1)}), Ideal.mem_comap, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton']
    refine ⟨-2 * c * δ + β ^ (2 * N + 1) * δ * δ + β ^ N * δ, ?_⟩
    rw [map_pow, ← hβ, map_sub, map_mul, map_mul, map_pow, ← hβ]
    have hc'd : algebraMap O (AdicCompletion (maximalIdeal O) O) c' =
        c - β ^ (2 * N + 1) * δ := by rw [hcdef]; ring
    rw [hc'd]
    linear_combination (-1 : AdicCompletion (maximalIdeal O) O) * hcc
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hrel
  refine ⟨N, c, δ, c', t, ?_, hcy, ?_, ?_, ?_⟩
  · rw [← hβ]; exact hcc
  · rw [← hβ]; exact hcb
  · rw [← hβ]; exact hcdef
  · rw [← ht]; ring

theorem unmixed_height_comap_le_one {B E : Type*} [CommRing B] [IsNoetherianRing B] [CommRing E]
    [IsLocalRing E] (Θ : B →+* E) (ep : B) (hepep : ep * ep = ep) (hΘep : Θ ep = 1)
    (hdim : ringKrullDim (B ⧸ Ideal.span {1 - ep}) ≤ 1) :
    ((maximalIdeal E).comap Θ).height ≤ 1 := by
  have h𝔔 : ((maximalIdeal E).comap Θ).IsPrime := Ideal.comap_isPrime _ _
  have hep𝔔 : ep ∉ (maximalIdeal E).comap Θ := by
    intro h
    have : Θ ep ∈ maximalIdeal E := h
    rw [hΘep] at this
    exact (maximalIdeal.isMaximal E).ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  have hall : ∀ p : Ideal B, p.IsPrime → p ≤ (maximalIdeal E).comap Θ →
      Ideal.span {1 - ep} ≤ p := by
    intro p hp hp𝔔
    rw [Ideal.span_le, Set.singleton_subset_iff]
    have h0 : ep * (1 - ep) ∈ p := by
      rw [mul_sub, mul_one, hepep, sub_self]
      exact p.zero_mem
    exact (hp.mem_or_mem h0).resolve_left fun h => hep𝔔 (hp𝔔 h)
  have e1 := unmixedAux_height_le_map_height (Ideal.span {1 - ep}) _ hall
  have hpr : (((maximalIdeal E).comap Θ).map (Ideal.Quotient.mk (Ideal.span {1 - ep}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hall _ h𝔔 le_rfl)
  have e2 := Ideal.height_le_ringKrullDim_of_ne_top hpr.ne_top
  have e3 : ((((maximalIdeal E).comap Θ).height : ℕ∞) : WithBot ℕ∞) ≤ 1 :=
    (WithBot.coe_le_coe.2 e1).trans (e2.trans hdim)
  exact_mod_cast e3

set_option maxHeartbeats 400000 in

theorem unmixed_one_contra (hO : IsExcellentRing O)
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O))
    (h1 : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = 1)
    (hn : 1 < ringKrullDim O) : False := by
  classical
  have : IsNoetherianRing O := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have hyp : y.IsPrime := hy.1.1
  have hy0 := unmixed_comap_eq_bot_of_minimal y hy
  have hm0 : maximalIdeal O ≠ ⊥ := by
    intro h
    have h' : ringKrullDim O = 0 := by
      rw [← maximalIdeal_height_eq_ringKrullDim, h, Ideal.height_bot]
      rfl
    rw [h'] at hn
    exact absurd hn (by decide)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  obtain ⟨N, c, δ, c', t, hcc, hcy, hcb, hcdef, hrel⟩ := unmixed_one_data hO y hy h1 hb hb0

  obtain ⟨β, hβ⟩ : ∃ β, β = algebraMap O (AdicCompletion (maximalIdeal O) O) b := ⟨_, rfl⟩
  rw [← hβ] at hcc hcb hcdef
  have hyloc := unmixedAux_isLocalRing_quotient y hyp.ne_top

  let ξ : AdicCompletion (maximalIdeal O) O ⧸ y := Ideal.Quotient.mk y (1 - β ^ N * β * δ)
  have hξ : Ideal.Quotient.mk y (algebraMap O (AdicCompletion (maximalIdeal O) O) c') =
      Ideal.Quotient.mk y β ^ N * ξ := by
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq]
    have : algebraMap O (AdicCompletion (maximalIdeal O) O) c' - β ^ N * (1 - β ^ N * β * δ) =
        c - β ^ N := by rw [hcdef]; ring
    rw [this]
    exact hcb

  let K := FractionRing O
  let Ky := FractionRing (AdicCompletion (maximalIdeal O) O ⧸ y)
  let jy : O →+* AdicCompletion (maximalIdeal O) O ⧸ y :=
    (Ideal.Quotient.mk y).comp (algebraMap O (AdicCompletion (maximalIdeal O) O))
  have hjy : Function.Injective jy := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro z hz
    rw [RingHom.mem_ker] at hz
    have h2 : algebraMap O (AdicCompletion (maximalIdeal O) O) z ∈ y :=
      Ideal.Quotient.eq_zero_iff_mem.1 hz
    have : z ∈ y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) := Ideal.mem_comap.2 h2
    rwa [hy0] at this
  let g : K →+* Ky := IsFractionRing.map hjy
  have hg : ∀ z : O, g (algebraMap O K z) =
      algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y) Ky (jy z) := fun z =>
    IsLocalization.map_eq _ z
  have hb0K : algebraMap O K b ≠ 0 := fun h =>
    hb0 (IsFractionRing.injective O K (by rw [h, map_zero]))
  let x : K := algebraMap O K c' / algebraMap O K b ^ N
  have hxb : x * algebraMap O K b ^ N = algebraMap O K c' := by
    exact div_mul_cancel₀ _ (pow_ne_zero _ hb0K)
  have hgx : g x = algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y) Ky ξ := by
    have h1' : g (algebraMap O K b) ≠ 0 := by
      rw [hg]
      intro h
      apply hb0
      apply hjy
      rw [map_zero]
      exact IsFractionRing.injective _ Ky (by rw [h, map_zero])
    have := congrArg g hxb
    rw [map_mul, map_pow, hg, hg] at this
    have hjb : jy b = Ideal.Quotient.mk y β := by simp [jy, hβ]
    have hjc : jy c' = Ideal.Quotient.mk y (algebraMap O _ c') := rfl
    rw [hjc, hξ, hjb, map_mul, map_pow] at this
    rw [hg, hjb] at h1'
    have h1'' : (algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y) Ky
        (Ideal.Quotient.mk y β)) ^ N ≠ 0 := pow_ne_zero _ h1'
    rw [mul_comm (_ ^ N)] at this
    exact mul_right_cancel₀ h1'' this

  have hrelK := congrArg (algebraMap O K) hrel
  simp only [map_sub, map_mul, map_pow] at hrelK
  have hxx : x * x = x + algebraMap O K (b * t) := by
    have hP : algebraMap O K b ^ N ≠ 0 := pow_ne_zero _ hb0K
    have hP2 : (algebraMap O K b ^ N) * (algebraMap O K b ^ N) ≠ 0 := mul_ne_zero hP hP
    apply mul_right_cancel₀ hP2
    rw [map_mul]
    linear_combination hrelK + (x * algebraMap O K b ^ N + algebraMap O K c' -
      algebraMap O K b ^ N) * hxb

  let O' : Subalgebra O K := Algebra.adjoin O {x}
  let xO : O' := ⟨x, Algebra.self_mem_adjoin_singleton O x⟩
  have hxxO : xO * xO = xO + algebraMap O O' (b * t) := Subtype.ext hxx
  have hbxO : algebraMap O O' (b ^ N) * xO = algebraMap O O' c' := by
    apply Subtype.ext
    change algebraMap O K (b ^ N) * x = algebraMap O K c'
    rw [map_pow, mul_comm]
    exact hxb

  let jK := algebraMap (AdicCompletion (maximalIdeal O) O ⧸ y) Ky
  have hjK : Function.Injective jK := IsFractionRing.injective _ Ky
  have hrange : ∀ z : O', g z ∈ jK.range := by
    rintro ⟨z, hz⟩
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact ⟨ξ, hgx.symm⟩
    | algebraMap r => exact ⟨jy r, (hg r).symm⟩
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | mul u w _ _ hu hw => rw [map_mul]; exact mul_mem hu hw
  let e := RingEquiv.ofBijective jK.rangeRestrict
    ⟨fun a b h => hjK (congrArg Subtype.val h), jK.rangeRestrict_surjective⟩
  let f0 : O' →+* AdicCompletion (maximalIdeal O) O ⧸ y :=
    e.symm.toRingHom.comp ((g.comp (O'.val : O' →+* K)).codRestrict jK.range hrange)
  have hf0 : ∀ z : O', jK (f0 z) = g z := by
    intro z
    have := congrArg Subtype.val (e.apply_symm_apply
      ((g.comp (O'.val : O' →+* K)).codRestrict jK.range hrange z))
    exact this
  let f : O' →ₐ[O] AdicCompletion (maximalIdeal O) O ⧸ y :=
    { f0 with
      commutes' := fun r => hjK (by
        rw [RingHom.toFun_eq_coe, hf0]
        change g (algebraMap O K r) = _
        rw [hg]
        rfl) }
  have hf : ∀ z : O', jK (f z) = g z := hf0
  have hfx : f xO = ξ := hjK (by rw [hf]; exact hgx)
  clear_value f
  clear hf0 f0 e hrange

  have hrelD := congrArg (algebraMap O (AdicCompletion (maximalIdeal O) O)) hrel
  simp only [map_sub, map_mul, map_pow, ← hβ] at hrelD
  have hβK : β ^ (2 * N + 1) ∈ nonZeroDivisors (AdicCompletion (maximalIdeal O) O) := by
    rw [hβ, ← map_pow]
    exact unmixed_algebraMap_mem_nonZeroDivisors (pow_ne_zero _ hb0)
  have hW : algebraMap O (AdicCompletion (maximalIdeal O) O) t +
      2 * algebraMap O (AdicCompletion (maximalIdeal O) O) c' * δ + β ^ (2 * N + 1) * δ * δ -
      β ^ N * δ = 0 := by
    apply (mem_nonZeroDivisors_iff.1 hβK).1
    subst hcdef
    linear_combination hcc - hrelD
  have hZ : algebraMap O (AdicCompletion (maximalIdeal O) O) (b * t) +
      algebraMap O (AdicCompletion (maximalIdeal O) O) c' * (β * δ) +
      algebraMap O (AdicCompletion (maximalIdeal O) O) c' * (β * δ) +
      β ^ N * (β * δ) * (β ^ N * (β * δ)) = β ^ N * (β * δ) := by
    rw [map_mul, ← hβ]
    linear_combination β * hW

  let Θ : TensorProduct O O' (AdicCompletion (maximalIdeal O) O) →ₐ[O]
      AdicCompletion (maximalIdeal O) O ⧸ y :=
    Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom O (AdicCompletion (maximalIdeal O) O)
      (AdicCompletion (maximalIdeal O) O ⧸ y)) (fun _ _ => Commute.all _ _)
  have hΘ : ∀ (a : O') (d : AdicCompletion (maximalIdeal O) O),
      Θ (a ⊗ₜ d) = f a * Ideal.Quotient.mk y d := fun a d => by
    simp [Θ, Algebra.TensorProduct.lift_tmul]
  clear_value Θ
  have htx : ∀ d : AdicCompletion (maximalIdeal O) O,
      (xO ⊗ₜ[O] (β ^ N * d) : TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) =
        1 ⊗ₜ (algebraMap O (AdicCompletion (maximalIdeal O) O) c' * d) := by
    intro d
    have e1 : β ^ N * d = b ^ N • d := by rw [Algebra.smul_def, map_pow, hβ]
    have e2 : algebraMap O (AdicCompletion (maximalIdeal O) O) c' * d = c' • d := by
      rw [Algebra.smul_def]
    rw [e1, e2, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, Algebra.smul_def,
      hbxO, Algebra.smul_def, mul_one]
  have htr : ∀ r : O, (algebraMap O O' r ⊗ₜ[O] (1 : AdicCompletion (maximalIdeal O) O) :
      TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) =
        1 ⊗ₜ algebraMap O (AdicCompletion (maximalIdeal O) O) r := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  obtain ⟨ep, hepdef⟩ : ∃ ep : TensorProduct O O' (AdicCompletion (maximalIdeal O) O),
      ep = xO ⊗ₜ 1 + 1 ⊗ₜ (β ^ N * β * δ) := ⟨_, rfl⟩
  have hΘep : Θ ep = 1 := by
    rw [hepdef, map_add, hΘ, hΘ, hfx, map_one, map_one, one_mul, mul_one]
    simp only [ξ]
    rw [← map_add, sub_add_cancel, map_one]
  have hepep : ep * ep = ep := by
    rw [hepdef]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hxxO]
    rw [TensorProduct.add_tmul, htr, show β ^ N * β * δ = β ^ N * (β * δ) by ring, htx]
    conv_rhs => rw [← hZ]
    simp only [TensorProduct.tmul_add]
    abel

  have hO'dom : ∀ a : O', algebraMap O O' (b ^ N) * a = 0 → a = 0 := by
    intro a ha
    have hne : algebraMap O O' (b ^ N) ≠ 0 := by
      intro h
      have : algebraMap O K (b ^ N) = 0 := congrArg Subtype.val h
      exact pow_ne_zero N hb0K (by rw [← map_pow]; exact this)
    exact (mul_eq_zero.1 ha).resolve_left hne
  have hsmulB : ∀ z : TensorProduct O O' (AdicCompletion (maximalIdeal O) O),
      (b ^ N) • z = 0 → z = 0 := by
    let μ : O' →ₗ[O] O' := (b ^ N) • LinearMap.id
    have hμ : Function.Injective μ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      apply hO'dom
      rw [← Algebra.smul_def]
      exact ha
    have hinj := Module.Flat.rTensor_preserves_injective_linearMap
      (M := AdicCompletion (maximalIdeal O) O) μ hμ
    have hrt : ∀ z, LinearMap.rTensor (AdicCompletion (maximalIdeal O) O) μ z = (b ^ N) • z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul a d => simp [μ, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
      | add u w hu hw => rw [map_add, hu, hw, smul_add]
    intro z hz
    apply hinj
    rw [hrt, hz, map_zero]

  have hyep : ∀ d ∈ y, ((1 : O') ⊗ₜ[O] d) * ep = 0 := by
    intro d hd
    apply hsmulB
    rw [hepdef]
    simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, smul_add]
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul,
      TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def, map_pow, ← hβ, htx,
      ← TensorProduct.tmul_add]
    have : algebraMap O (AdicCompletion (maximalIdeal O) O) c' * d + β ^ N * (d * (β ^ N * β * δ)) =
        c * d := by rw [hcdef]; ring
    rw [this, hcy d hd, TensorProduct.tmul_zero]

  have hgen : ∀ S : Subring (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)),
      (∀ d, ((1 : O') ⊗ₜ[O] d) ∈ S) → xO ⊗ₜ[O] (1 : AdicCompletion (maximalIdeal O) O) ∈ S →
      ∀ z, z ∈ S := by
    intro S hD hx z
    have hO' : ∀ a : O', a ⊗ₜ[O] (1 : AdicCompletion (maximalIdeal O) O) ∈ S := by
      rintro ⟨a, ha⟩
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        rw [Set.mem_singleton_iff] at ha
        subst ha
        exact hx
      | algebraMap r =>
        have := htr r
        change algebraMap O O' r ⊗ₜ[O] _ ∈ S
        rw [this]
        exact hD _
      | add u w hu' hw' hu hw =>
        have e : (⟨u + w, add_mem hu' hw'⟩ : O') = ⟨u, hu'⟩ + ⟨w, hw'⟩ := rfl
        rw [e, TensorProduct.add_tmul]
        exact add_mem hu hw
      | mul u w hu' hw' hu hw =>
        have e : (⟨u * w, mul_mem hu' hw'⟩ : O') = ⟨u, hu'⟩ * ⟨w, hw'⟩ := rfl
        rw [e, show (1 : AdicCompletion (maximalIdeal O) O) = 1 * 1 by rw [one_mul],
          ← Algebra.TensorProduct.tmul_mul_tmul]
        exact mul_mem hu hw
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem S
    | tmul a d =>
      rw [show a ⊗ₜ[O] d = (a ⊗ₜ[O] (1 : AdicCompletion (maximalIdeal O) O)) * ((1 : O') ⊗ₜ d) by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
      exact mul_mem (hO' a) (hD d)
    | add u w hu hw => exact add_mem hu hw

  let φD : Polynomial (AdicCompletion (maximalIdeal O) O) →+*
      TensorProduct O O' (AdicCompletion (maximalIdeal O) O) :=
    Polynomial.eval₂RingHom (Algebra.TensorProduct.includeRight.toRingHom) (xO ⊗ₜ 1)
  have hφD : Function.Surjective φD := by
    intro z
    have := hgen φD.range (fun d => ⟨Polynomial.C d, by simp [φD]⟩)
      ⟨Polynomial.X, by simp [φD]⟩ z
    exact this
  have : IsNoetherianRing (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) :=
    isNoetherianRing_of_surjective _ _ φD hφD

  have hO'surj : Function.Surjective (Polynomial.aeval (R := O) xO) := by
    rintro ⟨a, ha⟩
    change a ∈ Algebra.adjoin O {x} at ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
    obtain ⟨p, hp⟩ := ha
    refine ⟨p, Subtype.ext ?_⟩
    change ((Polynomial.aeval xO p : O') : K) = a
    rw [← hp]
    exact (Polynomial.aeval_algHom_apply O'.val xO p).symm
  have : IsNoetherianRing O' :=
    isNoetherianRing_of_surjective _ _ (Polynomial.aeval (R := O) xO).toRingHom hO'surj

  let J : Ideal (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) := Ideal.span {1 - ep}
  let π : AdicCompletion (maximalIdeal O) O →+*
      TensorProduct O O' (AdicCompletion (maximalIdeal O) O) ⧸ J :=
    (Ideal.Quotient.mk J).comp Algebra.TensorProduct.includeRight.toRingHom
  have hπy : ∀ d ∈ y, π d = 0 := by
    intro d hd
    change Ideal.Quotient.mk J ((1 : O') ⊗ₜ d) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have : ((1 : O') ⊗ₜ[O] d) = ((1 : O') ⊗ₜ[O] d) * (1 - ep) := by
      rw [mul_sub, mul_one, hyep d hd, sub_zero]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hπsurj : Function.Surjective π := by
    intro w
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
    have := hgen ((π.range).comap (Ideal.Quotient.mk J)) (fun d => ⟨d, rfl⟩) (by
      refine ⟨1 - β ^ N * β * δ, ?_⟩
      change Ideal.Quotient.mk J ((1 : O') ⊗ₜ (1 - β ^ N * β * δ)) = _
      rw [Ideal.Quotient.eq]
      have : (1 : O') ⊗ₜ[O] (1 - β ^ N * β * δ) - xO ⊗ₜ 1 = 1 - ep := by
        rw [hepdef]
        simp only [TensorProduct.tmul_sub]
        rw [Algebra.TensorProduct.one_def]
        abel
      rw [this]
      exact Ideal.mem_span_singleton_self _) z
    exact this
  let πy := Ideal.Quotient.lift y π hπy
  have hπysurj : Function.Surjective πy := by
    intro w
    obtain ⟨d, rfl⟩ := hπsurj w
    exact ⟨Ideal.Quotient.mk y d, rfl⟩
  have hdimJ : ringKrullDim (TensorProduct O O' (AdicCompletion (maximalIdeal O) O) ⧸ J) ≤ 1 := by
    have h := ringKrullDim_le_of_surjective
      (R := AdicCompletion (maximalIdeal O) O ⧸ y)
      (S := TensorProduct O O' (AdicCompletion (maximalIdeal O) O) ⧸ J) πy hπysurj
    rw [h1] at h
    exact h
  have h𝔔ht := unmixed_height_comap_le_one Θ.toRingHom ep hepep hΘep hdimJ
  let 𝔔 : Ideal (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) :=
    (maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y)).comap Θ.toRingHom
  have h𝔔 : 𝔔.IsPrime := Ideal.comap_isPrime _ _

  let Q' : Ideal O' := 𝔔.comap (algebraMap O' (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)))
  have hQ' : Q'.IsPrime := Ideal.comap_isPrime _ _
  have : 𝔔.LiesOver Q' := ⟨rfl⟩
  have hbaseFlat : Module.Flat O' (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) :=
    Module.Flat.baseChange O O' (AdicCompletion (maximalIdeal O) O)
  have hgd : Algebra.HasGoingDown O' (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) :=
    Algebra.HasGoingDown.of_flat
  have hflat := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown Q' 𝔔
  have hQ'ht : Q'.height ≤ 1 := by
    rw [hflat] at h𝔔ht
    exact le_trans le_self_add h𝔔ht
  have hQ'mem : ∀ a : O', a ∈ Q' ↔ f a ∈ maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y) := by
    intro a
    change Θ (algebraMap O' (TensorProduct O O' (AdicCompletion (maximalIdeal O) O)) a) ∈
      maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y) ↔ _
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hΘ,
      map_one, mul_one]
  have hmaxy : maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y) =
      (maximalIdeal (AdicCompletion (maximalIdeal O) O)).map (Ideal.Quotient.mk y) :=
    (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have hβm : β ∈ maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    rw [AdicCompletion.maximalIdeal_eq_map, hβ]
    exact Ideal.mem_map_of_mem _ hb
  have hm : (maximalIdeal O).map (algebraMap O O') ≤ Q' := by
    rw [Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, hQ'mem, AlgHom.commutes, hmaxy]
    change Ideal.Quotient.mk y (algebraMap O (AdicCompletion (maximalIdeal O) O) r) ∈ _
    apply Ideal.mem_map_of_mem
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact Ideal.mem_map_of_mem _ hr
  have hx : (⟨x, Algebra.self_mem_adjoin_singleton O x⟩ - 1 : Algebra.adjoin O {x}) ∈ Q' := by
    change xO - 1 ∈ Q'
    rw [hQ'mem, map_sub, hfx, map_one]
    simp only [ξ]
    rw [← map_one (Ideal.Quotient.mk y), ← map_sub, hmaxy]
    apply Ideal.mem_map_of_mem
    rw [show 1 - β ^ N * β * δ - 1 = -(β ^ N * β * δ) by ring]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hβm))
  have hcatX : IsCatenaryRing (Polynomial O) := hO.2.2.2 (Polynomial O)
  have hdim := unmixedCaseHeight_le hcatX (IsFractionRing.injective O K) x Q' hm hx
  have : ringKrullDim O ≤ 1 := hdim.trans (by exact_mod_cast hQ'ht)
  exact absurd hn (not_lt.2 this)

theorem unmixed_not_dim_eq_one (hO : IsExcellentRing O)
    (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O))
    (h1 : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = 1)
    (hn : 1 < ringKrullDim O) : False := by
  exact unmixed_one_contra hO y hy h1 hn

private theorem unmixed_dim_aux (k : ℕ) :
    ∀ (O : Type u) [CommRing O] [IsLocalRing O] [IsDomain O], IsExcellentRing O →
      ringKrullDim O = k → ∀ y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O),
        ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim O := by
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  intro O _ _ _ hO hk y hy
  have : IsNoetherianRing O := hO.1
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completionFacts_isNoetherianRing O
  have hyp : y.IsPrime := hy.1.1
  have := unmixedAux_isLocalRing_quotient y hyp.ne_top
  obtain ⟨j, hj⟩ := unmixed_exists_nat_dim (AdicCompletion (maximalIdeal O) O ⧸ y)
  have hjk : j ≤ k := by
    have h := ringKrullDim_quotient_le y
    rw [completionFacts_ringKrullDim, hj, hk] at h
    exact_mod_cast h
  rw [hj, hk]
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · have := unmixed_dim_of_zero hO y hy (by rw [hj]; rfl)
      rw [hk] at this
      exact_mod_cast this.symm
    · rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · have : k = 1 := by omega
        rw [this]
      · exact (unmixed_not_dim_eq_one hO y hy (by rw [hj]; rfl)
          (by rw [hk]; exact_mod_cast hk2)).elim
  · have IH : ∀ (O' : Type u) [CommRing O'] [IsLocalRing O'] [IsDomain O'], IsExcellentRing O' →
        ringKrullDim O' < ringKrullDim O →
        ∀ y' ∈ minimalPrimes (AdicCompletion (maximalIdeal O') O'),
          ringKrullDim (AdicCompletion (maximalIdeal O') O' ⧸ y') = ringKrullDim O' := by
      intro O' _ _ _ hO' hlt
      have : IsNoetherianRing O' := hO'.1
      obtain ⟨k', hk'⟩ := unmixed_exists_nat_dim O'
      rw [hk', hk] at hlt
      exact IHk k' (by exact_mod_cast hlt) O' hO' hk'
    have := unmixed_dim_of_two_le hO IH y hy (by rw [hj]; exact_mod_cast hj2)
    rw [hj, hk] at this
    exact this

theorem unmixed_dim (hO : IsExcellentRing O) (y : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy : y ∈ minimalPrimes (AdicCompletion (maximalIdeal O) O)) :
    ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y) = ringKrullDim O := by
  have : IsNoetherianRing O := hO.1
  obtain ⟨k, hk⟩ := unmixed_exists_nat_dim O
  exact unmixed_dim_aux k O hO hk y hy

end Excellent

end LargeCharacteristic

end
