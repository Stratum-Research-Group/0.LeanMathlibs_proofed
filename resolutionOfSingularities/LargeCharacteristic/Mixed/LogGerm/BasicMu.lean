import LargeCharacteristic.Mixed.LogGerm.Defs
import LargeCharacteristic.Mixed.CompleteCatenary
import LargeCharacteristic.Mixed.RankFormula
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.LocalInvariant.AdmissibleFacts
import LargeCharacteristic.LocalInvariant.EqualRanks
import LargeCharacteristic.LocalInvariant.RingEquivTransport

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

open IsLocalRing Order

theorem logBasicMu_covBy_of_length_eq_height {α : Type*} [PartialOrder α] {p : LTSeries α}
    (h : p.length = height p.last) (i : Fin p.length) : p i.castSucc ⋖ p i.succ := by
  refine ⟨p.step i, fun c h1 h2 => ?_⟩
  have e1 := height_eq_index_of_length_eq_height_last h i.castSucc
  have e2 := height_eq_index_of_length_eq_height_last h i.succ
  have a1 := height_add_one_le h1
  have a2 := height_add_one_le h2
  rw [e1] at a1
  rw [e2] at a2
  have a3 : ((i.castSucc : ℕ) : ℕ∞) + 1 + 1 ≤ ((i.succ : ℕ) : ℕ∞) :=
    (add_le_add a1 le_rfl).trans a2
  simp only [Fin.val_castSucc, Fin.val_succ] at a3
  norm_cast at a3
  omega

theorem logBasicMu_covBy_of_length_eq_coheight {α : Type*} [PartialOrder α] {p : LTSeries α}
    (h : p.length = coheight p.head) (i : Fin p.length) : p i.castSucc ⋖ p i.succ := by
  refine ⟨p.step i, fun c h1 h2 => ?_⟩
  have e1 := coheight_eq_index_of_length_eq_head_coheight h i.castSucc
  have e2 := coheight_eq_index_of_length_eq_head_coheight h i.succ
  have a1 := coheight_add_one_le h1
  have a2 := coheight_add_one_le h2
  rw [e2] at a2
  rw [e1] at a1
  have a3 : ((i.succ.rev : ℕ) : ℕ∞) + 1 + 1 ≤ ((i.castSucc.rev : ℕ) : ℕ∞) :=
    (add_le_add a2 le_rfl).trans a1
  simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ] at a3
  norm_cast at a3
  omega

theorem logBasicMu_head_eq_bot {R : Type*} [CommRing R] [IsDomain R]
    {p : LTSeries (PrimeSpectrum R)} (h : p.length = height p.last) :
    p.head = ⟨⊥, Ideal.isPrime_bot⟩ := by
  have e0 := height_eq_index_of_length_eq_height_last h 0
  by_contra hne
  have hle : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ≤ p.head :=
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp bot_le
  have hlt := height_add_one_le (lt_of_le_of_ne hle (Ne.symm hne))
  have e0' : height p.head = 0 := by simpa [RelSeries.head] using e0
  rw [e0'] at hlt
  simp at hlt

theorem logBasicMu_height_covBy {R : Type*} [CommRing R] [IsDomain R] (hR : IsCatenaryRing R)
    {a b : PrimeSpectrum R} (hab : a ⋖ b) (hfin : height b ≠ ⊤) : height b = height a + 1 := by
  have ha : height a ≠ ⊤ := ne_top_of_le_ne_top hfin (height_mono hab.le)
  obtain ⟨na, hna⟩ := ENat.ne_top_iff_exists.mp ha
  obtain ⟨nb, hnb⟩ := ENat.ne_top_iff_exists.mp hfin
  obtain ⟨p1, hp1l, hp1n⟩ := exists_series_of_height_eq_coe a hna.symm
  obtain ⟨p3, hp3l, hp3n⟩ := exists_series_of_height_eq_coe b hnb.symm
  have h1 : p1.length = height p1.last := by rw [hp1l, hp1n, hna]
  have h3 : p3.length = height p3.last := by rw [hp3l, hp3n, hnb]
  have hlt : p1.last < b := by rw [hp1l]; exact hab.lt
  have happ : ∀ k (hk : k ≤ p1.length),
      p1.snoc b hlt ⟨k, by simp only [RelSeries.snoc_length]; omega⟩ = p1 ⟨k, by omega⟩ :=
    fun k hk => RelSeries.snoc_castSucc p1 b hlt ⟨k, by omega⟩
  have hlast : p1.snoc b hlt ⟨p1.length + 1, by simp⟩ = b := RelSeries.last_snoc' p1 b hlt
  have hcov : ∀ i : Fin (p1.snoc b hlt).length,
      p1.snoc b hlt i.castSucc ⋖ p1.snoc b hlt i.succ := by
    rintro ⟨k, hk⟩
    simp only [RelSeries.snoc_length] at hk
    by_cases hkl : k < p1.length
    · have c := logBasicMu_covBy_of_length_eq_height h1 ⟨k, hkl⟩
      have e1 : p1.snoc b hlt (Fin.castSucc ⟨k, by simp only [RelSeries.snoc_length]; exact hk⟩) = p1 ⟨k, by omega⟩ :=
        happ k hkl.le
      have e2 : p1.snoc b hlt (Fin.succ ⟨k, by simp only [RelSeries.snoc_length]; exact hk⟩) = p1 ⟨k + 1, by omega⟩ :=
        happ (k + 1) hkl
      rw [e1, e2]
      exact c
    · have hk' : k = p1.length := by omega
      subst hk'
      have e1 : p1.snoc b hlt (Fin.castSucc ⟨p1.length, by simp only [RelSeries.snoc_length]; exact hk⟩) = p1.last :=
        happ p1.length le_rfl
      have e2 : p1.snoc b hlt (Fin.succ ⟨p1.length, by simp only [RelSeries.snoc_length]; exact hk⟩) = b := hlast
      rw [e1, e2, hp1l]
      exact hab
  have hq := hR p3 (p1.snoc b hlt)
    (by rw [RelSeries.head_snoc, logBasicMu_head_eq_bot h1, logBasicMu_head_eq_bot h3])
    (by rw [RelSeries.last_snoc, hp3l]) (logBasicMu_covBy_of_length_eq_height h3) hcov
  rw [RelSeries.snoc_length, hp3n, hp1n] at hq
  rw [← hna, ← hnb, hq]
  push_cast
  rfl

theorem logBasicMu_height_add_ringKrullDim {R : Type*} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsNoetherianRing R] (hR : IsCatenaryRing R) (Q : Ideal R) [hQ : Q.IsPrime] :
    (Q.height : WithBot ℕ∞) + ringKrullDim (R ⧸ Q) = ringKrullDim R := by
  set q : PrimeSpectrum R := ⟨Q, hQ⟩ with hqdef
  have hdim : krullDim (PrimeSpectrum R) < ⊤ := ringKrullDim_lt_top (R := R)
  have hfin : ∀ a : PrimeSpectrum R, height a ≠ ⊤ := by
    intro a ha
    have h1 : (height a : WithBot ℕ∞) ≤ krullDim (PrimeSpectrum R) := height_le_krullDim a
    rw [ha] at h1
    exact absurd (lt_of_le_of_lt h1 hdim) (by simp)
  have hcofin : coheight q ≠ ⊤ := by
    intro ha
    have h1 : (coheight q : WithBot ℕ∞) ≤ krullDim (PrimeSpectrum R) := coheight_le_krullDim q
    rw [ha] at h1
    exact absurd (lt_of_le_of_lt h1 hdim) (by simp)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hcofin
  obtain ⟨p2, hp2h, hp2n⟩ := exists_series_of_coheight_eq_coe q hm.symm
  have h2 : p2.length = coheight p2.head := by rw [hp2h, hp2n, hm]
  have hstep : ∀ k (hk : k ≤ p2.length), height (p2 ⟨k, by omega⟩) = height q + k := by
    intro k
    induction k with
    | zero =>
      intro _
      have : p2 ⟨0, by omega⟩ = q := hp2h
      rw [this]
      simp
    | succ k ih =>
      intro hk
      have c := logBasicMu_covBy_of_length_eq_coheight h2 ⟨k, by omega⟩
      have e : height (p2 ⟨k + 1, by omega⟩) = height (p2 ⟨k, by omega⟩) + 1 :=
        logBasicMu_height_covBy hR c (hfin _)
      rw [e, ih (by omega)]
      push_cast
      ring
  have hlast : p2.last = IsLocalRing.closedPoint R := by
    by_contra hne
    have hle : p2.last ≤ IsLocalRing.closedPoint R :=
      (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp (le_maximalIdeal p2.last.isPrime.ne_top)
    have c0 := coheight_eq_index_of_length_eq_head_coheight h2 (Fin.last _)
    have hc := coheight_add_one_le (lt_of_le_of_ne hle hne)
    have c0' : coheight p2.last = 0 := by simpa [RelSeries.last] using c0
    rw [c0'] at hc
    simp at hc
  have hmain : height (IsLocalRing.closedPoint R) = height q + coheight q := by
    rw [← hlast, ← hm, ← hp2n]
    exact hstep p2.length le_rfl
  have hZ : PrimeSpectrum.zeroLocus (Q : Set R) = Set.Ici q := by
    ext y
    simp only [PrimeSpectrum.mem_zeroLocus, Set.mem_Ici, SetLike.coe_subset_coe,
      ← PrimeSpectrum.asIdeal_le_asIdeal, q]
  have hquot : ringKrullDim (R ⧸ Q) = (coheight q : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici, hZ]
  have hQh : Q.height = height q := PrimeSpectrum.height_eq_orderHeight q
  have hmh : (maximalIdeal R).height = height (IsLocalRing.closedPoint R) :=
    PrimeSpectrum.height_eq_orderHeight (IsLocalRing.closedPoint R)
  rw [hquot, hQh, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R), hmh, hmain]
  rfl

section Equidimensional

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes (hD : IsLogGerm D e p₀ N₀)
    (J : Finset (Fin s)) {Q : Ideal D}
    (hQ : Q ∈ (Ideal.span (e '' (J : Set (Fin s)))).minimalPrimes) :
    ringKrullDim (D ⧸ Q) + (J.card : WithBot ℕ∞) = ringKrullDim D := by
  classical
  have := hD.isNoetherianRing
  have := hD.isAdicComplete
  obtain ⟨n, -, hn, hmin⟩ := hD.equidimensional
  have hQp : Q.IsPrime := hQ.1.1
  have hlow : (n : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ Q) + J.card := by
    obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal D)) (J := Q) bot_le
    have hPp : P.IsPrime := hP.1.1
    have : IsDomain (D ⧸ P) := Ideal.Quotient.isDomain P
    have : IsLocalRing (D ⧸ P) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
    have hcat : IsCatenaryRing (D ⧸ P) := completeCatenary_isUniversallyCatenaryRing D (D ⧸ P)
    set Q' : Ideal (D ⧸ P) := Q.map (Ideal.Quotient.mk P) with hQ'
    have hQ'p : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hPQ)
    have hF := logBasicMu_height_add_ringKrullDim hcat Q'
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPQ), hmin P hP] at hF
    have hQ2 : Q ∈ (Ideal.span (e '' (J : Set (Fin s))) ⊔
        RingHom.ker (Ideal.Quotient.mk P)).minimalPrimes := by
      rw [Ideal.mk_ker]
      exact ⟨⟨hQp, sup_le hQ.1.2 hPQ⟩, fun R hR hRQ => hQ.2 ⟨hR.1, le_sup_left.trans hR.2⟩ hRQ⟩
    have hmQ' : Q' ∈ (Ideal.span (((J.image fun j => Ideal.Quotient.mk P (e j)) :
        Finset (D ⧸ P)) : Set (D ⧸ P))).minimalPrimes := by
      have hmap := Ideal.minimalPrimes_map_of_surjective (Ideal.Quotient.mk_surjective (I := P))
        (Ideal.span (e '' (J : Set (Fin s))))
      have hspan : (Ideal.span (e '' (J : Set (Fin s)))).map (Ideal.Quotient.mk P) =
          Ideal.span (((J.image fun j => Ideal.Quotient.mk P (e j)) : Finset (D ⧸ P)) :
            Set (D ⧸ P)) := by
        rw [Ideal.map_span, Finset.coe_image, Set.image_image]
      rw [← hspan, hmap]
      exact ⟨Q, hQ2, rfl⟩
    have hh := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes _ _ hmQ'
    have hsr : (Ideal.span (((J.image fun j => Ideal.Quotient.mk P (e j)) : Finset (D ⧸ P)) :
        Set (D ⧸ P))).spanRank.toENat ≤ J.card := by
      rw [Submodule.spanRank_toENat_eq_iInf_finset_card]
      exact (iInf_le _ ⟨J.image fun j => Ideal.Quotient.mk P (e j), rfl⟩).trans
        (by exact_mod_cast Finset.card_image_le)
    have hle : (Q'.height : WithBot ℕ∞) ≤ (J.card : WithBot ℕ∞) := by
      exact_mod_cast hh.trans hsr
    rw [← hF, add_comm]
    gcongr
  have hup : ringKrullDim (D ⧸ Q) + J.card ≤ (n : WithBot ℕ∞) := by
    set I := Ideal.span (e '' (J : Set (Fin s))) with hI
    have hIm : I ≤ maximalIdeal D := by
      rw [hI, Ideal.span_le]
      rintro _ ⟨j, -, rfl⟩
      exact hD.mem_maximalIdeal j
    have : Nontrivial (D ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hIm)
    have : IsLocalRing (D ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have h1 : ringKrullDim (D ⧸ Q) ≤ ringKrullDim (D ⧸ I) :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ.1.2)
        (Ideal.Quotient.factor_surjective hQ.1.2)
    set F : Finset (D ⧸ I) := (Jᶜ).image fun j => Ideal.Quotient.mk I (e j) with hFdef
    have hFj : (F : Set (D ⧸ I)) ⊆ Ring.jacobson (D ⧸ I) := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      intro x hx
      rw [hFdef, Finset.coe_image] at hx
      obtain ⟨j, -, rfl⟩ := hx
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ (hD.mem_maximalIdeal j)
    have h2 := ringKrullDim_le_ringKrullDim_quotient_add_card F hFj
    have hsup : I ⊔ Ideal.span (e '' ((Jᶜ : Finset (Fin s)) : Set (Fin s))) =
        Ideal.span (Set.range e) := by
      rw [hI, ← Ideal.span_union, ← Set.image_union, Finset.coe_compl, Set.union_compl_self,
        Set.image_univ]
    have hFspan : Ideal.span (F : Set (D ⧸ I)) =
        (Ideal.span (e '' ((Jᶜ : Finset (Fin s)) : Set (Fin s)))).map (Ideal.Quotient.mk I) := by
      rw [Ideal.map_span, hFdef, Finset.coe_image, Set.image_image]
    have h3 : ringKrullDim ((D ⧸ I) ⧸ Ideal.span (F : Set (D ⧸ I))) =
        ringKrullDim (D ⧸ Ideal.span (Set.range e)) := by
      rw [hFspan, ← hsup]
      exact ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotSup _ _)
    have h4 := hD.dim_quotient
    rw [hn] at h4
    have hcard : F.card + J.card ≤ s := by
      have h : F.card ≤ s - J.card := by
        rw [hFdef]
        exact Finset.card_image_le.trans (by rw [Finset.card_compl, Fintype.card_fin])
      have hJs : J.card ≤ s := by simpa using Finset.card_le_univ J
      omega
    calc ringKrullDim (D ⧸ Q) + J.card ≤ ringKrullDim (D ⧸ I) + J.card := by gcongr
      _ ≤ ringKrullDim ((D ⧸ I) ⧸ Ideal.span (F : Set (D ⧸ I))) + F.card + J.card := by gcongr
      _ = ringKrullDim (D ⧸ Ideal.span (Set.range e)) + ((F.card + J.card : ℕ) : WithBot ℕ∞) := by
          rw [h3, add_assoc]
          push_cast
          rfl
      _ ≤ ringKrullDim (D ⧸ Ideal.span (Set.range e)) + (s : WithBot ℕ∞) := by
          gcongr
      _ = n := h4
  rw [hn]
  exact le_antisymm hup hlow

theorem logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes_range (hD : IsLogGerm D e p₀ N₀)
    {Q : Ideal D} (hQ : Q ∈ (Ideal.span (Set.range e)).minimalPrimes) :
    ringKrullDim (D ⧸ Q) + (s : WithBot ℕ∞) = ringKrullDim D := by
  have h := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD Finset.univ
    (Q := Q) (by rwa [Finset.coe_univ, Set.image_univ])
  rwa [Finset.card_univ, Fintype.card_fin] at h

end Equidimensional

open MvPowerSeries

section Rename

variable {κ : Type*} [Field κ] {σ τ : Type*} [Fintype τ]

theorem logBasicMu_sub_rename_killCompl_mem (ε : σ ↪ τ) (f : MvPowerSeries τ κ) :
    f - rename ε (killCompl ε f) ∈
      Ideal.span ((MvPowerSeries.X : τ → MvPowerSeries τ κ) '' (Set.range ε)ᶜ) := by
  classical
  set U : Set (τ →₀ ℕ) := {b | ∃ t ∈ (Set.range ε)ᶜ, b t ≠ 0} with hUdef
  have hU : ∀ b c : τ →₀ ℕ, b ∈ U → b ≤ c → c ∈ U := by
    rintro b c ⟨t, ht, hb⟩ hbc
    exact ⟨t, ht, fun h => hb (by have := hbc t; omega)⟩
  have hspan : Ideal.span ((MvPowerSeries.X : τ → MvPowerSeries τ κ) '' (Set.range ε)ᶜ) =
      Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries τ κ)) '' U) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨t, ht, rfl⟩
      exact Ideal.subset_span ⟨Finsupp.single t 1, ⟨t, ht, by simp⟩, (MvPowerSeries.X_def t).symm⟩
    · rw [Ideal.span_le]
      rintro _ ⟨b, ⟨t, ht, hbt⟩, rfl⟩
      have hle : Finsupp.single t 1 ≤ b := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hbt)
      have e : (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries τ κ) =
          MvPowerSeries.X t * MvPowerSeries.monomial (b - Finsupp.single t 1) 1 := by
        rw [MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
          add_tsub_cancel_of_le hle]
      show (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries τ κ) ∈ _
      rw [e]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨t, ht, rfl⟩)
  rw [hspan, centreIdeal_mem_span_monomial_iff hU]
  intro b hb
  by_contra hnot
  apply hb
  have hsupp : (b.support : Set τ) ⊆ Set.range ε := by
    intro t ht
    by_contra htr
    exact hnot ⟨t, htr, Finsupp.mem_support_iff.mp ht⟩
  have hb' := Finsupp.embDomain_comapDomain (f := ε) hsupp
  rw [map_sub, ← hb', coeff_embDomain_rename, coeff_killCompl, sub_self]

end Rename

section RankCongr

theorem logBasicMu_genericRank_congr {A B M N : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] (f : A →+* B)
    (hf : Function.Bijective f) (g : M ≃+ N) (hg : ∀ (a : A) (m : M), g (a • m) = f a • g m) :
    genericRank A M = genericRank B N := by
  rw [finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank,
    Module.finrank, Module.finrank, ← Cardinal.toNat_lift.{_, _} (Module.rank A M),
    lift_rank_eq_of_equiv_equiv f g hf hg, Cardinal.toNat_lift]

end RankCongr

section Framework

variable {D : Type u} [CommRing D] {s : ℕ} (e : Fin s → D) {j : Fin s} {κ : Type u} [Field κ]
  {n : ℕ}

def logBasicMuEmb {T : Finset (Fin s)} (hjT : j ∉ T) :
    Fin n ⊕ {k // k ∈ T} ↪ Fin n ⊕ {k : Fin s // k ≠ j} where
  toFun := Sum.map id fun k => ⟨k.1, fun h => hjT (h ▸ k.2)⟩
  inj' := Sum.map_injective.mpr ⟨Function.injective_id, fun a b h =>
    Subtype.ext (by simpa using congrArg Subtype.val h)⟩

def logBasicMuIncl {T' T : Finset (Fin s)} (h : T' ⊆ T) :
    Fin n ⊕ {k // k ∈ T'} ↪ Fin n ⊕ {k // k ∈ T} where
  toFun := Sum.map id fun k => ⟨k.1, h k.2⟩
  inj' := Sum.map_injective.mpr ⟨Function.injective_id, fun a b hab =>
    Subtype.ext (by simpa using congrArg Subtype.val hab)⟩

theorem logBasicMuEmb_comp_incl {T' T : Finset (Fin s)} (h : T' ⊆ T) (hjT : j ∉ T) :
    (logBasicMuEmb (n := n) hjT) ∘ (logBasicMuIncl (n := n) h) =
      logBasicMuEmb (n := n) (fun hj => hjT (h hj)) := by
  funext x
  rcases x with i | k <;> rfl

variable {e}

def logBasicMuRestr (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    {T : Finset (Fin s)} (hjT : j ∉ T) :
    MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ →+* D ⧸ Ideal.span {e j} :=
  ψ.comp (rename (logBasicMuEmb (n := n) hjT)).toRingHom

theorem logBasicMuRestr_incl (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    {T' T : Finset (Fin s)} (h : T' ⊆ T) (hjT : j ∉ T) (a : MvPowerSeries (Fin n ⊕ {k // k ∈ T'}) κ) :
    logBasicMuRestr ψ hjT (rename (logBasicMuIncl (n := n) h) a) =
      logBasicMuRestr ψ (fun hj => hjT (h hj)) a := by
  simp only [logBasicMuRestr, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [rename_rename]
  simp only [logBasicMuEmb_comp_incl]

def logBasicMuR (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    {T : Finset (Fin s)} (hjT : j ∉ T) (M : Type*) [AddCommGroup M]
    [Module (D ⧸ Ideal.span {e j}) M] : ℕ :=
  letI := Module.compHom M (logBasicMuRestr ψ hjT)
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) := NoZeroDivisors.to_isDomain _
  genericRank (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) M

theorem logBasicMu_incl_bijective {T : Finset (Fin s)} {k : Fin s} (hk : k ∈ T) :
    Function.Bijective ((Ideal.Quotient.mk (Ideal.span {(X (Sum.inr ⟨k, hk⟩) :
      MvPowerSeries (Fin n ⊕ {x // x ∈ T}) κ)})).comp
        (rename (logBasicMuIncl (n := n) (Finset.erase_subset k T))).toRingHom) := by
  classical
  set ε := logBasicMuIncl (n := n) (Finset.erase_subset k T) with hε
  have hcompl : ∀ x, x ∉ Set.range ε → x = Sum.inr ⟨k, hk⟩ := by
    rintro (i | ⟨l, hl⟩) hx
    · exact absurd ⟨Sum.inl i, rfl⟩ hx
    · by_cases hlk : l = k
      · subst hlk; rfl
      · exact absurd ⟨Sum.inr ⟨l, Finset.mem_erase.mpr ⟨hlk, hl⟩⟩, rfl⟩ hx
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at ha
    obtain ⟨b, hb⟩ := ha
    have h1 := congrArg (killCompl (R := κ) ε) hb
    rw [map_mul, killCompl_X_eq_zero, mul_zero] at h1
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, killCompl_rename_app] at h1
      exact h1.symm
    · rintro ⟨y, hy⟩
      rcases y with i | ⟨l, hl⟩
      · cases hy
      · have : l = k := congrArg Subtype.val (Sum.inr_injective hy)
        exact (Finset.mem_erase.mp hl).1 this
  · intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨killCompl ε b, ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    have hm := logBasicMu_sub_rename_killCompl_mem (κ := κ) ε b
    have hle : Ideal.span ((X : _ → MvPowerSeries (Fin n ⊕ {x // x ∈ T}) κ) '' (Set.range ε)ᶜ) ≤
        Ideal.span {X (Sum.inr ⟨k, hk⟩)} := by
      rw [Ideal.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [hcompl x hx]
      exact Ideal.subset_span rfl
    have := hle hm
    rw [← neg_sub]
    exact neg_mem this

end Framework

section Peel

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D} {j : Fin s} {κ : Type u} [Field κ]
  {n : ℕ}

theorem logBasicMu_act_eq_zero
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    (hψX : ∀ k : {k : Fin s // k ≠ j}, ψ (X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    {T : Finset (Fin s)} (hjT : j ∉ T) (M : Type*) [AddCommGroup M]
    [Module (D ⧸ Ideal.span {e j}) M]
    (hkill : ∀ l, l ∉ T → ∀ m : M, Ideal.Quotient.mk (Ideal.span {e j}) (e l) • m = 0)
    {w : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ}
    (hw : w ∈ Ideal.span ((X : _ → MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ) ''
      (Set.range (logBasicMuEmb (n := n) hjT))ᶜ)) (m : M) : ψ w • m = 0 := by
  induction hw using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rcases y with i | ⟨l, hl⟩
    · exact absurd ⟨Sum.inl i, rfl⟩ hy
    · have hlT : l ∉ T := fun hlT => hy ⟨Sum.inr ⟨l, hlT⟩, rfl⟩
      rw [hψX]
      exact hkill l hlT m
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_smul, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_smul, hx, smul_zero]

theorem logBasicMu_finite
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    (hψfin : ψ.Finite)
    (hψX : ∀ k : {k : Fin s // k ≠ j}, ψ (X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    {T : Finset (Fin s)} (hjT : j ∉ T) (M : Type*) [AddCommGroup M]
    [Module (D ⧸ Ideal.span {e j}) M] [Module.Finite (D ⧸ Ideal.span {e j}) M]
    (hkill : ∀ l, l ∉ T → ∀ m : M, Ideal.Quotient.mk (Ideal.span {e j}) (e l) • m = 0) :
    letI := Module.compHom M (logBasicMuRestr ψ hjT)
    Module.Finite (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) M := by
  classical
  set A := D ⧸ Ideal.span {e j}
  set V := MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ
  set VT := MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ
  letI iT : Module VT M := Module.compHom M (logBasicMuRestr ψ hjT)
  letI iV : Module V M := Module.compHom M ψ
  letI : Algebra V A := ψ.toAlgebra
  have : IsScalarTower V A M := ⟨fun v a m => by
    show (ψ v * a) • m = ψ v • (a • m)
    rw [mul_smul]⟩
  have : Module.Finite V A := hψfin
  have : Module.Finite V M := Module.Finite.trans A M
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := V) (M := M)
  refine ⟨⟨S, ?_⟩⟩
  rw [eq_top_iff]
  intro m hm0
  clear hm0
  have hm : m ∈ Submodule.span V (S : Set M) := by rw [hS]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul v x _ hx =>
    have hdec := logBasicMu_sub_rename_killCompl_mem (κ := κ) (logBasicMuEmb (n := n) hjT) v
    have h0 := logBasicMu_act_eq_zero ψ hψX hjT M hkill hdec x
    have hsplit : v • x = (killCompl (logBasicMuEmb (n := n) hjT) v : VT) • x := by
      show ψ v • x = ψ (rename (logBasicMuEmb (n := n) hjT)
        (killCompl (logBasicMuEmb (n := n) hjT) v)) • x
      rw [map_sub, sub_smul, sub_eq_zero] at h0
      exact h0
    rw [hsplit]
    exact Submodule.smul_mem _ _ hx

end Peel

section Peel2

variable {D : Type u} [CommRing D] {s : ℕ} {e : Fin s → D} {j : Fin s} {κ : Type u} [Field κ]
  {n : ℕ}

theorem logBasicMu_mem_span_smul_top_iff {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (x : R) (m : M) :
    m ∈ (Ideal.span {x} • ⊤ : Submodule R M) ↔ ∃ y : M, x • y = m := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem logBasicMu_peel
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    (hψX : ∀ k : {k : Fin s // k ≠ j}, ψ (X (Sum.inr k)) = Ideal.Quotient.mk _ (e k))
    {T : Finset (Fin s)} (hjT : j ∉ T) {k : Fin s} (hk : k ∈ T) (M : Type*) [AddCommGroup M]
    [Module (D ⧸ Ideal.span {e j}) M]
    (hfin : letI := Module.compHom M (logBasicMuRestr ψ hjT)
      Module.Finite (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) M) :
    logBasicMuR ψ hjT M +
        logBasicMuR ψ (T := T.erase k) (fun h => hjT (Finset.mem_of_mem_erase h))
          (Submodule.torsionBy (D ⧸ Ideal.span {e j}) M (Ideal.Quotient.mk _ (e k))) =
      logBasicMuR ψ (T := T.erase k) (fun h => hjT (Finset.mem_of_mem_erase h))
        (M ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {e j}) (e k)} • ⊤ :
          Submodule (D ⧸ Ideal.span {e j}) M)) := by
  classical
  set A := D ⧸ Ideal.span {e j}
  set a : A := Ideal.Quotient.mk (Ideal.span {e j}) (e k) with ha
  set VT := MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ
  set VT' := MvPowerSeries (Fin n ⊕ {x // x ∈ T.erase k}) κ
  have hjT' : j ∉ T.erase k := fun h => hjT (Finset.mem_of_mem_erase h)
  have : IsDomain VT := NoZeroDivisors.to_isDomain _
  have : IsDomain VT' := NoZeroDivisors.to_isDomain _
  letI iT : Module VT M := Module.compHom M (logBasicMuRestr ψ hjT)
  have : Module.Finite VT M := hfin
  set x : VT := X (Sum.inr ⟨k, hk⟩) with hxdef
  have hprime : (Ideal.span {x}).IsPrime := by
    have := LocalInvariant.admissibleFacts_span_X_isPrime (k := κ) ({Sum.inr ⟨k, hk⟩} : Set (Fin n ⊕ {k // k ∈ T}))
    rwa [Set.image_singleton] at this
  have hx0 : x ≠ 0 := fun h => by
    have h1 := congrArg (coeff (Finsupp.single (Sum.inr ⟨k, hk⟩ : Fin n ⊕ {k // k ∈ T}) 1)) h
    rw [hxdef, coeff_X, if_pos rfl, map_zero] at h1
    exact one_ne_zero h1
  have hxa : logBasicMuRestr ψ hjT x = a := by
    simp only [logBasicMuRestr, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      hxdef, rename_X]
    exact hψX _
  have RF := rankFormula_genericRank hx0 M
  set f : VT' →+* VT ⧸ Ideal.span {x} := (Ideal.Quotient.mk (Ideal.span {x})).comp
    (rename (logBasicMuIncl (n := n) (Finset.erase_subset k T))).toRingHom with hf
  have hfbij : Function.Bijective f := logBasicMu_incl_bijective hk
  have hrestr : ∀ b : VT', logBasicMuRestr ψ hjT'  b =
      logBasicMuRestr ψ hjT (rename (logBasicMuIncl (n := n) (Finset.erase_subset k T)) b) :=
    fun b => (logBasicMuRestr_incl ψ (Finset.erase_subset k T) hjT b).symm

  have htors : logBasicMuR ψ hjT' (Submodule.torsionBy A M a) =
      genericRank (VT ⧸ Ideal.span {x}) (Submodule.torsionBy VT M x) := by
    unfold logBasicMuR
    letI : Module VT' (Submodule.torsionBy A M a) := Module.compHom _ (logBasicMuRestr ψ hjT')
    have hmem : ∀ m : M, a • m = 0 ↔ x • m = 0 := by
      intro m
      show a • m = 0 ↔ logBasicMuRestr ψ hjT x • m = 0
      rw [hxa]
    let g : Submodule.torsionBy A M a ≃+ Submodule.torsionBy VT M x :=
      { toFun := fun m => ⟨m.1, (Submodule.mem_torsionBy_iff _ _).mpr
          ((hmem m.1).mp ((Submodule.mem_torsionBy_iff _ _).mp m.2))⟩
        invFun := fun m => ⟨m.1, (Submodule.mem_torsionBy_iff _ _).mpr
          ((hmem m.1).mpr ((Submodule.mem_torsionBy_iff _ _).mp m.2))⟩
        left_inv := fun m => rfl
        right_inv := fun m => rfl
        map_add' := fun m m' => rfl }
    refine logBasicMu_genericRank_congr f hfbij g fun b m => ?_
    apply Subtype.ext
    show logBasicMuRestr ψ hjT' b • m.1 = _
    rw [hrestr]
    rfl

  have hquot : logBasicMuR ψ hjT' (M ⧸ (Ideal.span {a} • ⊤ : Submodule A M)) =
      genericRank (VT ⧸ Ideal.span {x}) (M ⧸ (Ideal.span {x} • ⊤ : Submodule VT M)) := by
    unfold logBasicMuR
    letI : Module VT' (M ⧸ (Ideal.span {a} • ⊤ : Submodule A M)) :=
      Module.compHom _ (logBasicMuRestr ψ hjT')
    have heq : (Ideal.span {a} • ⊤ : Submodule A M).restrictScalars ℤ =
        (Ideal.span {x} • ⊤ : Submodule VT M).restrictScalars ℤ := by
      ext m
      simp only [Submodule.restrictScalars_mem, logBasicMu_mem_span_smul_top_iff]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        show logBasicMuRestr ψ hjT x • y = m
        rw [hxa, hy]
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        rw [← hy]
        show a • y = logBasicMuRestr ψ hjT x • y
        rw [hxa]
    let g : (M ⧸ (Ideal.span {a} • ⊤ : Submodule A M)) ≃+
        (M ⧸ (Ideal.span {x} • ⊤ : Submodule VT M)) :=
      ((Submodule.Quotient.restrictScalarsEquiv ℤ _).symm.trans
        ((Submodule.quotEquivOfEq _ _ heq).trans
          (Submodule.Quotient.restrictScalarsEquiv ℤ _))).toAddEquiv
    refine logBasicMu_genericRank_congr f hfbij g fun b m => ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    show g (Submodule.Quotient.mk (logBasicMuRestr ψ hjT' b • m)) = _
    rw [hrestr]
    rfl
  rw [htors, hquot]
  exact RF

end Peel2

section Reduction

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_pow_le (hD : IsLogGerm D e p₀ N₀) {n : ℕ} (t : Fin n → D)
    (ht : ∀ i, t i ∈ maximalIdeal D)
    (hred : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
        (maximalIdeal D).map (logStratumMk D e) ^ M) :
    ∃ C : ℕ, ∀ k : ℕ, maximalIdeal D ^ (C + k) ≤
      Ideal.span (Set.range t) ^ k ⊔ Ideal.span (Set.range e) := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  obtain ⟨M0, hM0⟩ := hred
  set m := maximalIdeal D
  set It := Ideal.span (Set.range t) with hIt
  set J := (Ideal.span (Set.range e)).radical with hJ
  set π := logStratumMk D e
  have hItm : It ≤ m := by
    rw [hIt, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact ht i
  have hmapt : Ideal.span (Set.range fun i => π (t i)) = It.map π := by
    rw [hIt, Ideal.map_span, ← Set.range_comp]
    rfl

  have hS : ∀ k, m.map π ^ (M0 + k) = (It.map π) ^ k * m.map π ^ M0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, pow_succ, ih, mul_assoc, ← pow_succ, hM0, hmapt, pow_succ]
      ring

  have h1 : ∀ k, m ^ (M0 + k) ≤ It ^ k ⊔ J := by
    intro k
    have hle : (m ^ (M0 + k)).map π ≤ (It ^ k).map π := by
      rw [Ideal.map_pow, hS k, Ideal.map_pow]
      exact (Ideal.mul_mono_right le_top).trans (le_of_eq (Ideal.mul_top _))
    have := Ideal.le_comap_of_map_le hle
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at this
    refine this.trans (sup_le le_sup_left ?_)
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.mem_sup_right hx

  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul m (J : Submodule D D)
  have h2 : ∀ N, c ≤ N → m ^ N ⊓ J ≤ J * m ^ (N - c) := by
    intro N hN
    have := hc N hN
    simp only [smul_eq_mul, Ideal.mul_top] at this
    rw [this]
    exact (Ideal.mul_mono_right inf_le_right).trans (le_of_eq (mul_comm _ _))

  set a := M0 + c with ha
  have h3 : ∀ k, m ^ (a + k) ≤ It ^ k ⊔ J * m ^ k := by
    intro k
    have e1 : m ^ (a + k) ≤ It ^ (c + k) ⊔ J := by
      have := h1 (c + k)
      rwa [← add_assoc] at this
    have e2 : m ^ (a + k) ≤ m ^ (c + k) := Ideal.pow_le_pow_right (by omega)
    have e3 : It ^ (c + k) ≤ m ^ (c + k) := Ideal.pow_right_mono hItm _
    have e4 : m ^ (a + k) ≤ It ^ (c + k) ⊔ (J ⊓ m ^ (c + k)) := by
      rw [← sup_inf_assoc_of_le _ e3]
      exact le_inf e1 e2
    refine e4.trans (sup_le_sup (Ideal.pow_le_pow_right (by omega)) ?_)
    rw [inf_comm]
    have := h2 (c + k) (by omega)
    rwa [Nat.add_sub_cancel_left] at this

  have h4 : ∀ i k, m ^ (i * a + k) ≤ It ^ k ⊔ J ^ i * m ^ k := by
    intro i
    induction i with
    | zero => intro k; simp
    | succ i ih =>
      intro k
      have e1 : m ^ ((i + 1) * a + k) = m ^ (a + (i * a + k)) := by ring_nf
      rw [e1]
      refine (h3 (i * a + k)).trans (sup_le ?_ ?_)
      · exact le_sup_of_le_left (Ideal.pow_le_pow_right (by omega))
      · calc J * m ^ (i * a + k) ≤ J * (It ^ k ⊔ J ^ i * m ^ k) := Ideal.mul_mono_right (ih k)
          _ = J * It ^ k ⊔ J * (J ^ i * m ^ k) := Ideal.mul_sup _ _ _
          _ ≤ It ^ k ⊔ J ^ (i + 1) * m ^ k := by
            refine sup_le_sup ((Ideal.mul_mono_left le_top).trans (le_of_eq (Ideal.top_mul _))) (le_of_eq ?_)
            ring

  obtain ⟨L, hL⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span (Set.range e))
    (IsNoetherian.noetherian _)
  refine ⟨L * a, fun k => (h4 L k).trans (sup_le_sup le_rfl ?_)⟩
  exact ((Ideal.mul_mono_right le_top).trans (le_of_eq (Ideal.mul_top _))).trans hL

end Reduction

structure LogBasicMuData (D : Type u) [CommRing D] [IsLocalRing D] {s : ℕ} (e : Fin s → D) where
  j : Fin s
  κ : Type u
  [fld : Field κ]
  n : ℕ
  ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j}
  dim : ringKrullDim D = ((n + s : ℕ) : WithBot ℕ∞)
  inj : Function.Injective ψ
  fin : ψ.Finite
  coef : ∀ y : D ⧸ Ideal.span {e j}, ∃! c : κ,
    y - ψ (MvPowerSeries.C c) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)
  X_inl : ∀ i, ψ (MvPowerSeries.X (Sum.inl i)) ∈ (maximalIdeal D).map (Ideal.Quotient.mk _)
  X_inr : ∀ k, ψ (MvPowerSeries.X (Sum.inr k)) = Ideal.Quotient.mk _ (e k)
  t : Fin n → D
  t_spec : ∀ i, Ideal.Quotient.mk _ (t i) = ψ (MvPowerSeries.X (Sum.inl i))
  red : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
    Ideal.span (Set.range fun i => logStratumMk D e (t i)) *
      (maximalIdeal D).map (logStratumMk D e) ^ M

attribute [instance] LogBasicMuData.fld

section Lengths

theorem logBasicMu_length_coeff {A : Type*} [CommRing A] [IsLocalRing A] {κ : Type*} [Field κ]
    [Algebra κ A] (hsurj : ∀ y : A, ∃ c : κ, y - algebraMap κ A c ∈ maximalIdeal A)
    (Q : Type*) [AddCommGroup Q] [Module A Q] [Module κ Q] [IsScalarTower κ A Q] :
    Module.length κ Q = Module.length A Q := by
  have : IsLocalHom (algebraMap κ A) := ⟨fun a ha => by
    by_contra h
    rw [isUnit_iff_ne_zero, not_not] at h
    subst h
    simp at ha⟩
  rw [IsLocalRing.length_restrictScalars κ A Q]
  have hs : Function.Surjective (algebraMap (ResidueField κ) (ResidueField A)) := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    obtain ⟨c, hc⟩ := hsurj a
    refine ⟨residue κ c, ?_⟩
    rw [ResidueField.algebraMap_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_sub]
    exact neg_mem hc
  rw [Module.length_eq_of_surjective hs, Module.length_eq_one (ResidueField A) (ResidueField A),
    mul_one]

theorem logBasicMu_smul_top_coe {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : Type*) [AddCommGroup M] [Module S M] (I : Ideal R) :
    letI := Module.compHom M φ
    ((I • ⊤ : Submodule R M) : Set M) = ((I.map φ • ⊤ : Submodule S M) : Set M) := by
  letI := Module.compHom M φ
  ext m
  simp only [SetLike.mem_coe]
  constructor
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr x _
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem φ hr) trivial
    · intro x y hx hy
      exact add_mem hx hy
  · intro hm
    refine Submodule.smul_induction_on hm ?_ ?_
    · intro r hr x _
      induction hr using Submodule.span_induction generalizing x with
      | mem y hy =>
        obtain ⟨z, hz, rfl⟩ := hy
        exact Submodule.smul_mem_smul hz trivial
      | zero => simp
      | add a b _ _ ha hb => rw [add_smul]; exact add_mem (ha x trivial) (hb x trivial)
      | smul a b _ hb => rw [smul_eq_mul, mul_comm, mul_smul]; exact hb _ trivial
    · intro x y hx hy
      exact add_mem hx hy

end Lengths

section Estimate

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem LogBasicMuData.t_mem (hD : IsLogGerm D e p₀ N₀) (Δ : LogBasicMuData D e) (i : Fin Δ.n) :
    Δ.t i ∈ maximalIdeal D := by
  have h := Δ.X_inl i
  rw [← Δ.t_spec i] at h
  have h2 := Ideal.mem_comap.mpr h
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h2
  have hker : Ideal.comap (Ideal.Quotient.mk (Ideal.span {e Δ.j})) ⊥ ≤ maximalIdeal D := by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact (Ideal.span_singleton_le_iff_mem _).mpr (hD.mem_maximalIdeal Δ.j) hx
  exact (sup_le le_rfl hker) h2

theorem LogBasicMuData.nontrivial (hD : IsLogGerm D e p₀ N₀) (Δ : LogBasicMuData D e) :
    Nontrivial (D ⧸ Ideal.span {e Δ.j}) :=
  Ideal.Quotient.nontrivial_iff.mpr fun h => (maximalIdeal.isMaximal D).ne_top
    (eq_top_iff.mpr (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr (hD.mem_maximalIdeal Δ.j)))

theorem logBasicMu_estimate (hD : IsLogGerm D e p₀ N₀) (Δ : LogBasicMuData D e) (M : Type u)
    [AddCommGroup M] [Module (D ⧸ Ideal.span {e Δ.j}) M] [Module.Finite (D ⧸ Ideal.span {e Δ.j}) M]
    (hkill : ∀ l (m : M), Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • m = 0) :
    letI := Module.compHom M (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
    ∃ c e' : ℕ, ∀ k : ℕ,
      Module.length D (M ⧸ (Ideal.span (Set.range Δ.t) ^ k • ⊤ : Submodule D M)) ≤
        ((logBasicMuR Δ.ψ (Finset.notMem_empty Δ.j) M * lengthBoundsCount (Fin Δ.n) k +
          c * (lengthBoundsCount (Fin Δ.n) k - lengthBoundsCount (Fin Δ.n) (k - e')) : ℕ) : ℕ∞) ∧
      ((logBasicMuR Δ.ψ (Finset.notMem_empty Δ.j) M * lengthBoundsCount (Fin Δ.n) k : ℕ) : ℕ∞) ≤
        Module.length D (M ⧸ (Ideal.span (Set.range Δ.t) ^ k • ⊤ : Submodule D M)) +
          ((c * (lengthBoundsCount (Fin Δ.n) k - lengthBoundsCount (Fin Δ.n) (k - e')) : ℕ) : ℕ∞) := by
  classical
  set A := D ⧸ Ideal.span {e Δ.j}
  have h0 : Δ.j ∉ (∅ : Finset (Fin s)) := Finset.notMem_empty Δ.j
  set σ0 := Fin Δ.n ⊕ {k : Fin s // k ∈ (∅ : Finset (Fin s))}
  set V0 := MvPowerSeries σ0 Δ.κ
  set ψ0 := logBasicMuRestr Δ.ψ h0
  have : Nontrivial A := Δ.nontrivial hD
  have : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
    Ideal.Quotient.mk_surjective
  letI iD : Module D M := Module.compHom M (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
  have : IsScalarTower D A M := ⟨fun d a m => by
    show (Ideal.Quotient.mk (Ideal.span {e Δ.j}) d * a) • m =
      Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • (a • m)
    rw [mul_smul]⟩
  letI iV : Module V0 M := Module.compHom M ψ0
  letI : Algebra Δ.κ A := (ψ0.comp MvPowerSeries.C).toAlgebra
  letI iκ : Module Δ.κ M := Module.compHom M (ψ0.comp MvPowerSeries.C)
  have : IsScalarTower Δ.κ V0 M := ⟨fun c v m => by
    show ψ0 (c • v) • m = ψ0 (MvPowerSeries.C c) • (ψ0 v • m)
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, map_mul, mul_smul]
    simp⟩
  have : IsScalarTower Δ.κ A M := ⟨fun c a m => by
    show (ψ0 (MvPowerSeries.C c) * a) • m = ψ0 (MvPowerSeries.C c) • (a • m)
    rw [mul_smul]⟩
  have hkill' : ∀ l, l ∉ (∅ : Finset (Fin s)) → ∀ m : M,
      Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • m = 0 := fun l _ m => hkill l m
  have : Module.Finite V0 M := logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr h0 M hkill'
  have : IsDomain V0 := NoZeroDivisors.to_isDomain _
  obtain ⟨c, e', hest⟩ := lengthBounds_length_estimate (σ := σ0) (κ := Δ.κ) M
  have hcard : Fintype.card σ0 = Fintype.card (Fin Δ.n) := by simp [σ0]
  have hF : ∀ k, lengthBoundsCount σ0 k = lengthBoundsCount (Fin Δ.n) k :=
    LocalInvariant.equalRanks_count_congr hcard

  have hψ0X : ∀ x : σ0, ψ0 (MvPowerSeries.X x) =
      Ideal.Quotient.mk _ (Sum.elim Δ.t (fun k => (absurd k.2 (Finset.notMem_empty k.1))) x) := by
    rintro (i | ⟨k, hk⟩)
    · simp only [ψ0, logBasicMuRestr, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rename_X]
      exact (Δ.t_spec i).symm
    · exact absurd hk (Finset.notMem_empty k)
  have hJ : ∀ k, (lengthBoundsOrderIdeal σ0 Δ.κ k).map ψ0 =
      (Ideal.span (Set.range Δ.t) ^ k).map (Ideal.Quotient.mk (Ideal.span {e Δ.j})) := by
    intro k
    rw [← lengthBounds_pow_span_X_eq_orderIdeal, Ideal.map_pow, Ideal.map_pow, Ideal.map_span,
      Ideal.map_span]
    congr 2
    ext y
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hψ0X]
      rcases x with i | ⟨k, hk⟩
      · exact ⟨i, rfl⟩
      · exact absurd hk (Finset.notMem_empty k)
    · rintro ⟨i, rfl⟩
      exact ⟨Sum.inl i, by rw [hψ0X]; rfl⟩
  have hsurj : ∀ y : A, ∃ c : Δ.κ, y - algebraMap Δ.κ A c ∈ maximalIdeal A := by
    intro y
    obtain ⟨c, hc, -⟩ := Δ.coef y
    refine ⟨c, ?_⟩
    have e1 : algebraMap Δ.κ A c = Δ.ψ (MvPowerSeries.C c) := by
      show ψ0 (MvPowerSeries.C c) = _
      simp only [ψ0, logBasicMuRestr, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rename_C]
    rw [e1, ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
      Ideal.Quotient.mk_surjective]
    exact hc
  have hlen : ∀ k, Module.length Δ.κ (M ⧸ (lengthBoundsOrderIdeal σ0 Δ.κ k • ⊤ : Submodule V0 M)) =
      Module.length D (M ⧸ (Ideal.span (Set.range Δ.t) ^ k • ⊤ : Submodule D M)) := by
    intro k
    set P1 : Submodule V0 M := lengthBoundsOrderIdeal σ0 Δ.κ k • ⊤
    set P2 : Submodule A M := (lengthBoundsOrderIdeal σ0 Δ.κ k).map ψ0 • ⊤
    set P3 : Submodule D M := Ideal.span (Set.range Δ.t) ^ k • ⊤
    have s12 : (P1 : Set M) = (P2 : Set M) := logBasicMu_smul_top_coe ψ0 M _
    have s23 : (P2 : Set M) = (P3 : Set M) := by
      have := logBasicMu_smul_top_coe (Ideal.Quotient.mk (Ideal.span {e Δ.j})) M
        (Ideal.span (Set.range Δ.t) ^ k)
      rw [← hJ] at this
      exact this.symm
    have e12 : (M ⧸ P1) ≃ₗ[Δ.κ] (M ⧸ P2) :=
      (Submodule.Quotient.restrictScalarsEquiv Δ.κ P1).symm.trans
        ((Submodule.quotEquivOfEq (P1.restrictScalars Δ.κ) (P2.restrictScalars Δ.κ)
          (SetLike.coe_injective s12)).trans (Submodule.Quotient.restrictScalarsEquiv Δ.κ P2))
    have e23 : (M ⧸ P2) ≃ₗ[D] (M ⧸ P3) :=
      (Submodule.Quotient.restrictScalarsEquiv D P2).symm.trans
        (Submodule.quotEquivOfEq (P2.restrictScalars D) P3 (SetLike.coe_injective s23))
    rw [e12.length_eq, logBasicMu_length_coeff hsurj (M ⧸ P2),
      ← Module.length_eq_of_surjective (S := D) (R := A) (M := M ⧸ P2)
        Ideal.Quotient.mk_surjective, e23.length_eq]
  refine ⟨c, e', fun k => ?_⟩
  have := hest k
  rw [hlen, hF, hF] at this
  exact this

end Estimate

section Base

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem LogBasicMuData.n_eq (Δ Δ' : LogBasicMuData D e) : Δ.n = Δ'.n := by
  have h := Δ.dim.symm.trans Δ'.dim
  have h2 : ((Δ.n + s : ℕ) : ℕ∞) = ((Δ'.n + s : ℕ) : ℕ∞) := WithBot.coe_injective h
  have h3 : Δ.n + s = Δ'.n + s := by exact_mod_cast h2
  omega

theorem logBasicMu_base_le (hD : IsLogGerm D e p₀ N₀) (Δ Δ' : LogBasicMuData D e)
    (M : Type u) [AddCommGroup M] [Module (D ⧸ Ideal.span {e Δ.j}) M]
    [Module.Finite (D ⧸ Ideal.span {e Δ.j}) M]
    (M' : Type u) [AddCommGroup M'] [Module (D ⧸ Ideal.span {e Δ'.j}) M']
    [Module.Finite (D ⧸ Ideal.span {e Δ'.j}) M'] (g : M ≃+ M')
    (hg : ∀ (d : D) (m : M), g (Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • m) =
      Ideal.Quotient.mk (Ideal.span {e Δ'.j}) d • g m)
    (hkill : ∀ l (m : M), Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • m = 0) :
    logBasicMuR Δ.ψ (Finset.notMem_empty Δ.j) M ≤
      logBasicMuR Δ'.ψ (Finset.notMem_empty Δ'.j) M' := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  have hkill' : ∀ l (m' : M'), Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e l) • m' = 0 := by
    intro l m'
    obtain ⟨m, rfl⟩ := g.surjective m'
    rw [← hg, hkill, map_zero]
  obtain ⟨c, e1, h1⟩ := logBasicMu_estimate hD Δ M hkill
  obtain ⟨c', e1', h1'⟩ := logBasicMu_estimate hD Δ' M' hkill'
  obtain ⟨C, hC⟩ := logBasicMu_pow_le hD Δ.t (Δ.t_mem hD) Δ.red
  letI iD : Module D M := Module.compHom M (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
  letI iD' : Module D M' := Module.compHom M' (Ideal.Quotient.mk (Ideal.span {e Δ'.j}))
  have htm' : Ideal.span (Set.range Δ'.t) ≤ maximalIdeal D := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Δ'.t_mem hD i
  have hsand : ∀ k, Module.length D (M ⧸ (Ideal.span (Set.range Δ.t) ^ k • ⊤ : Submodule D M)) ≤
      Module.length D (M' ⧸ (Ideal.span (Set.range Δ'.t) ^ (k + C) • ⊤ : Submodule D M')) := by
    intro k
    let f : M' →ₗ[D] M :=
      { toFun := g.symm
        map_add' := fun x y => map_add g.symm x y
        map_smul' := fun d m' => by
          show g.symm (Ideal.Quotient.mk (Ideal.span {e Δ'.j}) d • m') =
            Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • g.symm m'
          apply g.injective
          rw [hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] }
    have hle : Ideal.span (Set.range Δ'.t) ^ (k + C) ≤
        Ideal.span (Set.range Δ.t) ^ k ⊔ Ideal.span (Set.range e) :=
      (Ideal.pow_right_mono htm' _).trans (by rw [add_comm]; exact hC k)
    have hzero : ∀ r ∈ Ideal.span (Set.range e), ∀ x : M, r • x = 0 := by
      intro r hr x
      induction hr using Submodule.span_induction generalizing x with
      | mem y hy =>
        obtain ⟨l, rfl⟩ := hy
        exact hkill l x
      | zero => exact zero_smul _ _
      | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
      | smul a b _ hb => rw [smul_eq_mul, mul_smul, hb, smul_zero]
    have hmap : Submodule.map f (Ideal.span (Set.range Δ'.t) ^ (k + C) • ⊤ : Submodule D M') ≤
        (Ideal.span (Set.range Δ.t) ^ k • ⊤ : Submodule D M) := by
      rw [Submodule.map_smul'']
      refine (Submodule.smul_mono_left hle).trans ?_
      rw [Submodule.sup_smul]
      refine sup_le (Submodule.smul_mono le_rfl le_top) ?_
      rw [Submodule.smul_le]
      intro r hr x _
      rw [hzero r hr x]
      exact zero_mem _
    refine Module.length_le_of_surjective
      (Submodule.mapQ _ _ f (Submodule.map_le_iff_le_comap.mp hmap)) ?_
    intro x
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
    refine ⟨Submodule.Quotient.mk (g m), ?_⟩
    simp [f]
  have hn := Δ.n_eq Δ'
  have hF : ∀ k, lengthBoundsCount (Fin Δ'.n) k = lengthBoundsCount (Fin Δ.n) k :=
    LocalInvariant.equalRanks_count_congr (by simp [hn])
  apply lengthBounds_le_of_count (σ := Fin Δ.n) _ _ c c' C e1 e1'
  intro k
  have a1 := (h1 k).2
  have a2 := hsand k
  have a3 := (h1' (k + C)).1
  simp only [hF] at a3
  have key : ((logBasicMuR Δ.ψ (Finset.notMem_empty Δ.j) M * lengthBoundsCount (Fin Δ.n) k : ℕ) : ℕ∞) ≤
      ((logBasicMuR Δ'.ψ (Finset.notMem_empty Δ'.j) M' * lengthBoundsCount (Fin Δ.n) (k + C) +
        c' * (lengthBoundsCount (Fin Δ.n) (k + C) - lengthBoundsCount (Fin Δ.n) (k + C - e1')) +
        c * (lengthBoundsCount (Fin Δ.n) k - lengthBoundsCount (Fin Δ.n) (k - e1)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact a1.trans (add_le_add (a2.trans a3) le_rfl)
  exact_mod_cast key

end Base

section Compare

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_compare (hD : IsLogGerm D e p₀ N₀) (Δ Δ' : LogBasicMuData D e) :
    ∀ (c : ℕ) (T : Finset (Fin s)), T.card = c → ∀ (hjT : Δ.j ∉ T) (hj'T : Δ'.j ∉ T)
      (M : Type u) [AddCommGroup M] [Module (D ⧸ Ideal.span {e Δ.j}) M]
      [Module.Finite (D ⧸ Ideal.span {e Δ.j}) M]
      (M' : Type u) [AddCommGroup M'] [Module (D ⧸ Ideal.span {e Δ'.j}) M']
      [Module.Finite (D ⧸ Ideal.span {e Δ'.j}) M'] (g : M ≃+ M'),
      (∀ (d : D) (m : M), g (Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • m) =
        Ideal.Quotient.mk (Ideal.span {e Δ'.j}) d • g m) →
      (∀ l, l ∉ T → ∀ m : M, Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • m = 0) →
      logBasicMuR Δ.ψ hjT M = logBasicMuR Δ'.ψ hj'T M' := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  intro c
  induction c with
  | zero =>
    intro T hT hjT hj'T M _ _ _ M' _ _ _ g hg hkill
    rw [Finset.card_eq_zero] at hT
    subst hT
    have hgs : ∀ (d : D) (m' : M'), g.symm (Ideal.Quotient.mk (Ideal.span {e Δ'.j}) d • m') =
        Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • g.symm m' := by
      intro d m'
      apply g.injective
      rw [hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hkill' : ∀ l (m' : M'), Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e l) • m' = 0 := by
      intro l m'
      obtain ⟨m, rfl⟩ := g.surjective m'
      rw [← hg, hkill l (Finset.notMem_empty l), map_zero]
    exact le_antisymm (logBasicMu_base_le hD Δ Δ' M M' g hg fun l m =>
        hkill l (Finset.notMem_empty l) m)
      (logBasicMu_base_le hD Δ' Δ M' M g.symm hgs hkill')
  | succ c ih =>
    intro T hT hjT hj'T M _ _ _ M' _ _ _ g hg hkill
    obtain ⟨k, hk⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    set A := D ⧸ Ideal.span {e Δ.j}
    set A' := D ⧸ Ideal.span {e Δ'.j}
    set a : A := Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k) with ha
    set a' : A' := Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e k) with ha'
    have hgs : ∀ (d : D) (m' : M'), g.symm (Ideal.Quotient.mk (Ideal.span {e Δ'.j}) d • m') =
        Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • g.symm m' := by
      intro d m'
      apply g.injective
      rw [hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    have hkill' : ∀ l, l ∉ T → ∀ m' : M', Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e l) • m' = 0 := by
      intro l hl m'
      obtain ⟨m, rfl⟩ := g.surjective m'
      rw [← hg, hkill l hl, map_zero]
    have P := logBasicMu_peel Δ.ψ Δ.X_inr hjT hk M
      (logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr hjT M hkill)
    have P' := logBasicMu_peel Δ'.ψ Δ'.X_inr hj'T hk M'
      (logBasicMu_finite Δ'.ψ Δ'.fin Δ'.X_inr hj'T M' hkill')
    have hcard : (T.erase k).card = c := by rw [Finset.card_erase_of_mem hk]; omega
    have : IsNoetherianRing A := Ideal.Quotient.isNoetherianRing _
    have : IsNoetherianRing A' := Ideal.Quotient.isNoetherianRing _
    have : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
    have : IsNoetherian A' M' := isNoetherian_of_isNoetherianRing_of_finite A' M'

    let gT : Submodule.torsionBy A M a ≃+ Submodule.torsionBy A' M' a' :=
      { toFun := fun m => ⟨g m.1, by
          rw [Submodule.mem_torsionBy_iff, ha', ← hg, ← ha,
            (Submodule.mem_torsionBy_iff _ _).mp m.2, map_zero]⟩
        invFun := fun m => ⟨g.symm m.1, by
          rw [Submodule.mem_torsionBy_iff, ha, ← hgs, ← ha',
            (Submodule.mem_torsionBy_iff _ _).mp m.2, map_zero]⟩
        left_inv := fun m => Subtype.ext (g.symm_apply_apply m.1)
        right_inv := fun m => Subtype.ext (g.apply_symm_apply m.1)
        map_add' := fun m m' => Subtype.ext (map_add g m.1 m'.1) }
    have hT : logBasicMuR Δ.ψ (T := T.erase k) (fun h => hjT (Finset.mem_of_mem_erase h))
        (Submodule.torsionBy (D ⧸ Ideal.span {e Δ.j}) M
          (Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k))) =
        logBasicMuR Δ'.ψ (T := T.erase k) (fun h => hj'T (Finset.mem_of_mem_erase h))
        (Submodule.torsionBy (D ⧸ Ideal.span {e Δ'.j}) M'
          (Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e k))) := ih (T.erase k) hcard (fun h => hjT (Finset.mem_of_mem_erase h))
      (fun h => hj'T (Finset.mem_of_mem_erase h)) (Submodule.torsionBy A M a)
      (Submodule.torsionBy A' M' a') gT (fun d m => Subtype.ext (hg d m.1)) (by
        intro l hl m
        by_cases hlk : l = k
        · subst hlk
          exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp m.2)
        · exact Subtype.ext (hkill l (fun h => hl (Finset.mem_erase.mpr ⟨hlk, h⟩)) m.1))

    let P1 : Submodule A M := Ideal.span {a} • ⊤
    let P1' : Submodule A' M' := Ideal.span {a'} • ⊤
    have hmapZ : (P1.restrictScalars ℤ).map g.toIntLinearEquiv.toLinearMap =
        P1'.restrictScalars ℤ := by
      ext m'
      simp only [Submodule.mem_map, Submodule.restrictScalars_mem, P1, P1',
        logBasicMu_mem_span_smul_top_iff]
      constructor
      · rintro ⟨m, ⟨y, rfl⟩, rfl⟩
        exact ⟨g y, (hg (e k) y).symm⟩
      · rintro ⟨y', rfl⟩
        refine ⟨g.symm (a' • y'), ⟨g.symm y', (hgs (e k) y').symm⟩, ?_⟩
        simp
    let gQ : (M ⧸ P1) ≃+ (M' ⧸ P1') :=
      ((Submodule.Quotient.restrictScalarsEquiv ℤ P1).symm.trans
        ((Submodule.Quotient.equiv _ _ g.toIntLinearEquiv hmapZ).trans
          (Submodule.Quotient.restrictScalarsEquiv ℤ P1'))).toAddEquiv
    have hQ : logBasicMuR Δ.ψ (T := T.erase k) (fun h => hjT (Finset.mem_of_mem_erase h))
        (M ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k)} • ⊤ :
          Submodule (D ⧸ Ideal.span {e Δ.j}) M)) =
        logBasicMuR Δ'.ψ (T := T.erase k) (fun h => hj'T (Finset.mem_of_mem_erase h))
        (M' ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e k)} • ⊤ :
          Submodule (D ⧸ Ideal.span {e Δ'.j}) M')) := ih (T.erase k) hcard (fun h => hjT (Finset.mem_of_mem_erase h))
      (fun h => hj'T (Finset.mem_of_mem_erase h)) (M ⧸ P1) (M' ⧸ P1') gQ (by
        intro d q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        show Submodule.Quotient.mk (g (Ideal.Quotient.mk (Ideal.span {e Δ.j}) d • m)) =
          Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {e Δ'.j}) d • g m)
        rw [hg]) (by
        intro l hl q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        by_cases hlk : l = k
        · subst hlk
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact (logBasicMu_mem_span_smul_top_iff _ _).mpr ⟨m, rfl⟩
        · rw [← Submodule.Quotient.mk_smul,
            hkill l (fun h => hl (Finset.mem_erase.mpr ⟨hlk, h⟩)) m, Submodule.Quotient.mk_zero])
    omega

end Compare

section Top

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMuR_congr_T {j : Fin s} {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    {T T' : Finset (Fin s)} (h : T = T') (hjT : j ∉ T) (hjT' : j ∉ T') (M : Type*)
    [AddCommGroup M] [Module (D ⧸ Ideal.span {e j}) M] :
    logBasicMuR ψ hjT M = logBasicMuR ψ hjT' M := by
  subst h
  rfl

theorem LogBasicMuData.rank_eq (Δ : LogBasicMuData D e) :
    (letI := Δ.ψ.toModule;
      genericRank (MvPowerSeries (Fin Δ.n ⊕ {k : Fin s // k ≠ Δ.j}) Δ.κ)
        (D ⧸ Ideal.span {e Δ.j})) =
      logBasicMuR Δ.ψ (Finset.notMem_erase Δ.j Finset.univ) (D ⧸ Ideal.span {e Δ.j}) := by
  classical
  set ε := logBasicMuEmb (n := Δ.n) (Finset.notMem_erase Δ.j Finset.univ) with hε
  have hrange : ∀ x, x ∈ Set.range ε := by
    rintro (i | ⟨k, hk⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩, rfl⟩
  have hbij : Function.Bijective (rename (R := Δ.κ) ε) := by
    refine ⟨rename_injective ε, fun p => ⟨killCompl ε p, ?_⟩⟩
    have hm := logBasicMu_sub_rename_killCompl_mem (κ := Δ.κ) ε p
    have hempty : (Set.range ε)ᶜ = ∅ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact hrange x
    rw [hempty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot, sub_eq_zero] at hm
    exact hm.symm
  unfold logBasicMuR
  letI := Δ.ψ.toModule
  have : IsDomain (MvPowerSeries (Fin Δ.n ⊕ {k : Fin s // k ≠ Δ.j}) Δ.κ) :=
    NoZeroDivisors.to_isDomain _
  letI := Module.compHom (D ⧸ Ideal.span {e Δ.j}) (logBasicMuRestr Δ.ψ
    (Finset.notMem_erase Δ.j Finset.univ))
  have : IsDomain (MvPowerSeries (Fin Δ.n ⊕ {k // k ∈ Finset.univ.erase Δ.j}) Δ.κ) :=
    NoZeroDivisors.to_isDomain _
  exact (logBasicMu_genericRank_congr (rename (R := Δ.κ) ε).toRingHom hbij
    (AddEquiv.refl _) fun a m => rfl).symm

theorem logBasicMu_mem_nonZeroDivisors (hD : IsLogGerm D e p₀ N₀) (j : Fin s) :
    e j ∈ nonZeroDivisors D := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  have hred : IsReduced D := hD.isReduced
  obtain ⟨n, -, hn, hmin⟩ := hD.equidimensional
  have hnot : ∀ P ∈ minimalPrimes D, e j ∉ P := by
    intro P hP hjP
    have hPp : P.IsPrime := hP.1.1
    have hPmin : P ∈ (Ideal.span (e '' (({j} : Finset (Fin s)) : Set (Fin s)))).minimalPrimes := by
      refine ⟨⟨hPp, ?_⟩, fun Q hQ hQP => ?_⟩
      · rw [Finset.coe_singleton, Set.image_singleton, Ideal.span_le, Set.singleton_subset_iff]
        exact hjP
      · have hQp : Q.IsPrime := hQ.1
        obtain ⟨P0, hP0, hP0Q⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal D)) (J := Q) bot_le
        have := hP.2 ⟨hP0.1.1, bot_le⟩ (hP0Q.trans hQP)
        exact this.trans hP0Q
    have h1 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD {j} hPmin
    rw [hmin P hP, hn, Finset.card_singleton] at h1
    have h2 : ((n + 1 : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by exact_mod_cast h1
    have h3 : n + 1 = n := by exact_mod_cast h2
    omega
  have key : ∀ x : D, x * e j = 0 → x = 0 := by
    intro x hx
    have hmem : ∀ P ∈ minimalPrimes D, x ∈ P := by
      intro P hP
      have hPp : P.IsPrime := hP.1.1
      have : x * e j ∈ P := by rw [hx]; exact zero_mem _
      rcases hPp.mem_or_mem this with h | h
      · exact h
      · exact absurd h (hnot P hP)
    have hx' : x ∈ (⊥ : Ideal D).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      exact Submodule.mem_sInf.mpr hmem
    obtain ⟨k, hk⟩ := hx'
    exact IsReduced.eq_zero x ⟨k, by simpa using hk⟩
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

end Top

section Swap

variable {D : Type u} [CommRing D]

def logBasicMuColonEquiv (a b : D) :
    (↥(Submodule.colon (Ideal.span {a}) {b}) ⧸
        Submodule.comap (Submodule.colon (Ideal.span {a}) {b}).subtype (Ideal.span {a})) ≃ₗ[D]
      Submodule.torsionBy (D ⧸ Ideal.span {a}) (D ⧸ Ideal.span {a})
        (Ideal.Quotient.mk (Ideal.span {a}) b) := by
  classical
  let L : ↥(Submodule.colon (Ideal.span {a}) {b}) →ₗ[D]
      Submodule.torsionBy (D ⧸ Ideal.span {a}) (D ⧸ Ideal.span {a})
        (Ideal.Quotient.mk (Ideal.span {a}) b) :=
    { toFun := fun y => ⟨Ideal.Quotient.mk _ y.1, by
        rw [Submodule.mem_torsionBy_iff, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
          mul_comm]
        have := y.2
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at this
        exact this⟩
      map_add' := fun y y' => Subtype.ext (map_add _ _ _)
      map_smul' := fun d y => Subtype.ext (by
        show Ideal.Quotient.mk _ (d * y.1) = algebraMap D (D ⧸ Ideal.span {a}) d *
          Ideal.Quotient.mk _ y.1
        rw [map_mul]
        rfl) }
  have hsurj : Function.Surjective L := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ Submodule.colon (Ideal.span {a}) {b} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← Ideal.Quotient.eq_zero_iff_mem,
        map_mul]
      exact (Submodule.mem_torsionBy_iff _ _).mp hx
    exact ⟨⟨y, hy⟩, rfl⟩
  have hker : LinearMap.ker L =
      Submodule.comap (Submodule.colon (Ideal.span {a}) {b}).subtype (Ideal.span {a}) := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h
      exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)

theorem logBasicMu_exists_torsion_equiv {a b : D} (ha : a ∈ nonZeroDivisors D)
    (hb : b ∈ nonZeroDivisors D) :
    ∃ g : Submodule.torsionBy (D ⧸ Ideal.span {a}) (D ⧸ Ideal.span {a})
        (Ideal.Quotient.mk (Ideal.span {a}) b) ≃+
      Submodule.torsionBy (D ⧸ Ideal.span {b}) (D ⧸ Ideal.span {b})
        (Ideal.Quotient.mk (Ideal.span {b}) a),
      ∀ (d : D) m, g (Ideal.Quotient.mk (Ideal.span {a}) d • m) =
        Ideal.Quotient.mk (Ideal.span {b}) d • g m := by
  obtain ⟨esw⟩ := rankFormula_swap ha hb
  let G := ((logBasicMuColonEquiv a b).symm.trans esw).trans (logBasicMuColonEquiv b a)
  refine ⟨G.toAddEquiv, fun d m => ?_⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {a}) d • m = d • m := algebraMap_smul _ d m
  have h2 : Ideal.Quotient.mk (Ideal.span {b}) d • G m = d • G m := algebraMap_smul _ d (G m)
  show G (Ideal.Quotient.mk (Ideal.span {a}) d • m) = Ideal.Quotient.mk (Ideal.span {b}) d • G m
  rw [h1, h2, map_smul]

theorem logBasicMu_exists_quot_equiv (a b : D) :
    ∃ g : ((D ⧸ Ideal.span {a}) ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {a}) b} • ⊤ :
        Submodule (D ⧸ Ideal.span {a}) (D ⧸ Ideal.span {a}))) ≃+
      ((D ⧸ Ideal.span {b}) ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {b}) a} • ⊤ :
        Submodule (D ⧸ Ideal.span {b}) (D ⧸ Ideal.span {b}))),
      ∀ (d : D) m, g (Ideal.Quotient.mk (Ideal.span {a}) d • m) =
        Ideal.Quotient.mk (Ideal.span {b}) d • g m := by
  classical
  have key : ∀ a b : D, ∃ E : ((D ⧸ Ideal.span {a}) ⧸ (Ideal.span {(Ideal.Quotient.mk (Ideal.span {a}) b)} • ⊤ : Submodule (D ⧸ Ideal.span {a}) (D ⧸ Ideal.span {a}))) ≃ₗ[D]
      (D ⧸ (Ideal.span {a} ⊔ Ideal.span {b})), True := by
    intro a b
    let L : D →ₗ[D] ((D ⧸ Ideal.span {a}) ⧸ (Ideal.span {Ideal.Quotient.mk (Ideal.span {a}) b} • ⊤ :
        Submodule (D ⧸ Ideal.span {a}) (D ⧸ Ideal.span {a}))) :=
      { toFun := fun d => Submodule.Quotient.mk (Ideal.Quotient.mk _ d)
        map_add' := fun x y => by rw [map_add, Submodule.Quotient.mk_add]
        map_smul' := fun d x => by
          show Submodule.Quotient.mk (Ideal.Quotient.mk _ (d * x)) =
            Submodule.Quotient.mk (algebraMap D (D ⧸ Ideal.span {a}) d • Ideal.Quotient.mk _ x)
          rw [map_mul]
          rfl }
    have hsurj : Function.Surjective L := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨x, rfl⟩
    have hker : LinearMap.ker L = Ideal.span {a} ⊔ Ideal.span {b} := by
      ext d
      simp only [LinearMap.mem_ker, L, LinearMap.coe_mk, AddHom.coe_mk,
        Submodule.Quotient.mk_eq_zero, logBasicMu_mem_span_smul_top_iff]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq] at hy
        rw [Submodule.mem_sup]
        refine ⟨d - b * y0, ?_, b * y0, Ideal.mem_span_singleton'.mpr ⟨y0, mul_comm _ _⟩, by ring⟩
        rw [← neg_sub]
        exact neg_mem hy
      · intro hd
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hd
        obtain ⟨y0, rfl⟩ := Ideal.mem_span_singleton'.mp hv
        refine ⟨Ideal.Quotient.mk _ y0, ?_⟩
        rw [smul_eq_mul, ← map_mul, Ideal.Quotient.eq]
        have : y0 * b - (u + y0 * b) = -u := by ring
        rw [mul_comm, this]
        exact neg_mem hu
    exact ⟨((Submodule.quotEquivOfEq _ _ hker.symm).trans (L.quotKerEquivOfSurjective hsurj)).symm,
      trivial⟩
  obtain ⟨E1, -⟩ := key a b
  obtain ⟨E2, -⟩ := key b a
  let G := (E1.trans (Submodule.quotEquivOfEq _ _ (sup_comm _ _))).trans E2.symm
  refine ⟨G.toAddEquiv, fun d m => ?_⟩
  have h1 : Ideal.Quotient.mk (Ideal.span {a}) d • m = d • m := algebraMap_smul _ d m
  have h2 : Ideal.Quotient.mk (Ideal.span {b}) d • G m = d • G m := algebraMap_smul _ d (G m)
  show G (Ideal.Quotient.mk (Ideal.span {a}) d • m) = Ideal.Quotient.mk (Ideal.span {b}) d • G m
  rw [h1, h2, map_smul]

end Swap

section Main

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_rank_eq (hD : IsLogGerm D e p₀ N₀) (Δ Δ' : LogBasicMuData D e) :
    logBasicMuR Δ.ψ (Finset.notMem_erase Δ.j Finset.univ) (D ⧸ Ideal.span {e Δ.j}) =
      logBasicMuR Δ'.ψ (Finset.notMem_erase Δ'.j Finset.univ) (D ⧸ Ideal.span {e Δ'.j}) := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  have hA : IsNoetherianRing (D ⧸ Ideal.span {e Δ.j}) := Ideal.Quotient.isNoetherianRing _
  have hA' : IsNoetherianRing (D ⧸ Ideal.span {e Δ'.j}) := Ideal.Quotient.isNoetherianRing _
  have hzero : ∀ (j : Fin s) (m : D ⧸ Ideal.span {e j}),
      Ideal.Quotient.mk (Ideal.span {e j}) (e j) • m = 0 := by
    intro j m
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]
  by_cases hjj : Δ.j = Δ'.j
  · have hj'T : Δ'.j ∉ Finset.univ.erase Δ.j := by rw [← hjj]; exact Finset.notMem_erase _ _
    rw [logBasicMuR_congr_T Δ'.ψ (show Finset.univ.erase Δ'.j = Finset.univ.erase Δ.j by
      rw [hjj]) _ hj'T]
    have hI : Ideal.span {e Δ.j} = Ideal.span {e Δ'.j} := by rw [hjj]
    refine logBasicMu_compare hD Δ Δ' _ (Finset.univ.erase Δ.j) rfl _ hj'T _ _
      (Ideal.quotEquivOfEq hI).toAddEquiv (fun d m => ?_) (fun l hl m => ?_)
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
      simp only [smul_eq_mul, RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, map_mul,
        Ideal.quotEquivOfEq_mk]
    · have : l = Δ.j := by simpa using hl
      subst this
      exact hzero _ m
  · have hk : Δ'.j ∈ Finset.univ.erase Δ.j := Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ _⟩
    have hk' : Δ.j ∈ Finset.univ.erase Δ'.j := Finset.mem_erase.mpr ⟨hjj, Finset.mem_univ _⟩
    have hkill0 : ∀ l, l ∉ Finset.univ.erase Δ.j → ∀ m : D ⧸ Ideal.span {e Δ.j},
        Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • m = 0 := by
      intro l hl m
      have : l = Δ.j := by simpa using hl
      subst this
      exact hzero _ m
    have hkill1 : ∀ l, l ∉ Finset.univ.erase Δ'.j → ∀ m : D ⧸ Ideal.span {e Δ'.j},
        Ideal.Quotient.mk (Ideal.span {e Δ'.j}) (e l) • m = 0 := by
      intro l hl m
      have : l = Δ'.j := by simpa using hl
      subst this
      exact hzero _ m
    have P := logBasicMu_peel Δ.ψ Δ.X_inr (Finset.notMem_erase Δ.j Finset.univ) hk
      (D ⧸ Ideal.span {e Δ.j})
      (logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr (Finset.notMem_erase Δ.j Finset.univ) _ hkill0)
    have P' := logBasicMu_peel Δ'.ψ Δ'.X_inr (Finset.notMem_erase Δ'.j Finset.univ) hk'
      (D ⧸ Ideal.span {e Δ'.j})
      (logBasicMu_finite Δ'.ψ Δ'.fin Δ'.X_inr (Finset.notMem_erase Δ'.j Finset.univ) _ hkill1)
    have hTT : (Finset.univ.erase Δ'.j).erase Δ.j = (Finset.univ.erase Δ.j).erase Δ'.j := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    have hj1 : Δ.j ∉ (Finset.univ.erase Δ.j).erase Δ'.j := fun h =>
      Finset.notMem_erase Δ.j Finset.univ (Finset.mem_of_mem_erase h)
    have hj2 : Δ'.j ∉ (Finset.univ.erase Δ.j).erase Δ'.j := Finset.notMem_erase _ _
    rw [logBasicMuR_congr_T Δ'.ψ hTT _ hj2, logBasicMuR_congr_T Δ'.ψ hTT _ hj2] at P'
    have hkill2 : ∀ l, l ∉ (Finset.univ.erase Δ.j).erase Δ'.j → l = Δ.j ∨ l = Δ'.j := by
      intro l hl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and, not_not] at hl
      by_cases h : l = Δ'.j
      · exact Or.inr h
      · exact Or.inl (hl h)
    obtain ⟨gT, hgT⟩ := logBasicMu_exists_torsion_equiv (logBasicMu_mem_nonZeroDivisors hD Δ.j)
      (logBasicMu_mem_nonZeroDivisors hD Δ'.j)
    obtain ⟨gQ, hgQ⟩ := logBasicMu_exists_quot_equiv (e Δ.j) (e Δ'.j)
    have hT := logBasicMu_compare hD Δ Δ' _ ((Finset.univ.erase Δ.j).erase Δ'.j) rfl hj1 hj2
      _ _ gT hgT (by
        intro l hl m
        rcases hkill2 l hl with rfl | rfl
        · exact Subtype.ext (hzero _ m.1)
        · exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp m.2))
    have hQ := logBasicMu_compare hD Δ Δ' _ ((Finset.univ.erase Δ.j).erase Δ'.j) rfl hj1 hj2
      _ _ gQ hgQ (by
        intro l hl q
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rcases hkill2 l hl with rfl | rfl
        · rw [← Submodule.Quotient.mk_smul, hzero, Submodule.Quotient.mk_zero]
        · rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
          exact (logBasicMu_mem_span_smul_top_iff _ _).mpr ⟨m, rfl⟩)
    omega

theorem logBasicMu_exists_data {r : ℕ} (hr : r ∈ logMuRanks D e) :
    ∃ Δ : LogBasicMuData D e,
      r = logBasicMuR Δ.ψ (Finset.notMem_erase Δ.j Finset.univ) (D ⧸ Ideal.span {e Δ.j}) := by
  obtain ⟨j, κ, fld, n, ψ, hdim, hinj, hfin, hcoef, hinl, hinr, ⟨t, ht, hred⟩, rfl⟩ := hr
  let Δ : LogBasicMuData D e :=
    { j := j, κ := κ, fld := fld, n := n, ψ := ψ, dim := hdim, inj := hinj, fin := hfin,
      coef := hcoef, X_inl := hinl, X_inr := hinr, t := t, t_spec := ht, red := hred }
  exact ⟨Δ, Δ.rank_eq⟩

theorem logBasicMu_eq_of_mem (hD : IsLogGerm D e p₀ N₀) {r r' : ℕ} (hr : r ∈ logMuRanks D e)
    (hr' : r' ∈ logMuRanks D e) : r = r' := by
  obtain ⟨Δ, rfl⟩ := logBasicMu_exists_data hr
  obtain ⟨Δ', rfl⟩ := logBasicMu_exists_data hr'
  exact logBasicMu_rank_eq hD Δ Δ'

end Main

section Stratum

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_withBot_add_eq {x : WithBot ℕ∞} {c n : ℕ} (h : x + (c : WithBot ℕ∞) = n) :
    ∃ a : ℕ, x = a ∧ a + c = n := by
  induction x using WithBot.recBotCoe with
  | bot => simp at h
  | coe y =>
    induction y using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((⊤ : ℕ∞) : WithBot ℕ∞) + (c : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
      rw [this] at h
      exact absurd h (by exact_mod_cast (ENat.top_ne_natCast n))
    | coe a =>
      refine ⟨a, rfl, ?_⟩
      exact_mod_cast h

theorem logBasicMu_mul_mem_radical (hD : IsLogGerm D e p₀ N₀) {S : Finset (Fin s)} {k : Fin s}
    (hk : k ∉ S) {x : D} (hx : x * e k ∈ (Ideal.span (e '' (S : Set (Fin s)))).radical) :
    x ∈ (Ideal.span (e '' (S : Set (Fin s)))).radical := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  obtain ⟨n, -, hn, -⟩ := hD.equidimensional
  rw [← Ideal.sInf_minimalPrimes] at hx ⊢
  refine Submodule.mem_sInf.mpr fun (Q : Ideal D) hQ => ?_
  have hQp : Q.IsPrime := hQ.1.1
  have hxQ := Submodule.mem_sInf.mp hx Q hQ
  rcases hQp.mem_or_mem hxQ with h | h
  · exact h
  · exfalso
    have hle : Ideal.span (e '' ((insert k S : Finset (Fin s)) : Set (Fin s))) ≤ Q := by
      rw [Ideal.span_le]
      rintro _ ⟨l, hl, rfl⟩
      rw [Finset.coe_insert, Set.mem_insert_iff] at hl
      rcases hl with rfl | hl
      · exact h
      · exact hQ.1.2 (Ideal.subset_span ⟨l, hl, rfl⟩)
    obtain ⟨Q', hQ', hQ'Q⟩ := Ideal.exists_minimalPrimes_le hle
    have h1 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD S hQ
    have h2 := logBasicMu_ringKrullDim_quotient_of_mem_minimalPrimes hD (insert k S) hQ'
    have h3 : ringKrullDim (D ⧸ Q) ≤ ringKrullDim (D ⧸ Q') :=
      ringKrullDim_le_of_surjective (Ideal.Quotient.factor hQ'Q)
        (Ideal.Quotient.factor_surjective hQ'Q)
    rw [hn] at h1 h2
    obtain ⟨a, ha, ha'⟩ := logBasicMu_withBot_add_eq h1
    obtain ⟨b, hb, hb'⟩ := logBasicMu_withBot_add_eq h2
    rw [ha, hb] at h3
    have h4 : a ≤ b := by exact_mod_cast h3
    rw [Finset.card_insert_of_notMem hk] at hb'
    omega

theorem logBasicMu_genericRank_le_of_surjective {V M N : Type*} [CommRing V] [IsDomain V]
    [AddCommGroup M] [Module V M] [Module.Finite V M] [AddCommGroup N] [Module V N]
    (f : M →ₗ[V] N) (hf : Function.Surjective f) : genericRank V N ≤ genericRank V M := by
  have := genericRank_eq_add_of_exact (LinearMap.ker f).subtype f (LinearMap.ker f).injective_subtype
    hf (by rw [Submodule.range_subtype])
  omega

end Stratum

section Chain

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMuR_le_of_surjective {j : Fin s} {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    {T : Finset (Fin s)} (hjT : j ∉ T) {M N : Type*} [AddCommGroup M]
    [Module (D ⧸ Ideal.span {e j}) M] [AddCommGroup N] [Module (D ⧸ Ideal.span {e j}) N]
    (f : M →ₗ[D ⧸ Ideal.span {e j}] N) (hf : Function.Surjective f)
    (hfin : letI := Module.compHom M (logBasicMuRestr ψ hjT)
      Module.Finite (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) M) :
    logBasicMuR ψ hjT N ≤ logBasicMuR ψ hjT M := by
  unfold logBasicMuR
  letI := Module.compHom M (logBasicMuRestr ψ hjT)
  letI := Module.compHom N (logBasicMuRestr ψ hjT)
  have : IsDomain (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) := NoZeroDivisors.to_isDomain _
  have : Module.Finite (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) M := hfin
  exact logBasicMu_genericRank_le_of_surjective
    { toFun := f, map_add' := f.map_add, map_smul' := fun v m => f.map_smul _ m } hf

theorem logBasicMuR_eq_zero_of_subsingleton {j : Fin s} {κ : Type u} [Field κ] {n : ℕ}
    (ψ : MvPowerSeries (Fin n ⊕ {k : Fin s // k ≠ j}) κ →+* D ⧸ Ideal.span {e j})
    {T : Finset (Fin s)} (hjT : j ∉ T) (M : Type*) [AddCommGroup M]
    [Module (D ⧸ Ideal.span {e j}) M] [Subsingleton M] : logBasicMuR ψ hjT M = 0 := by
  unfold logBasicMuR
  letI := Module.compHom M (logBasicMuRestr ψ hjT)
  have : IsDomain (MvPowerSeries (Fin n ⊕ {k // k ∈ T}) κ) := NoZeroDivisors.to_isDomain _
  rw [finiteAlgebraRank_genericRank_eq_finrank]
  exact Module.finrank_zero_of_subsingleton

theorem logBasicMu_span_le_radical (j : Fin s) {T : Finset (Fin s)} (hjT : j ∉ T) :
    Ideal.span {e j} ≤ (Ideal.span (e '' ((Finset.univ \ T : Finset (Fin s)) : Set (Fin s)))).radical :=
  ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span (Set.mem_image_of_mem e
    (by simp [hjT] : j ∈ ((Finset.univ \ T : Finset (Fin s)) : Set (Fin s)))))).trans
    Ideal.le_radical

abbrev logBasicMuNMod (j : Fin s) {T : Finset (Fin s)} (hjT : j ∉ T) :
    Module (D ⧸ Ideal.span {e j})
      (D ⧸ (Ideal.span (e '' ((Finset.univ \ T : Finset (Fin s)) : Set (Fin s)))).radical) :=
  (Ideal.Quotient.factor (logBasicMu_span_le_radical j hjT)).toModule

theorem logBasicMu_chain (hD : IsLogGerm D e p₀ N₀) (Δ : LogBasicMuData D e) :
    ∀ (c : ℕ) (T : Finset (Fin s)), T.card = c → ∀ (hjT : Δ.j ∉ T),
      (letI := logBasicMuNMod (e := e) Δ.j (Finset.notMem_empty Δ.j);
        logBasicMuR Δ.ψ (Finset.notMem_empty Δ.j)
          (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) : Set (Fin s)))).radical)) ≤
      (letI := logBasicMuNMod (e := e) Δ.j hjT;
        logBasicMuR Δ.ψ hjT
          (D ⧸ (Ideal.span (e '' ((Finset.univ \ T : Finset (Fin s)) : Set (Fin s)))).radical)) := by
  classical
  have : IsNoetherianRing D := hD.isNoetherianRing
  intro c
  induction c with
  | zero =>
    intro T hT hjT
    rw [Finset.card_eq_zero] at hT
    subst hT
    exact le_rfl
  | succ c ih =>
    intro T hT hjT
    obtain ⟨k, hk⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    set A := D ⧸ Ideal.span {e Δ.j}
    set I := (Ideal.span (e '' ((Finset.univ \ T : Finset (Fin s)) : Set (Fin s)))).radical with hI
    have hjT' : Δ.j ∉ T.erase k := fun h => hjT (Finset.mem_of_mem_erase h)
    set I' := (Ideal.span (e '' ((Finset.univ \ T.erase k : Finset (Fin s)) : Set (Fin s)))).radical
      with hI'
    letI iM : Module A (D ⧸ I) := logBasicMuNMod (e := e) Δ.j hjT
    letI iN : Module A (D ⧸ I') := logBasicMuNMod (e := e) Δ.j hjT'
    have hsmul : ∀ (d : D) (x : D), Ideal.Quotient.mk (Ideal.span {e Δ.j}) d •
        Ideal.Quotient.mk I x = Ideal.Quotient.mk I (d * x) := fun d x => by
      rw [map_mul]; rfl
    have hsmul' : ∀ (d : D) (x : D), Ideal.Quotient.mk (Ideal.span {e Δ.j}) d •
        Ideal.Quotient.mk I' x = Ideal.Quotient.mk I' (d * x) := fun d x => by
      rw [map_mul]; rfl
    have hkillM : ∀ l, l ∉ T → ∀ m : D ⧸ I, Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • m = 0 := by
      intro l hl m
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [hsmul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.le_radical (Ideal.subset_span ⟨l, by simp [hl], rfl⟩))
    have hfinA : Module.Finite A (D ⧸ I) :=
      RingHom.Finite.of_surjective (Ideal.Quotient.factor (logBasicMu_span_le_radical Δ.j hjT))
        (Ideal.Quotient.factor_surjective _)
    have P := logBasicMu_peel Δ.ψ Δ.X_inr hjT hk (D ⧸ I)
      (logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr hjT (D ⧸ I) hkillM)

    have hsub : Subsingleton (Submodule.torsionBy A (D ⧸ I)
        (Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k))) := by
      refine ⟨fun a b => ?_⟩
      have h0 : ∀ m : Submodule.torsionBy A (D ⧸ I) (Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k)),
          m = 0 := by
        rintro ⟨m, hm⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
        rw [Submodule.mem_torsionBy_iff, hsmul, Ideal.Quotient.eq_zero_iff_mem, mul_comm] at hm
        have hkS : k ∉ (Finset.univ \ T : Finset (Fin s)) := by simp [hk]
        have := logBasicMu_mul_mem_radical hD hkS hm
        exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr this)
      rw [h0 a, h0 b]
    have hT0 := logBasicMuR_eq_zero_of_subsingleton Δ.ψ hjT'
      (Submodule.torsionBy A (D ⧸ I) (Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k)))

    have hII' : I ≤ I' := by
      rw [hI, hI']
      refine Ideal.radical_mono (Ideal.span_mono (Set.image_mono ?_))
      intro l hl
      simp only [Finset.coe_sdiff, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, true_and,
        Finset.mem_coe, Finset.mem_erase, not_and] at hl ⊢
      exact fun _ h => hl h
    have hkI' : e k ∈ I' := Ideal.le_radical (Ideal.subset_span ⟨k, by simp, rfl⟩)
    let F : (D ⧸ I) →ₗ[A] (D ⧸ I') :=
      { toFun := Ideal.Quotient.factor hII'
        map_add' := map_add _
        map_smul' := fun a m => by
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
          obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective a
          rw [hsmul, RingHom.id_apply, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, hsmul'] }
    have hFk : (Ideal.span {Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k)} • ⊤ :
        Submodule A (D ⧸ I)) ≤ LinearMap.ker F := by
      rw [Submodule.smul_le]
      intro r hr m _
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective m
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [LinearMap.mem_ker, ← map_mul, hsmul]
      show Ideal.Quotient.mk I' (d * e k * x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hkI')
    let G := (Ideal.span {Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k)} • ⊤ :
        Submodule A (D ⧸ I)).liftQ F hFk
    have hG : Function.Surjective G := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk I x), rfl⟩
    have hkillQ : ∀ l, l ∉ T.erase k → ∀ q : (D ⧸ I) ⧸
        (Ideal.span {Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k)} • ⊤ : Submodule A (D ⧸ I)),
        Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • q = 0 := by
      intro l hl q
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      by_cases hlk : l = k
      · subst hlk
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact (logBasicMu_mem_span_smul_top_iff _ _).mpr ⟨m, rfl⟩
      · rw [← Submodule.Quotient.mk_smul, hkillM l (fun h => hl (Finset.mem_erase.mpr ⟨hlk, h⟩)) m,
          Submodule.Quotient.mk_zero]
    have hle := logBasicMuR_le_of_surjective Δ.ψ hjT' G hG
      (logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr hjT' _ hkillQ)
    have hcard : (T.erase k).card = c := by rw [Finset.card_erase_of_mem hk]; omega
    have hih := ih (T.erase k) hcard hjT'
    have hT0' : logBasicMuR Δ.ψ hjT' (Submodule.torsionBy (D ⧸ Ideal.span {e Δ.j}) (D ⧸ I)
        (Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k))) = 0 := hT0
    have hfin' : logBasicMuR Δ.ψ hjT (D ⧸ I) +
        logBasicMuR Δ.ψ hjT' (Submodule.torsionBy (D ⧸ Ideal.span {e Δ.j}) (D ⧸ I)
          (Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e k))) = logBasicMuR Δ.ψ hjT (D ⧸ I) := by
      rw [hT0', add_zero]
    exact le_trans hih (le_trans hle (le_of_eq (P.symm.trans hfin')))

end Chain

section StratumProjection

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_ringKrullDim_quotient_radical (I : Ideal D) :
    ringKrullDim (D ⧸ I.radical) = ringKrullDim (D ⧸ I) := by
  rw [ringKrullDim_quotient, ringKrullDim_quotient, PrimeSpectrum.zeroLocus_radical]

def logBasicMuSeriesEquiv {σ κ κ' : Type*} [Field κ] [Field κ'] (ι : κ ≃+* κ') :
    MvPowerSeries σ κ ≃+* MvPowerSeries σ κ' where
  toFun := MvPowerSeries.map (ι : κ →+* κ')
  invFun := MvPowerSeries.map (ι.symm : κ' →+* κ)
  left_inv f := by
    ext c
    simp
  right_inv f := by
    ext c
    simp
  map_mul' := map_mul _
  map_add' := map_add _

theorem logBasicMu_mu_le_rank (hD : IsLogGerm D e p₀ N₀) (Δ : LogBasicMuData D e)
    [Nontrivial (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) : Set (Fin s)))).radical)] :
    letI : IsLocalRing (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) :
        Set (Fin s)))).radical) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    ClassDD.mu (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) : Set (Fin s)))).radical) ≤
      (letI := logBasicMuNMod (e := e) Δ.j (Finset.notMem_empty Δ.j);
        logBasicMuR Δ.ψ (Finset.notMem_empty Δ.j)
          (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) : Set (Fin s)))).radical)) := by
  classical
  have h0 : Δ.j ∉ (∅ : Finset (Fin s)) := Finset.notMem_empty Δ.j
  set J := (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) : Set (Fin s)))).radical with hJdef
  letI : IsLocalRing (D ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  set A := D ⧸ Ideal.span {e Δ.j}
  have : Nontrivial A := Δ.nontrivial hD
  have : IsLocalRing A := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
    Ideal.Quotient.mk_surjective
  set π : A →+* D ⧸ J := Ideal.Quotient.factor (logBasicMu_span_le_radical Δ.j h0) with hπ
  have hπs : Function.Surjective π := Ideal.Quotient.factor_surjective _
  letI iA : Module A (D ⧸ J) := logBasicMuNMod (e := e) Δ.j h0
  set σ0 := Fin Δ.n ⊕ {k : Fin s // k ∈ (∅ : Finset (Fin s))}
  set V0 := MvPowerSeries σ0 Δ.κ
  have : IsDomain V0 := NoZeroDivisors.to_isDomain _
  set ψ0 := logBasicMuRestr Δ.ψ h0
  set φ' : V0 →+* D ⧸ J := π.comp ψ0 with hφ'

  have hkill : ∀ l, l ∉ (∅ : Finset (Fin s)) → ∀ x : D ⧸ J,
      Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • x = 0 := by
    intro l _ x
    show π (Ideal.Quotient.mk _ (e l)) * x = 0
    rw [hπ, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr, zero_mul]
    exact Ideal.le_radical (Ideal.subset_span ⟨l, by simp, rfl⟩)
  have hfinA : Module.Finite A (D ⧸ J) := RingHom.Finite.of_surjective π hπs
  have hfin0 := logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr h0 (D ⧸ J) hkill
  have hφfin : φ'.Finite := hfin0

  have hdimX : ringKrullDim (D ⧸ J) = Δ.n := by
    have h1 := hD.dim_quotient
    rw [Δ.dim] at h1
    have hJ' : J = (Ideal.span (Set.range e)).radical := by
      rw [hJdef]
      congr 2
      simp
    rw [hJ', logBasicMu_ringKrullDim_quotient_radical]
    obtain ⟨a, ha, ha'⟩ := logBasicMu_withBot_add_eq (c := s) (n := Δ.n + s) h1
    rw [ha]
    have : a = Δ.n := by omega
    rw [this]
  have hdimV : ringKrullDim V0 = Δ.n := by
    rw [ringKrullDim_mvPowerSeries]
    simp [σ0]

  have hinj : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    by_contra hne
    push Not at hne
    obtain ⟨v, hv, hv0⟩ := hne
    have hker : RingHom.ker φ' ≠ ⊥ := fun h => hv0 (by
      have : v ∈ RingHom.ker φ' := hv
      rwa [h, Ideal.mem_bot] at this)
    have hkf : (RingHom.kerLift φ').Finite := by
      apply RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (RingHom.ker φ'))
      have hc : (RingHom.kerLift φ').comp (Ideal.Quotient.mk (RingHom.ker φ')) = φ' :=
        RingHom.ext fun x => RingHom.kerLift_mk φ' x
      rw [hc]
      exact hφfin
    letI := (RingHom.kerLift φ').toAlgebra
    have : Module.Finite (V0 ⧸ RingHom.ker φ') (D ⧸ J) := hkf
    have : Algebra.IsIntegral (V0 ⧸ RingHom.ker φ') (D ⧸ J) := Algebra.IsIntegral.of_finite _ _
    have h1 := ringKrullDim_eq_of_isIntegral (RingHom.kerLift_injective φ')
    have h2 := ringKrullDim_quotient_lt (RingHom.ker φ') hker
      (by rw [hdimV]; exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
    rw [h1, hdimX, hdimV] at h2
    exact lt_irrefl _ h2

  set ι : Δ.κ →+* ResidueField (D ⧸ J) := (residue (D ⧸ J)).comp (φ'.comp MvPowerSeries.C) with hιdef
  have hιbij : Function.Bijective ι := by
    refine ⟨ι.injective, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := residue_surjective y
    obtain ⟨a, rfl⟩ := hπs x
    obtain ⟨c, hc, -⟩ := Δ.coef a
    refine ⟨c, ?_⟩
    have e1 : ψ0 (MvPowerSeries.C c) = Δ.ψ (MvPowerSeries.C c) := by
      simp only [ψ0, logBasicMuRestr, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, rename_C]
    show residue (D ⧸ J) (π (ψ0 (MvPowerSeries.C c))) = residue (D ⧸ J) (π a)
    rw [e1, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← map_sub, ← neg_sub, map_neg]
    refine neg_mem ?_
    rw [← map_maximalIdeal_of_surjective π hπs]
    rw [map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {e Δ.j}))
      Ideal.Quotient.mk_surjective] at hc
    exact Ideal.mem_map_of_mem π hc
  set ιe : Δ.κ ≃+* ResidueField (D ⧸ J) := RingEquiv.ofBijective ι hιbij
  have : IsEmpty {k : Fin s // k ∈ (∅ : Finset (Fin s))} := ⟨fun k => Finset.notMem_empty k.1 k.2⟩
  set eσ : Fin Δ.n ≃ σ0 := (Equiv.sumEmpty (Fin Δ.n) {k : Fin s // k ∈ (∅ : Finset (Fin s))}).symm
  set θ : MvPowerSeries (Fin Δ.n) (ResidueField (D ⧸ J)) ≃+* V0 :=
    (logBasicMuSeriesEquiv ιe.symm).trans (MvPowerSeries.renameEquiv Δ.κ eσ).toRingEquiv
  set φ : MvPowerSeries (Fin Δ.n) (ResidueField (D ⧸ J)) →+* D ⧸ J := φ'.comp θ.toRingHom
  have hθC : ∀ c, θ (MvPowerSeries.C c) = MvPowerSeries.C (ιe.symm c) := by
    intro c
    simp only [θ, RingEquiv.trans_apply, logBasicMuSeriesEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk,
      MvPowerSeries.map_C]
    show (MvPowerSeries.renameEquiv Δ.κ eσ) (MvPowerSeries.C (ιe.symm c)) = _
    simp
  have hφfin' : φ.Finite := hφfin.comp (RingHom.Finite.of_surjective _ θ.surjective)
  have hφinj : Function.Injective φ := hinj.comp θ.injective
  have hproj : IsProjection (D ⧸ J) φ :=
    { injective := hφinj
      isLocalHom := RingHom.IsIntegral.isLocalHom hφfin'.to_isIntegral hφinj
      residue_apply_C := fun c => by
        show residue (D ⧸ J) (φ' (θ (MvPowerSeries.C c))) = c
        rw [hθC]
        exact ιe.apply_symm_apply c
      finite := hφfin' }
  have hrank : projectionRank (D ⧸ J) φ = logBasicMuR Δ.ψ h0 (D ⧸ J) := by
    unfold projectionRank logBasicMuR
    letI := φ.toModule
    letI := Module.compHom (D ⧸ J) ψ0
    exact logBasicMu_genericRank_congr θ.toRingHom θ.bijective (AddEquiv.refl _) fun a m => rfl
  exact (ClassDD.mu_le hproj).trans (le_of_eq hrank)

end StratumProjection

section StratumMain

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}

theorem logBasicMu_stratum_mu_le (hD : IsLogGerm D e p₀ N₀) (Δ : LogBasicMuData D e)
    [Nontrivial (logStratum D e)] :
    ClassDD.mu (logStratum D e) ≤
      logBasicMuR Δ.ψ (Finset.notMem_erase Δ.j Finset.univ) (D ⧸ Ideal.span {e Δ.j}) := by
  classical
  have hjTf : Δ.j ∉ Finset.univ.erase Δ.j := Finset.notMem_erase Δ.j Finset.univ
  have hJ0 : (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) : Set (Fin s)))).radical =
      (Ideal.span (Set.range e)).radical := by
    congr 2
    simp
  have hnt : Nontrivial (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) :
      Set (Fin s)))).radical) := by
    rw [Ideal.Quotient.nontrivial_iff, hJ0]
    exact Ideal.Quotient.nontrivial_iff.mp inferInstance
  letI : IsLocalRing (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ : Finset (Fin s)) :
      Set (Fin s)))).radical) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have h4 : ClassDD.mu (logStratum D e) = ClassDD.mu (D ⧸ (Ideal.span (e '' ((Finset.univ \ ∅ :
      Finset (Fin s)) : Set (Fin s)))).radical) :=
    ClassDDTransport.mu_eq (Ideal.quotEquivOfEq hJ0)
  have h3 := logBasicMu_mu_le_rank hD Δ
  have h2 := logBasicMu_chain hD Δ _ (Finset.univ.erase Δ.j) rfl hjTf
  letI iN : Module (D ⧸ Ideal.span {e Δ.j})
      (D ⧸ (Ideal.span (e '' ((Finset.univ \ Finset.univ.erase Δ.j : Finset (Fin s)) :
        Set (Fin s)))).radical) := logBasicMuNMod (e := e) Δ.j hjTf
  let f : (D ⧸ Ideal.span {e Δ.j}) →ₗ[D ⧸ Ideal.span {e Δ.j}]
      (D ⧸ (Ideal.span (e '' ((Finset.univ \ Finset.univ.erase Δ.j : Finset (Fin s)) :
        Set (Fin s)))).radical) :=
    { toFun := Ideal.Quotient.factor (logBasicMu_span_le_radical Δ.j hjTf)
      map_add' := map_add _
      map_smul' := fun a x => by
        rw [smul_eq_mul, map_mul]
        rfl }
  have hkill : ∀ l, l ∉ Finset.univ.erase Δ.j → ∀ x : D ⧸ Ideal.span {e Δ.j},
      Ideal.Quotient.mk (Ideal.span {e Δ.j}) (e l) • x = 0 := by
    intro l hl x
    have : l = Δ.j := by simpa using hl
    subst this
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), zero_smul]
  have h1 := logBasicMuR_le_of_surjective Δ.ψ hjTf f
    (Ideal.Quotient.factor_surjective (logBasicMu_span_le_radical Δ.j hjTf))
    (logBasicMu_finite Δ.ψ Δ.fin Δ.X_inr hjTf _ hkill)
  rw [h4]
  exact h3.trans (h2.trans h1)

end StratumMain

end LargeCharacteristic.Mixed

end
