import Foliation.AllRanks.Local.Uniformization.SpreadingStatements
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.Compat.Regularity.RegularLocusOpen
import Foliation.Compat.Algebra.DimensionFormula

universe u

namespace Foliation.AllRanks.Local.Uniformization

open IsLocalRing Statement.RationalCharts

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem map_le_map_localizationAt_of_mul_mem (B : Subalgebra k E) (Q : Ideal B) (hQ : Q.IsPrime) (I J : Ideal B)
    (h : ∀ b ∈ I, ∃ t : B, t ∉ Q ∧ b * t ∈ J) :
    letI := (Subalgebra.inclusion (Slicing.le_localizationAt B Q hQ)).toRingHom.toAlgebra
    I.map (algebraMap B (localizationAt B Q)) ≤ J.map (algebraMap B (localizationAt B Q)) := by
  letI := (Subalgebra.inclusion (Slicing.le_localizationAt B Q hQ)).toRingHom.toAlgebra
  haveI := Slicing.isLocalization_localizationAt B Q hQ
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  obtain ⟨t, ht, hbt⟩ := h b hb
  rw [Ideal.mem_comap, IsLocalization.mem_map_algebraMap_iff Q.primeCompl]
  exact ⟨(⟨b * t, hbt⟩, ⟨t, ht⟩), by simp [map_mul]⟩

theorem exists_basicOpen_isRegularLocalRing [Desingularization.PerfectBaseField k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ g : A, g ≠ 0 ∧ ∀ (q : Ideal A) [q.IsPrime], g ∉ q → IsRegularLocalRing (Localization.AtPrime q) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hopen := Compat.Regularity.isOpen_regularLocus k A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈
      {p : PrimeSpectrum A | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} := by
    show IsRegularLocalRing (Localization.AtPrime (⊥ : Ideal A))
    haveI : IsNoetherianRing (Localization.AtPrime (⊥ : Ideal A)) :=
      IsLocalization.isNoetherianRing (⊥ : Ideal A).primeCompl _ inferInstance
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot, Submodule.spanFinrank_bot]
    exact_mod_cast ringKrullDim_nonneg_of_nontrivial
  obtain ⟨_, ⟨g, rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hbot hopen
  refine ⟨g, fun h => hmem (by simp [h]), fun q hq hgq => hsub (show (⟨q, hq⟩ : PrimeSpectrum A) ∈
    PrimeSpectrum.basicOpen g from hgq)⟩

theorem height_eq_height_add_height_quotient [Desingularization.PerfectBaseField k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) [(Q.map (Ideal.Quotient.mk P)).IsPrime] :
    ∃ h2 h3 : ℕ, P.height = h2 ∧ (Q.map (Ideal.Quotient.mk P)).height = h3 ∧ Q.height = ((h2 + h3 : ℕ) : ℕ∞) := by
  obtain ⟨n, hn⟩ := Compat.Regularity.exists_trdeg_eq_natCast k (FractionRing A)
  obtain ⟨h1, d1, hh1, hd1, e1⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k A n hn Q inferInstance
  obtain ⟨h2, d2, hh2, hd2, e2⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k A n hn P inferInstance
  haveI : Algebra.FiniteType k (A ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  obtain ⟨h3, d3, hh3, hd3, e3⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k (A ⧸ P) d2 hd2 (Q.map (Ideal.Quotient.mk P)) inferInstance
  have hd : d3 = d1 := by
    let eq : ((A ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P)) ≃ₐ[k] A ⧸ Q := DoubleQuot.quotQuotEquivQuotOfLEₐ k hPQ
    have := (IsFractionRing.algEquivOfAlgEquiv (K := FractionRing ((A ⧸ P) ⧸ Q.map (Ideal.Quotient.mk P)))
      (L := FractionRing (A ⧸ Q)) eq).trdeg_eq
    rw [hd3, hd1] at this
    exact_mod_cast this
  refine ⟨h2, h3, hh2, hh3, ?_⟩
  rw [hh1]
  congr 1
  omega

theorem mem_map_quotient_mk_iff_of_le (A : Type u) [CommRing A] (P Q : Ideal A) (hPQ : P ≤ Q) (b : A) :
    Ideal.Quotient.mk P b ∈ Q.map (Ideal.Quotient.mk P) ↔ b ∈ Q := by
  have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective Q
  rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPQ] at h
  rw [← Ideal.mem_comap, h]

theorem exists_lift_generators_maximalIdeal_quotient (A : Type u) [CommRing A] [IsNoetherianRing A] (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q) [(Q.map (Ideal.Quotient.mk P)).IsPrime]
    (hreg : IsRegularLocalRing (Localization.AtPrime (Q.map (Ideal.Quotient.mk P)))) :
    ∃ (m : ℕ) (a : Fin m → A), (∀ l, a l ∈ Q) ∧
      ringKrullDim (Localization.AtPrime (Q.map (Ideal.Quotient.mk P))) = m ∧
      ∀ b ∈ Q, ∃ t : A, t ∉ Q ∧ b * t ∈ Ideal.span (Set.range a) ⊔ P := by
  classical
  set Qb := Q.map (Ideal.Quotient.mk P) with hQb
  set L := Localization.AtPrime Qb
  have hmkQ : ∀ b : A, Ideal.Quotient.mk P b ∈ Qb ↔ b ∈ Q := mem_map_quotient_mk_iff_of_le A P Q hPQ
  obtain ⟨S, hScard, hSspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal L))
  have hsurj : ∀ z : L, ∃ a t : A, t ∉ Q ∧
      z * algebraMap (A ⧸ P) L (Ideal.Quotient.mk P t) = algebraMap (A ⧸ P) L (Ideal.Quotient.mk P a) := by
    intro z
    obtain ⟨⟨ab, ⟨tb, htb⟩⟩, h⟩ := IsLocalization.surj Qb.primeCompl z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective ab
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective tb
    exact ⟨a, t, fun ht => htb ((hmkQ t).mpr ht), h⟩
  choose a t ht hat using hsurj
  let zz : Fin S.card → L := fun l => (S.equivFin.symm l : L)
  have hunit : ∀ c : A, c ∉ Q → IsUnit (algebraMap (A ⧸ P) L (Ideal.Quotient.mk P c)) := fun c hc =>
    IsLocalization.map_units L (⟨_, (hmkQ c).not.mpr hc⟩ : Qb.primeCompl)
  refine ⟨S.card, fun l => a (zz l), ?_, ?_, ?_⟩
  · intro l
    rw [← hmkQ, ← IsLocalization.AtPrime.to_map_mem_maximal_iff L Qb, ← hat]
    exact Ideal.mul_mem_right _ _ (hSspan ▸ Submodule.subset_span (S.equivFin.symm l).2)
  · rw [hScard]; exact hreg.spanFinrank_maximalIdeal.symm
  · intro b hb
    have hle : maximalIdeal L ≤
        (Ideal.span (Set.range fun l => Ideal.Quotient.mk P (a (zz l)))).map (algebraMap (A ⧸ P) L) := by
      rw [← hSspan]
      refine Submodule.span_le.mpr fun z hz => ?_
      have hzl : zz (S.equivFin ⟨z, hz⟩) = z := by simp [zz]
      show z ∈ Ideal.map _ _
      rw [← Ideal.mul_unit_mem_iff_mem _ (hunit _ (ht z)), hat z]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨S.equivFin ⟨z, hz⟩, by simp only [hzl]⟩)
    have h1 := hle ((IsLocalization.AtPrime.to_map_mem_maximal_iff L Qb _).mpr ((hmkQ b).mpr hb))
    obtain ⟨⟨⟨j, hj⟩, ⟨tb, htb⟩⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff Qb.primeCompl L).mp h1
    obtain ⟨t0, rfl⟩ := Ideal.Quotient.mk_surjective tb
    refine ⟨t0, fun h => htb ((hmkQ t0).mpr h), ?_⟩
    have hinj : Function.Injective (algebraMap (A ⧸ P) L) :=
      IsLocalization.injective L (Ideal.primeCompl_le_nonZeroDivisors Qb)
    rw [← map_mul] at he
    have he' := hinj he
    have hj' : Ideal.Quotient.mk P (b * t0) ∈ (Ideal.span (Set.range fun l => a (zz l))).map (Ideal.Quotient.mk P) := by
      rw [Ideal.map_span, ← Set.range_comp, map_mul]
      simp only at he'
      rw [he']
      exact hj
    have h := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
      (Ideal.span (Set.range fun l => a (zz l)))
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h
    rw [← h]
    exact hj'

theorem regularBoundarySpreads' : RegularBoundarySpreads := by
  intro k E _ _ _ _ B hB P hP _ r x x' hxx' hbd
  classical
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).mp hB
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k

  letI algP := (Subalgebra.inclusion (Slicing.le_localizationAt B P hP)).toRingHom.toAlgebra
  haveI locP := Slicing.isLocalization_localizationAt B P hP
  obtain ⟨e, nl, hspan, hdimP⟩ := hbd
  have hnl : ∀ j, ∃ a s : B, s ∉ P ∧ ((nl j : localizationAt B P) : E) = (a : E) / (s : E) :=
    fun j => (Slicing.mem_localizationAt_iff B P hP _).mp (nl j).2
  choose y s hs hys using hnl
  let w : Fin r ⊕ Fin e → B := Sum.elim x y
  have hx'eq : ∀ i, x' i = algebraMap B (localizationAt B P) (x i) := fun i => Subtype.ext (hxx' i)
  have hyeq : ∀ j, algebraMap B (localizationAt B P) (y j) = algebraMap B (localizationAt B P) (s j) * nl j := by
    intro j
    apply Subtype.ext
    show (y j : E) = (s j : E) * (nl j : E)
    rw [hys j, mul_div_cancel₀ _ (Slicing.coe_ne_zero_of_not_mem_prime B P hP (hs j))]
  have hunitP : ∀ j, IsUnit (algebraMap B (localizationAt B P) (s j)) :=
    fun j => IsLocalization.map_units (localizationAt B P) (⟨s j, hs j⟩ : P.primeCompl)
  have hnlmem : ∀ j, nl j ∈ maximalIdeal (localizationAt B P) := fun j => hspan ▸ Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hx'mem : ∀ i, x' i ∈ maximalIdeal (localizationAt B P) := fun i => hspan ▸ Ideal.subset_span (Or.inl ⟨i, rfl⟩)
  have hxP : ∀ i, x i ∈ P := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B P) P (x i)).mp (hx'eq i ▸ hx'mem i)
  have hyP : ∀ j, y j ∈ P := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B P) P (y j)).mp
      (hyeq j ▸ Ideal.mul_mem_left _ _ (hnlmem j))
  have hA1 : maximalIdeal (localizationAt B P) ≤ (Ideal.span (Set.range w)).map (algebraMap B (localizationAt B P)) := by
    rw [← hspan, Ideal.span_le]
    rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [hx'eq i]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Sum.inl i, rfl⟩)
    · show nl j ∈ Ideal.map _ _
      rw [← Ideal.unit_mul_mem_iff_mem _ (hunitP j), ← hyeq j]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Sum.inr j, rfl⟩)
  have hA3 : ∀ g ∈ P, ∃ t : B, t ∉ P ∧ g * t ∈ Ideal.span (Set.range w) := by
    intro g hg
    have h1 := hA1 ((IsLocalization.AtPrime.to_map_mem_maximal_iff (localizationAt B P) P g).mpr hg)
    obtain ⟨⟨⟨i, hi⟩, ⟨t, ht⟩⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff P.primeCompl (localizationAt B P)).mp h1
    refine ⟨t, ht, ?_⟩
    have : g * t = i := by
      apply Subtype.ext
      have := congrArg (fun z : localizationAt B P => (z : E)) he
      simp only [MulMemClass.coe_mul] at this
      exact this
    rw [this]; exact hi

  haveI := hP
  obtain ⟨G, hG⟩ : P.FG := IsNoetherian.noetherian P
  have hGP : ∀ g ∈ G, g ∈ P := fun g hg => hG ▸ Ideal.subset_span hg
  choose! tG htG hgtG using fun g (hg : g ∈ G) => hA3 g (hGP g hg)
  haveI : IsDomain (B ⧸ P) := Ideal.Quotient.isDomain P
  haveI : Algebra.FiniteType k (B ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P) (Ideal.Quotient.mkₐ_surjective k P)
  obtain ⟨gb, hgb, hreg⟩ := exists_basicOpen_isRegularLocalRing (k := k) (B ⧸ P)
  obtain ⟨g0, rfl⟩ := Ideal.Quotient.mk_surjective gb
  have hg0 : g0 ∉ P := fun h => hgb (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  refine ⟨g0 * ∏ g ∈ G, tG g, ?_, fun Q hQ hPQ hfQ => ?_⟩
  · intro h
    rcases hP.mem_or_mem h with h | h
    · exact hg0 h
    · obtain ⟨g, hg, h⟩ := Ideal.IsPrime.prod_mem_iff.mp h
      exact htG g hg h
  haveI := hQ
  have hg0Q : g0 ∉ Q := fun h => hfQ (Ideal.mul_mem_right _ _ h)
  have htGQ : ∀ g ∈ G, tG g ∉ Q := fun g hg h => hfQ (Ideal.mul_mem_left _ _
    ((Finset.dvd_prod_of_mem tG hg).elim fun c hc => hc ▸ Ideal.mul_mem_right _ _ h))
  haveI hQbp : (Q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPQ)
  have hregQb := hreg (Q.map (Ideal.Quotient.mk P)) ((mem_map_quotient_mk_iff_of_le B P Q hPQ g0).not.mpr hg0Q)
  obtain ⟨m, a, haQ, hdimQb, hgen⟩ := exists_lift_generators_maximalIdeal_quotient B P Q hPQ hregQb
  obtain ⟨h2, h3, hh2, hh3, hh1⟩ := height_eq_height_add_height_quotient (k := k) B P Q hPQ

  letI algQ := (Subalgebra.inclusion (Slicing.le_localizationAt B Q hQ)).toRingHom.toAlgebra
  haveI locQ := Slicing.isLocalization_localizationAt B Q hQ
  haveI lrQ : IsLocalRing (localizationAt B Q) := Slicing.isLocalRing_localizationAt B Q hQ
  haveI : IsNoetherianRing (localizationAt B Q) := Slicing.isNoetherianRing_localizationAt B Q hQ hB

  have hdP : P.height = ((r + e : ℕ) : ℕ∞) := by
    have h := hdimP
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (localizationAt B P)] at h
    simp only [Fintype.card_fin] at h
    exact_mod_cast h.symm
  have hm : m = h3 := by
    have h := hdimQb
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (Q.map (Ideal.Quotient.mk P)), hh3] at h
    exact_mod_cast h.symm
  have h2re : h2 = r + e := by
    rw [hdP] at hh2
    exact_mod_cast hh2.symm
  have hdQ : ringKrullDim (localizationAt B Q) = (((r + (e + m) : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (localizationAt B Q), hh1, h2re, hm, Nat.add_assoc]

  have hPw : P.map (algebraMap B (localizationAt B Q)) ≤ (Ideal.span (Set.range w)).map (algebraMap B (localizationAt B Q)) := by
    rw [← hG, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨g, hg, rfl⟩
    rw [SetLike.mem_coe, IsLocalization.mem_map_algebraMap_iff Q.primeCompl (localizationAt B Q)]
    exact ⟨(⟨g * tG g, hgtG g hg⟩, ⟨tG g, htGQ g hg⟩), by simp [map_mul]⟩

  let T : Set B := Set.range w ∪ Set.range a
  have hTQ : Ideal.span T ≤ Q := by
    rw [Ideal.span_le]
    rintro _ ((⟨(i | j), rfl⟩) | ⟨l, rfl⟩)
    · exact hPQ (hxP i)
    · exact hPQ (hyP j)
    · exact haQ l
  have hmax : (Ideal.span T).map (algebraMap B (localizationAt B Q)) = maximalIdeal (localizationAt B Q) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q (localizationAt B Q)]
    apply le_antisymm (Ideal.map_mono hTQ)
    calc Q.map (algebraMap B (localizationAt B Q)) ≤ (Ideal.span (Set.range a) ⊔ P).map (algebraMap B (localizationAt B Q)) :=
          map_le_map_localizationAt_of_mul_mem B Q hQ _ _ hgen
      _ = (Ideal.span (Set.range a)).map (algebraMap B (localizationAt B Q)) ⊔ P.map (algebraMap B (localizationAt B Q)) :=
          Ideal.map_sup _ _ _
      _ ≤ (Ideal.span T).map (algebraMap B (localizationAt B Q)) :=
          sup_le (Ideal.map_mono (Ideal.span_mono Set.subset_union_right))
            (hPw.trans (Ideal.map_mono (Ideal.span_mono Set.subset_union_left)))
  let x'' : Fin r → localizationAt B Q := fun i => algebraMap B (localizationAt B Q) (x i)
  let nl' : Fin (e + m) → localizationAt B Q := fun l => Sum.elim (fun j => algebraMap B (localizationAt B Q) (y j))
    (fun l => algebraMap B (localizationAt B Q) (a l)) (finSumFinEquiv.symm l)
  have hset : Set.range x'' ∪ Set.range nl' = algebraMap B (localizationAt B Q) '' T := by
    ext z
    constructor
    · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨x i, Or.inl ⟨Sum.inl i, rfl⟩, rfl⟩
      · rcases h : finSumFinEquiv.symm l with j | l'
        · exact ⟨y j, Or.inl ⟨Sum.inr j, rfl⟩, by simp [nl', h]⟩
        · exact ⟨a l', Or.inr ⟨l', rfl⟩, by simp [nl', h]⟩
    · rintro ⟨b, (⟨(i | j), rfl⟩ | ⟨l, rfl⟩), rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨finSumFinEquiv (Sum.inl j), by simp [nl', w]⟩
      · exact Or.inr ⟨finSumFinEquiv (Sum.inr l), by simp [nl']⟩
  have hspanQ : Ideal.span (Set.range x'' ∪ Set.range nl') = maximalIdeal (localizationAt B Q) := by
    rw [hset, ← Ideal.map_span, hmax]
  have hregQ : IsRegularLocalRing (localizationAt B Q) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hdQ, ← hspanQ]
    have hfin : (Set.range x'' ∪ Set.range nl').Finite := (Set.finite_range _).union (Set.finite_range _)
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := localizationAt B Q) hfin
    have hr : ∀ {n : ℕ} (v : Fin n → localizationAt B Q), (Set.range v).ncard ≤ n := fun {n} v => by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
    have h2 : (Set.range x'' ∪ Set.range nl').ncard ≤ r + (e + m) :=
      (Set.ncard_union_le _ _).trans (add_le_add (hr x'') (hr nl'))
    exact_mod_cast h1.trans h2
  exact ⟨hregQ, x'', fun i => rfl, e + m, nl', hspanQ, by rw [Fintype.card_fin, hdQ]⟩

end

theorem regularBoundarySpreads : RegularBoundarySpreads := regularBoundarySpreads'

end Foliation.AllRanks.Local.Uniformization
