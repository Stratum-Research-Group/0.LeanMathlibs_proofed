import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Together.Embedded.Statement

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.GoodPoints

open Desingularization IsLocalRing

noncomputable abbrev complEmb {n : ℕ} (T : Finset (Fin n)) (j : Fin Tᶜ.card) : Fin n :=
  Tᶜ.orderEmbOfFin rfl j

section Algebra

variable {R : Type u} [CommRing R]

private lemma goodPoints_quotient_core [IsRegularLocalRing R] {n : ℕ} {g : Fin n → R}
    (hg : IsRegularSystemOfParameters R n g) (T : Finset (Fin n)) :
    ∃ _ : IsLocalRing (R ⧸ Ideal.span (g '' (T : Set (Fin n)))),
      Ideal.span (Set.range (fun j => Ideal.Quotient.mk (Ideal.span (g '' (T : Set (Fin n))))
          (g (complEmb T j)))) = maximalIdeal (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) ∧
      (maximalIdeal (R ⧸ Ideal.span (g '' (T : Set (Fin n))))).spanFinrank = Tᶜ.card ∧
      ringKrullDim (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) = (Tᶜ.card : WithBot ℕ∞) ∧
      Tᶜ.card + T.card = n := by
  classical
  set J := Ideal.span (g '' (T : Set (Fin n))) with hJ
  have hgm : ∀ i, g i ∈ maximalIdeal R := fun i => hg.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hJm : J ≤ maximalIdeal R := Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact hgm i)
  have hJt : J ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hJm
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJt
  have hQ : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hcard : Tᶜ.card + T.card = n := by
    rw [add_comm, Finset.card_add_card_compl, Fintype.card_fin]

  have hspan : Ideal.span (Set.range (fun j => Ideal.Quotient.mk J (g (complEmb T j)))) =
      maximalIdeal (R ⧸ J) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
      ← hg.1, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span (Set.mem_image_of_mem _ (Set.mem_range_self _))
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ T
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_image_of_mem g (Finset.mem_coe.mpr hi)))]
        exact zero_mem _
      · have : i ∈ Set.range (Tᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; simpa using hi
        obtain ⟨j, hj⟩ := this
        exact Ideal.subset_span (Set.mem_range.mpr ⟨j, by simp [complEmb, hj]⟩)

  have hk : (maximalIdeal (R ⧸ J)).spanFinrank ≤ Tᶜ.card := by
    rw [← hspan]
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)) ?_
    rw [← Set.image_univ]
    refine le_trans (Set.ncard_image_le Set.finite_univ) ?_
    simp [Set.ncard_univ]

  have hdimR : ringKrullDim R ≤ ringKrullDim (R ⧸ J) + ((T.image g).card : WithBot ℕ∞) := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (T.image g) (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      intro r hr
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr
      exact hgm i)
    rw [Finset.coe_image] at this
    exact this
  have hdimQ : ringKrullDim (R ⧸ J) ≤ (maximalIdeal (R ⧸ J)).spanFinrank :=
    ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ J)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (R ⧸ J) = d := by
    have hne : ringKrullDim (R ⧸ J) ≠ ⊥ := by
      have h0 := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ J)
      intro h; rw [h] at h0; exact absurd h0 (by simp)
    revert hne hdimQ
    generalize ringKrullDim (R ⧸ J) = D
    intro hdimQ hne
    induction D using WithBot.recBotCoe with
    | bot => exact absurd rfl hne
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        exfalso
        simp at hdimQ
        exact ENat.natCast_ne_top _ (WithBot.coe_injective hdimQ)
      | coe d => exact ⟨d, rfl⟩
  rw [hd] at hdimR hdimQ
  rw [← hg.2] at hdimR
  have h1 : n ≤ d + (T.image g).card := by exact_mod_cast hdimR
  have h2 : d ≤ (maximalIdeal (R ⧸ J)).spanFinrank := by exact_mod_cast hdimQ
  have h3 : (T.image g).card ≤ T.card := Finset.card_image_le
  have hkd : (maximalIdeal (R ⧸ J)).spanFinrank = Tᶜ.card := by omega
  have hdd : d = Tᶜ.card := by omega
  exact ⟨hQ, hspan, hkd, by rw [hd, hdd], hcard⟩

theorem isRegularLocalRing_quotient [IsRegularLocalRing R] {n : ℕ} {g : Fin n → R}
    (hg : IsRegularSystemOfParameters R n g) (T : Finset (Fin n)) :
    IsRegularLocalRing (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) := by
  obtain ⟨_, -, hk, hd, -⟩ := goodPoints_quotient_core hg T
  exact (isRegularLocalRing_iff _).mpr (by rw [hk, hd])

theorem isRegularSystemOfParameters_quotient [IsRegularLocalRing R] {n : ℕ} {g : Fin n → R}
    (hg : IsRegularSystemOfParameters R n g) (T : Finset (Fin n))
    [IsLocalRing (R ⧸ Ideal.span (g '' (T : Set (Fin n))))] :
    IsRegularSystemOfParameters (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) Tᶜ.card
        (fun j => Ideal.Quotient.mk _ (g (complEmb T j))) ∧
      ringKrullDim (R ⧸ Ideal.span (g '' (T : Set (Fin n)))) + T.card = ringKrullDim R := by
  obtain ⟨_, hspan, -, hd, hcard⟩ := goodPoints_quotient_core hg T
  refine ⟨⟨hspan, hd.symm⟩, ?_⟩
  rw [hd, ← hg.2]
  exact_mod_cast hcard

theorem exists_finset_card_le_spanFinrank_span_eq [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R) {m : ℕ}
    (h : Fin m → R) (hh : Ideal.span (Set.range h) = I) :
    ∃ τ : Finset (Fin m), τ.card ≤ I.spanFinrank ∧ Ideal.span (h '' (τ : Set (Fin m))) = I := by
  classical
  have hhI : ∀ k, h k ∈ I := fun k => hh ▸ Ideal.subset_span ⟨k, rfl⟩
  let P : Submodule R I := maximalIdeal R • ⊤
  let hI : Fin m → I := fun k => ⟨h k, hhI k⟩
  let v : Fin m → I ⧸ P := fun k => P.mkQ (hI k)
  have hsub : ∀ s : Set (Fin m), Submodule.map I.subtype (Submodule.span R (hI '' s)) =
      Ideal.span (h '' s) := by
    intro s
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  have hspanI : Submodule.span R (Set.range hI) = ⊤ := by
    apply Submodule.map_injective_of_injective I.injective_subtype
    rw [Submodule.map_top, Submodule.range_subtype, ← Set.image_univ, hsub, Set.image_univ, hh]
  have hspanV : Submodule.span (R ⧸ maximalIdeal R) (Set.range v) = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff R,
      Submodule.restrictScalars_span R (R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective]
    have : Set.range v = P.mkQ '' Set.range hI := by
      rw [← Set.range_comp]; rfl
    rw [this, ← Submodule.map_span, hspanI, Submodule.map_top, Submodule.range_mkQ]
  let : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent (R ⧸ maximalIdeal R) (Set.range v)
  have hfinV : Module.Finite (R ⧸ maximalIdeal R) (I ⧸ P) :=
    ⟨⟨Finset.univ.image v, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspanV]⟩⟩
  have hbfin : b.Finite := (Set.finite_range v).subset hbsub
  have := hbfin.fintype
  have hbcard : b.ncard ≤ I.spanFinrank := by
    rw [IsLocalRing.spanFinrank_eq_finrank_quotient I (IsNoetherian.noetherian I),
      ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact hbli.fintype_card_le_finrank
  obtain ⟨t, ht, htinj⟩ := Set.exists_image_eq_and_injOn (f := v) (s := v ⁻¹' b)
  rw [Set.image_preimage_eq_of_subset hbsub] at ht
  refine ⟨(Set.toFinite t).toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card t, ← htinj.ncard_image, ht]
    exact hbcard
  · rw [Set.Finite.coe_toFinset, ← hsub]
    have htop : Submodule.span R (hI '' t) = ⊤ := by
      rw [← IsLocalRing.map_mkQ_eq_top, Submodule.map_span]
      have hk : Submodule.span (R ⧸ maximalIdeal R) (P.mkQ '' (hI '' t)) = ⊤ := by
        rw [← Set.image_comp]
        change Submodule.span _ (v '' t) = ⊤
        rw [ht, hbspan, hspanV]
      rw [← Submodule.restrictScalars_span R (R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective, hk,
        Submodule.restrictScalars_top]
    rw [htop, Submodule.map_top, Submodule.range_subtype]

theorem exists_finset_card_eq_span_eq [IsRegularLocalRing R] {n : ℕ} {g : Fin n → R}
    (hg : IsRegularSystemOfParameters R n g) (T : Finset (Fin n)) {m : ℕ} (h : Fin m → R)
    (hh : Ideal.span (Set.range h) = Ideal.span (g '' (T : Set (Fin n)))) :
    ∃ τ : Finset (Fin m), τ.card = T.card ∧
      Ideal.span (h '' (τ : Set (Fin m))) = Ideal.span (g '' (T : Set (Fin n))) := by
  classical
  have hhI : ∀ k, h k ∈ Ideal.span (g '' (T : Set (Fin n))) := fun k => hh ▸ Ideal.subset_span ⟨k, rfl⟩
  have hcard : Tᶜ.card + T.card = n := by
    rw [add_comm, Finset.card_add_card_compl, Fintype.card_fin]
  have hgm : ∀ i, g i ∈ maximalIdeal R := fun i => hg.1 ▸ Ideal.subset_span ⟨i, rfl⟩

  have hTm : T.card ≤ m := by
    have hmax : maximalIdeal R =
        Ideal.span (Set.range h ∪ g '' ((Tᶜ : Finset (Fin n)) : Set (Fin n))) := by
      rw [← hg.1, Ideal.span_union, hh]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : i ∈ T
        · exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_image_of_mem g (Finset.mem_coe.mpr hi)))
        · exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_image_of_mem g (by simpa using hi)))
      · exact sup_le (Ideal.span_mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩))
          (Ideal.span_mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩))
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [← hg.2, hmax] at h1
    have h2 : (Ideal.span (Set.range h ∪ g '' ((Tᶜ : Finset (Fin n)) : Set (Fin n)))).spanFinrank ≤
        m + Tᶜ.card := by
      refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite
        ((Set.finite_range h).union (Set.toFinite _))) ?_
      refine le_trans (Set.ncard_union_le _ _) (add_le_add ?_ ?_)
      · rw [← Set.image_univ]
        exact le_trans (Set.ncard_image_le Set.finite_univ) (by simp [Set.ncard_univ])
      · exact le_trans (Set.ncard_image_le (Set.toFinite _)) (by rw [Set.ncard_coe_finset])
    have h3 : n ≤ (Ideal.span (Set.range h ∪ g '' ((Tᶜ : Finset (Fin n)) : Set (Fin n)))).spanFinrank := by
      exact_mod_cast h1
    omega

  obtain ⟨τ, hτc, hτ⟩ := exists_finset_card_le_spanFinrank_span_eq _ h hh
  have hsf : (Ideal.span (g '' (T : Set (Fin n)))).spanFinrank ≤ T.card := by
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)) ?_
    exact le_trans (Set.ncard_image_le (Set.toFinite _)) (by rw [Set.ncard_coe_finset])
  obtain ⟨τ', hττ', -, hτ'c⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ τ)
    (le_trans hτc hsf) (by simpa using hTm)
  refine ⟨τ', hτ'c, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨k, -, rfl⟩
    exact hhI k
  · rw [← hτ]
    exact Ideal.span_mono (Set.image_mono (Finset.coe_subset.mpr hττ'))

end Algebra

section AlgebraRadical

variable {R : Type u} [CommRing R]

theorem not_mem_span_compl_of_isRegularSystemOfParameters [IsRegularLocalRing R] {k : ℕ} {v : Fin k → R}
    (hv : IsRegularSystemOfParameters R k v) (j : Fin k) :
    v j ∉ Ideal.span (v '' (({j}ᶜ : Finset (Fin k)) : Set (Fin k))) := by
  classical
  intro hj
  have hmax : maximalIdeal R = Ideal.span (v '' (({j}ᶜ : Finset (Fin k)) : Set (Fin k))) := by
    rw [← hv.1]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hij : i = j
      · subst hij; exact hj
      · exact Ideal.subset_span (Set.mem_image_of_mem v (by simpa using hij))
    · exact Ideal.span_mono (by rintro _ ⟨i, -, rfl⟩; exact ⟨i, rfl⟩)
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [← hv.2, hmax] at h1
  have h2 : (Ideal.span (v '' (({j}ᶜ : Finset (Fin k)) : Set (Fin k)))).spanFinrank ≤ k - 1 := by
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)) ?_
    refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
    rw [Set.ncard_coe_finset, Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  have h3 : k ≤ (Ideal.span (v '' (({j}ᶜ : Finset (Fin k)) : Set (Fin k)))).spanFinrank := by
    exact_mod_cast h1
  have : 0 < k := Fin.pos j
  omega

theorem isPrime_span_singleton_of_isRegularSystemOfParameters [IsRegularLocalRing R] {k : ℕ}
    {v : Fin k → R} (hv : IsRegularSystemOfParameters R k v) (i : Fin k) :
    (Ideal.span {v i}).IsPrime := by
  have hreg := isRegularLocalRing_quotient hv {i}
  have : (Ideal.span (v '' (({i} : Finset (Fin k)) : Set (Fin k)))) = Ideal.span {v i} := by
    simp
  rw [this] at hreg
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

theorem radical_span_prod_of_isRegularSystemOfParameters [IsRegularLocalRing R] {k : ℕ}
    {v : Fin k → R} (hv : IsRegularSystemOfParameters R k v) (J : Finset (Fin k)) :
    (Ideal.span {∏ i ∈ J, v i}).radical = Ideal.span {∏ i ∈ J, v i} := by
  classical
  have hprime := isPrime_span_singleton_of_isRegularSystemOfParameters hv
  have hnot : ∀ i j, i ≠ j → v j ∉ Ideal.span {v i} := by
    intro i j hij hj
    apply not_mem_span_compl_of_isRegularSystemOfParameters hv j
    refine Ideal.span_mono ?_ hj
    rintro _ rfl
    exact Set.mem_image_of_mem v (by simpa using hij)
  have key : ∀ (J : Finset (Fin k)) (a : R), (∀ i ∈ J, a ∈ Ideal.span {v i}) →
      a ∈ Ideal.span {∏ i ∈ J, v i} := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro a _; simp
    | insert j J hjJ ih =>
      intro a ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (ha j (Finset.mem_insert_self j J))
      have hbJ : ∀ i ∈ J, b ∈ Ideal.span {v i} := by
        intro i hi
        have hij : i ≠ j := fun h => hjJ (h ▸ hi)
        have hmem : b * v j ∈ Ideal.span {v i} := hb ▸ ha i (Finset.mem_insert_of_mem hi)
        exact ((hprime i).mem_or_mem hmem).resolve_right (hnot i j hij)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (ih b hbJ)
      rw [Finset.prod_insert hjJ, Ideal.mem_span_singleton']
      exact ⟨c, by rw [← hb, ← hc]; ring⟩
  apply le_antisymm
  · intro a ha
    apply key J a
    intro i hi
    have hle : Ideal.span {∏ i ∈ J, v i} ≤ Ideal.span {v i} :=
      Ideal.span_singleton_le_span_singleton.mpr (Finset.dvd_prod_of_mem v hi)
    exact ((hprime i).radical_le_iff.mpr hle) ha
  · exact Ideal.le_radical

end AlgebraRadical

section Spreading

theorem exists_mul_radical_le_of_isLocalization {A : Type*} [CommRing A] [IsNoetherianRing A] (q : Ideal A)
    [q.IsPrime] (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L q] (p : A)
    (hrad : (Ideal.span {algebraMap A L p}).radical = Ideal.span {algebraMap A L p}) :
    ∃ c ∉ q, ∀ n ∈ (Ideal.span {p}).radical, c * n ∈ Ideal.span {p} := by
  classical
  have hloc : ∀ n ∈ (Ideal.span {p}).radical, ∃ c ∉ q, c * n ∈ Ideal.span {p} := by
    intro n hn
    have h1 : algebraMap A L n ∈ (Ideal.span {algebraMap A L p}).radical := by
      obtain ⟨e, he⟩ := hn
      refine ⟨e, ?_⟩
      have := Ideal.mem_map_of_mem (algebraMap A L) he
      rwa [Ideal.map_span, Set.image_singleton, map_pow] at this
    rw [hrad] at h1
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl y
    have hspec := IsLocalization.mk'_spec L a t
    have h2 : algebraMap A L ((t : A) * n - a * p) = 0 := by
      rw [map_sub, map_mul, map_mul, ← hy, ← hspec]
      ring
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl L _).mp h2
    refine ⟨(m : A) * t, q.primeCompl.mul_mem m.2 t.2, ?_⟩
    rw [Ideal.mem_span_singleton']
    exact ⟨(m : A) * a, by linear_combination -hm⟩
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (Ideal.span {p}).radical : (Ideal.span {p}).radical.FG)
  choose! c hcq hcn using hloc
  have hsr : ∀ x ∈ s, x ∈ (Ideal.span {p}).radical := fun x hx => hs ▸ Submodule.subset_span hx
  refine ⟨∏ x ∈ s, c x, ?_, ?_⟩
  · show ∏ x ∈ s, c x ∈ q.primeCompl
    exact Submonoid.prod_mem q.primeCompl (fun x hx => hcq x (hsr x hx))
  · intro n hn
    rw [← hs] at hn
    induction hn using Submodule.span_induction with
    | mem x hx =>
      rw [← Finset.mul_prod_erase s c hx, mul_comm (c x), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hcn x (hsr x hx))
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ a hx

theorem prod_complEmb {A : Type*} [CommMonoid A] {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T)
    (φ : Fin n → A) :
    ∏ j ∈ Finset.univ.filter (fun j => complEmb T j ∈ S), φ (complEmb T j) = ∏ i ∈ S, φ i := by
  classical
  apply Finset.prod_nbij (fun j => complEmb T j)
  · intro j hj
    exact (Finset.mem_filter.mp hj).2
  · intro j₁ _ j₂ _ h
    exact (Tᶜ.orderEmbOfFin rfl).injective h
  · intro i hi
    have hiT : i ∈ Tᶜ := Finset.mem_compl.mpr (Finset.disjoint_left.mp hST hi)
    have : i ∈ Set.range (Tᶜ.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hiT
    obtain ⟨j, hj⟩ := this
    refine ⟨j, ?_, hj⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, complEmb, hj]
    exact hi
  · intro j _
    rfl

end Spreading

section Schemes

variable {M : Scheme.{u}}

private lemma goodPoints_map_germ_ideal_of_le (I : M.IdealSheafData) {x : M} {W U : M.affineOpens}
    (hWU : W ≤ U) (hW : x ∈ W.1) (hU : x ∈ U.1) :
    (I.ideal U).map (M.presheaf.germ U.1 x hU).hom = (I.ideal W).map (M.presheaf.germ W.1 x hW).hom := by
  rw [← I.map_ideal hWU, Ideal.map_map, ← CommRingCat.hom_comp]
  congr 2
  exact (M.presheaf.germ_res _ x hW).symm

theorem map_germ_ideal_eq (I : M.IdealSheafData) {x : M} (U V : M.affineOpens) (hU : x ∈ U.1) (hV : x ∈ V.1) :
    (I.ideal U).map (M.presheaf.germ U.1 x hU).hom = (I.ideal V).map (M.presheaf.germ V.1 x hV).hom := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWUV⟩ :=
    M.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ U.1 ⊓ V.1 from ⟨hU, hV⟩) (U.1 ⊓ V.1).isOpen
  rw [goodPoints_map_germ_ideal_of_le I (W := ⟨W, hW⟩) (fun _ hy => (hWUV hy).1) hxW hU,
    goodPoints_map_germ_ideal_of_le I (W := ⟨W, hW⟩) (fun _ hy => (hWUV hy).2) hxW hV]

theorem goodAt_witness_basicOpen {E X : Closeds M} {x : M} (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n))
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)))
    (hE : (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i})
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (h : Γ(M, U.1)) (hxh : x ∈ M.basicOpen h) :
    IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ (M.basicOpen h) x hxh
        ((M.presheaf.map (homOfLE (M.basicOpen_le h)).op).hom (f i))) ∧
      (Scheme.IdealSheafData.vanishingIdeal E).ideal (M.affineBasicOpen h) =
        Ideal.span {∏ i ∈ S, (M.presheaf.map (homOfLE (M.basicOpen_le h)).op).hom (f i)} ∧
      (Scheme.IdealSheafData.vanishingIdeal X).ideal (M.affineBasicOpen h) =
        Ideal.span ((fun i => (M.presheaf.map (homOfLE (M.basicOpen_le h)).op).hom (f i)) '' (T : Set (Fin n))) := by
  refine ⟨?_, ?_, ?_⟩
  · convert hf using 2 with i
    exact M.presheaf.germ_res_apply _ _ _ _
  · rw [← (Scheme.IdealSheafData.vanishingIdeal E).map_ideal_basicOpen U h, hE, Ideal.map_span,
      Set.image_singleton, map_prod]
  · rw [← (Scheme.IdealSheafData.vanishingIdeal X).map_ideal_basicOpen U h, hX, Ideal.map_span,
      ← Set.image_comp]
    rfl

theorem goodAt_of_basicOpen {E X : Closeds M} {x : M} (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n)) (hST : Disjoint S T)
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)))
    (hE : (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i})
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (h : Γ(M, U.1)) (hxh : x ∈ M.basicOpen h) :
    ∃ (hx' : x ∈ (M.affineBasicOpen h).1) (f' : Fin n → Γ(M, (M.affineBasicOpen h).1)),
      Disjoint S T ∧
      IsRegularSystemOfParameters (M.presheaf.stalk x) n
          (fun i => M.presheaf.germ (M.affineBasicOpen h).1 x hx' (f' i)) ∧
      (Scheme.IdealSheafData.vanishingIdeal E).ideal (M.affineBasicOpen h) = Ideal.span {∏ i ∈ S, f' i} ∧
      (Scheme.IdealSheafData.vanishingIdeal X).ideal (M.affineBasicOpen h) =
        Ideal.span (f' '' (T : Set (Fin n))) := by
  obtain ⟨h1, h2, h3⟩ := goodAt_witness_basicOpen U hx f S T hf hE hX h hxh
  exact ⟨hxh, fun i => (M.presheaf.map (homOfLE (M.basicOpen_le h)).op).hom (f i), hST, h1, h2, h3⟩

private lemma goodPoints_ker_stalkMap (I : M.IdealSheafData) (z : I.subscheme) (U : M.affineOpens)
    (hU : I.subschemeι z ∈ U.1) :
    RingHom.ker (I.subschemeι.stalkMap z).hom =
      (I.ideal U).map (M.presheaf.germ U.1 (I.subschemeι z) hU).hom := by
  have hzero : ∀ a ∈ I.ideal U, (I.subschemeι.app U.1).hom a = 0 := fun a ha => by
    rw [← RingHom.mem_ker, I.ker_subschemeι_app U]
    exact ha
  apply le_antisymm
  · intro y hy
    rw [RingHom.mem_ker] at hy
    let := M.presheaf.algebra_section_stalk ⟨I.subschemeι z, hU⟩
    have hloc := U.2.isLocalization_stalk ⟨I.subschemeι z, hU⟩
    obtain ⟨⟨a, s⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (U.2.primeIdealOf ⟨I.subschemeι z, hU⟩).asIdeal.primeCompl y
    have hys : IsLocalization.mk' (M.presheaf.stalk (I.subschemeι z)) a s *
        M.presheaf.germ U.1 _ hU (s : Γ(M, U.1)) = M.presheaf.germ U.1 _ hU a :=
      IsLocalization.mk'_spec _ a s
    have hsu : IsUnit (M.presheaf.germ U.1 _ hU (s : Γ(M, U.1))) :=
      IsLocalization.map_units (M.presheaf.stalk (I.subschemeι z)) s
    have ha0 : (I.subschemeι.stalkMap z).hom (M.presheaf.germ U.1 _ hU a) = 0 := by
      rw [← hys, map_mul, hy, zero_mul]
    rw [Scheme.Hom.germ_stalkMap_apply] at ha0
    have hU' : IsAffineOpen (I.subschemeι ⁻¹ᵁ U.1) := U.2.preimage _
    let zU : (I.subschemeι ⁻¹ᵁ U.1 : I.subscheme.Opens) := ⟨z, hU⟩
    let := I.subscheme.presheaf.algebra_section_stalk zU
    have hloc' := hU'.isLocalization_stalk zU
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff
      (hU'.primeIdealOf zU).asIdeal.primeCompl (I.subscheme.presheaf.stalk z) _).mp ha0
    obtain ⟨c₀, hc₀⟩ := I.subschemeι_app_surjective U (c : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1))
    have hcu : IsUnit (I.subscheme.presheaf.germ _ z hU (c : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U.1))) :=
      IsLocalization.map_units (I.subscheme.presheaf.stalk z) c
    have hc₀u : IsUnit (M.presheaf.germ U.1 _ hU c₀) := by
      rw [← hc₀, ← Scheme.Hom.germ_stalkMap_apply] at hcu
      exact isUnit_of_map_unit _ _ hcu
    have hmem : c₀ * a ∈ I.ideal U := by
      rw [← I.ker_subschemeι_app U, RingHom.mem_ker, map_mul]
      rw [hc₀]
      exact hc
    have hga : M.presheaf.germ U.1 _ hU a ∈
        (I.ideal U).map (M.presheaf.germ U.1 (I.subschemeι z) hU).hom := by
      have h1 := Ideal.mem_map_of_mem (M.presheaf.germ U.1 (I.subschemeι z) hU).hom hmem
      rw [map_mul] at h1
      obtain ⟨w, hw⟩ := hc₀u
      have h2 := Ideal.mul_mem_left _ (↑w⁻¹ : M.presheaf.stalk (I.subschemeι z)) h1
      rwa [← mul_assoc, ← hw, Units.inv_mul, one_mul] at h2
    obtain ⟨v, hv⟩ := hsu
    have h3 := Ideal.mul_mem_right (↑v⁻¹ : M.presheaf.stalk (I.subschemeι z)) _ hga
    rwa [← hys, ← hv, mul_assoc, Units.mul_inv, mul_one] at h3
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Scheme.Hom.germ_stalkMap_apply, hzero a ha, map_zero]

variable {X : Closeds M}

theorem ker_stalkMap_subschemeι (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme) (U : M.affineOpens)
    (hU : (Scheme.IdealSheafData.vanishingIdeal X).subschemeι z ∈ U.1) :
    RingHom.ker ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι.stalkMap z).hom =
      ((Scheme.IdealSheafData.vanishingIdeal X).ideal U).map
        (M.presheaf.germ U.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hU).hom :=
  goodPoints_ker_stalkMap _ z U hU

private lemma goodPoints_stalk_aux (I : M.IdealSheafData) (z : I.subscheme)
    [IsRegularLocalRing (M.presheaf.stalk (I.subschemeι z))] (U : M.affineOpens) (hU : I.subschemeι z ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (T : Finset (Fin n))
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk (I.subschemeι z)) n
      (fun i => M.presheaf.germ U.1 (I.subschemeι z) hU (f i)))
    (hX : I.ideal U = Ideal.span (f '' (T : Set (Fin n)))) :
    IsRegularLocalRing (I.subscheme.presheaf.stalk z) ∧
      IsRegularSystemOfParameters (I.subscheme.presheaf.stalk z) Tᶜ.card
        (fun j => (I.subschemeι.stalkMap z).hom (M.presheaf.germ U.1 (I.subschemeι z) hU (f (complEmb T j)))) ∧
      ringKrullDim (I.subscheme.presheaf.stalk z) + T.card = ringKrullDim (M.presheaf.stalk (I.subschemeι z)) := by
  have hsurj : Function.Surjective (I.subschemeι.stalkMap z).hom :=
    I.subschemeι.stalkMap_surjective z
  have hker : Ideal.span ((fun i => M.presheaf.germ U.1 _ hU (f i)) '' (T : Set (Fin n))) =
      RingHom.ker (I.subschemeι.stalkMap z).hom := by
    rw [goodPoints_ker_stalkMap I z U hU, hX, Ideal.map_span, ← Set.image_comp]
    rfl
  let e := (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have he : ∀ r, e (Ideal.Quotient.mk _ r) =
      (I.subschemeι.stalkMap z).hom r := by
    intro r
    rfl
  have hreg := isRegularLocalRing_quotient hf T
  have : IsLocalRing (M.presheaf.stalk (I.subschemeι z) ⧸
      Ideal.span ((fun i => M.presheaf.germ U.1 _ hU (f i)) '' (T : Set (Fin n)))) := hreg.toIsLocalRing
  obtain ⟨hrsop, hdim⟩ := isRegularSystemOfParameters_quotient hf T
  have hQ : IsRegularLocalRing (I.subscheme.presheaf.stalk z) :=
    IsRegularLocalRing.of_ringEquiv e
  refine ⟨hQ, ⟨?_, ?_⟩, ?_⟩
  · have hfun : (fun j => (I.subschemeι.stalkMap z).hom
        (M.presheaf.germ U.1 _ hU (f (complEmb T j)))) =
        e ∘ (fun j => Ideal.Quotient.mk _ (M.presheaf.germ U.1 _ hU (f (complEmb T j)))) :=
      funext fun j => (he _).symm
    have h1 := congrArg (Ideal.map e) hrsop.1
    rw [Ideal.map_span, IsLocalRing.map_ringEquiv_maximalIdeal] at h1
    rw [hfun, Set.range_comp]
    exact h1
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hrsop.2
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hdim

theorem goodAt_isRegularLocalRing_stalk_subscheme (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    [IsRegularLocalRing (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z))] (U : M.affineOpens) (hU : (Scheme.IdealSheafData.vanishingIdeal X).subschemeι z ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (T : Finset (Fin n))
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z)) n
      (fun i => M.presheaf.germ U.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hU (f i)))
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n)))) :
    IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal X).subscheme.presheaf.stalk z) ∧
      IsRegularSystemOfParameters ((Scheme.IdealSheafData.vanishingIdeal X).subscheme.presheaf.stalk z) Tᶜ.card
        (fun j => ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι.stalkMap z).hom (M.presheaf.germ U.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hU (f (complEmb T j)))) ∧
      ringKrullDim ((Scheme.IdealSheafData.vanishingIdeal X).subscheme.presheaf.stalk z) + T.card = ringKrullDim (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z)) :=
  goodPoints_stalk_aux _ z U hU f T hf hX

theorem goodAt_exists_generators (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    [IsRegularLocalRing (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z))] (U : M.affineOpens) (hU : (Scheme.IdealSheafData.vanishingIdeal X).subschemeι z ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (T : Finset (Fin n))
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z)) n
      (fun i => M.presheaf.germ U.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hU (f i)))
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (V : M.affineOpens) (hV : (Scheme.IdealSheafData.vanishingIdeal X).subschemeι z ∈ V.1) {m : ℕ} (g : Fin m → Γ(M, V.1))
    (hg : Ideal.span (Set.range g) = (Scheme.IdealSheafData.vanishingIdeal X).ideal V) :
    ∃ τ : Finset (Fin m), τ.card = T.card ∧
      Ideal.span ((fun i => M.presheaf.germ V.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hV (g i)) '' (τ : Set (Fin m))) =
        ((Scheme.IdealSheafData.vanishingIdeal X).ideal V).map (M.presheaf.germ V.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hV).hom := by
  have hsp : ((Scheme.IdealSheafData.vanishingIdeal X).ideal V).map (M.presheaf.germ V.1 _ hV).hom =
      Ideal.span ((fun i => M.presheaf.germ U.1 _ hU (f i)) '' (T : Set (Fin n))) := by
    rw [map_germ_ideal_eq _ V U hV hU, hX, Ideal.map_span, ← Set.image_comp]
    rfl
  have hgen : Ideal.span (Set.range (fun i => M.presheaf.germ V.1 _ hV (g i))) =
      Ideal.span ((fun i => M.presheaf.germ U.1 _ hU (f i)) '' (T : Set (Fin n))) := by
    rw [← hsp, ← hg, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨τ, hτc, hτ⟩ := exists_finset_card_eq_span_eq hf T _ hgen
  exact ⟨τ, hτc, hτ.trans hsp.symm⟩

private lemma goodPoints_snc_aux [IsLocallyNoetherian M] {E : Closeds M} (I : M.IdealSheafData)
    (z : I.subscheme) [IsRegularLocalRing (M.presheaf.stalk (I.subschemeι z))] (U : M.affineOpens)
    (hU : I.subschemeι z ∈ U.1) {n : ℕ} (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n)) (hST : Disjoint S T)
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk (I.subschemeι z)) n
      (fun i => M.presheaf.germ U.1 (I.subschemeι z) hU (f i)))
    (hE : (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i})
    (hX : I.ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (B : Closeds I.subscheme) (W : I.subscheme.Opens) (hzW : z ∈ W)
    (hBW : (B : Set I.subscheme) ∩ W = I.subschemeι.base ⁻¹' (E : Set M) ∩ W) :
    IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) z := by
  classical
  obtain ⟨hQ, hrsop, -⟩ := goodPoints_stalk_aux I z U hU f T hf hX
  refine ⟨hQ, ?_⟩
  let U₀ : I.subscheme.affineOpens := ⟨I.subschemeι ⁻¹ᵁ U.1, U.2.preimage _⟩
  have hzU₀ : z ∈ U₀.1 := hU
  have := IsLocallyNoetherian.component_noetherian (X := M) U
  have : IsNoetherianRing Γ(I.subscheme, U₀.1) :=
    isNoetherianRing_of_surjective _ _ (I.subschemeι.app U.1).hom (I.subschemeι_app_surjective U)
  let p : Γ(I.subscheme, U₀.1) := (I.subschemeι.app U.1).hom (∏ i ∈ S, f i)
  let J : Finset (Fin Tᶜ.card) := Finset.univ.filter (fun j => complEmb T j ∈ S)

  have hradQ : (Ideal.span {I.subscheme.presheaf.germ U₀.1 z hzU₀ p}).radical =
      Ideal.span {I.subscheme.presheaf.germ U₀.1 z hzU₀ p} := by
    have hgp : I.subscheme.presheaf.germ U₀.1 z hzU₀ p = ∏ j ∈ J,
        (I.subschemeι.stalkMap z).hom (M.presheaf.germ U.1 _ hU (f (complEmb T j))) := by
      rw [prod_complEmb hST (fun i => (I.subschemeι.stalkMap z).hom (M.presheaf.germ U.1 _ hU (f i))),
        ← map_prod, ← map_prod, Scheme.Hom.germ_stalkMap_apply]
    rw [hgp]
    exact radical_span_prod_of_isRegularSystemOfParameters hrsop J

  let := I.subscheme.presheaf.algebra_section_stalk (⟨z, hzU₀⟩ : U₀.1)
  have hloc := U₀.2.isLocalization_stalk (⟨z, hzU₀⟩ : U₀.1)
  obtain ⟨c, hcq, hc⟩ := exists_mul_radical_le_of_isLocalization
    (U₀.2.primeIdealOf ⟨z, hzU₀⟩).asIdeal (I.subscheme.presheaf.stalk z) p hradQ
  have hzc : z ∈ I.subscheme.basicOpen c := by
    rw [Scheme.mem_basicOpen _ _ z hzU₀]
    exact IsLocalization.map_units (I.subscheme.presheaf.stalk z)
      (⟨c, hcq⟩ : (U₀.2.primeIdealOf ⟨z, hzU₀⟩).asIdeal.primeCompl)
  obtain ⟨w, hwW, hzw⟩ := U₀.2.exists_basicOpen_le (V := W) ⟨z, hzW⟩ hzU₀
  have hzh : z ∈ I.subscheme.basicOpen (w * c) := by
    rw [Scheme.basicOpen_mul]
    exact ⟨hzw, hzc⟩
  have hhW : I.subscheme.basicOpen (w * c) ≤ W :=
    le_trans (by rw [Scheme.basicOpen_mul]; exact inf_le_left) hwW
  let res := I.subscheme.presheaf.map (homOfLE (I.subscheme.basicOpen_le (w * c))).op
  let U' : I.subscheme.affineOpens := ⟨I.subscheme.basicOpen (w * c), U₀.2.basicOpen (w * c)⟩
  let f' : Fin Tᶜ.card → Γ(I.subscheme, I.subscheme.basicOpen (w * c)) :=
    fun j => res.hom ((I.subschemeι.app U.1).hom (f (complEmb T j)))
  refine ⟨U', hzh, Tᶜ.card, f', J, ?_, ?_⟩
  · convert hrsop using 2 with j
    simp only [f', res]
    rw [I.subscheme.presheaf.germ_res_apply, Scheme.Hom.germ_stalkMap_apply]
  · have hprod' : ∏ j ∈ J, f' j = res.hom p := by
      simp only [f', p, J]
      rw [prod_complEmb hST (fun i => res.hom ((I.subschemeι.app U.1).hom (f i))), ← map_prod, ← map_prod]
    rw [hprod', Scheme.IdealSheafData.vanishingIdeal_ideal]
    suffices key : ∀ hA : IsAffineOpen (I.subscheme.basicOpen (w * c)),
        PrimeSpectrum.vanishingIdeal (hA.fromSpec ⁻¹' (B : Set I.subscheme)) = Ideal.span {res.hom p} from key _
    intro hA
    have hE' : (E : Set M) ∩ U.1 = M.zeroLocus {∏ i ∈ S, f i} ∩ U.1 := by
      have := (Scheme.IdealSheafData.vanishingIdeal E).coe_support_inter U
      rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal, hE, Scheme.zeroLocus_span] at this
    have hpre : hA.fromSpec ⁻¹' (B : Set I.subscheme) =
        hA.fromSpec ⁻¹' I.subscheme.zeroLocus {res.hom p} := by
      ext P
      simp only [Set.mem_preimage]
      have hyD : hA.fromSpec P ∈ I.subscheme.basicOpen (w * c) := by
        have h0 : hA.fromSpec P ∈ Set.range hA.fromSpec := Set.mem_range_self P
        rw [hA.range_fromSpec] at h0
        exact h0
      generalize hA.fromSpec P = y at hyD ⊢
      have hyW : y ∈ W := hhW hyD
      have hyU₀ : y ∈ U₀.1 := I.subscheme.basicOpen_le _ hyD
      have hB : y ∈ (B : Set I.subscheme) ↔ I.subschemeι y ∈ (E : Set M) := by
        have := Set.ext_iff.mp hBW y
        simp only [Set.mem_inter_iff, Set.mem_preimage] at this
        exact ⟨fun h => (this.mp ⟨h, hyW⟩).1, fun h => (this.mpr ⟨h, hyW⟩).1⟩
      have hEz : I.subschemeι y ∈ (E : Set M) ↔ I.subschemeι y ∈ M.zeroLocus {∏ i ∈ S, f i} := by
        have := Set.ext_iff.mp hE' (I.subschemeι y)
        simp only [Set.mem_inter_iff] at this
        exact ⟨fun h => (this.mp ⟨h, hyU₀⟩).1, fun h => (this.mpr ⟨h, hyU₀⟩).1⟩
      have hZ : I.subschemeι y ∈ M.zeroLocus {∏ i ∈ S, f i} ↔ y ∈ I.subscheme.zeroLocus {p} := by
        rw [← Set.mem_preimage, Scheme.preimage_zeroLocus, Set.image_singleton]
      have hZ' : y ∈ I.subscheme.zeroLocus {p} ↔ y ∈ I.subscheme.zeroLocus {res.hom p} := by
        have hzl := Scheme.zeroLocus_map (X := I.subscheme) (I.subscheme.basicOpen_le (w * c)) {p}
        rw [Set.image_singleton] at hzl
        constructor
        · intro h
          change y ∈ I.subscheme.zeroLocus {res.hom p}
          rw [hzl]
          exact Or.inl h
        · intro h
          change y ∈ I.subscheme.zeroLocus {res.hom p} at h
          rw [hzl] at h
          exact h.resolve_right (fun h' => h' hyD)
      rw [hB, hEz, hZ, hZ']
    have h2 : hA.fromSpec ⁻¹' I.subscheme.zeroLocus {res.hom p} = PrimeSpectrum.zeroLocus {res.hom p} :=
      hA.fromSpec_preimage_zeroLocus _
    refine (congrArg PrimeSpectrum.vanishingIdeal (hpre.trans h2)).trans ?_
    rw [← PrimeSpectrum.zeroLocus_span, PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
    have hlocD := U₀.2.isLocalization_basicOpen (w * c)
    refine le_antisymm ?_ Ideal.le_radical
    have hmap : Ideal.span {res.hom p} =
        (Ideal.span {p}).map (algebraMap Γ(I.subscheme, U₀.1) Γ(I.subscheme, I.subscheme.basicOpen (w * c))) := by
      rw [Ideal.map_span, Set.image_singleton]
      rfl
    rw [hmap, ← IsLocalization.map_radical (Submonoid.powers (w * c)), Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap]
    have hcx := Ideal.mem_map_of_mem
      (algebraMap Γ(I.subscheme, U₀.1) Γ(I.subscheme, I.subscheme.basicOpen (w * c))) (hc x hx)
    rw [map_mul] at hcx
    have hu : IsUnit (algebraMap Γ(I.subscheme, U₀.1) Γ(I.subscheme, I.subscheme.basicOpen (w * c)) c) := by
      apply isUnit_of_mul_isUnit_right (x := algebraMap _ _ w)
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit (w * c)
    obtain ⟨u, hu'⟩ := hu
    have h2 := Ideal.mul_mem_left _ (↑u⁻¹) hcx
    rwa [← mul_assoc, ← hu', Units.inv_mul, one_mul] at h2

variable {X : Closeds M} in

theorem goodAt_isStrictNormalCrossingsAt_subscheme [IsLocallyNoetherian M] {E : Closeds M}
    (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    [IsRegularLocalRing (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z))]
    (U : M.affineOpens) (hU : (Scheme.IdealSheafData.vanishingIdeal X).subschemeι z ∈ U.1) {n : ℕ}
    (f : Fin n → Γ(M, U.1)) (S T : Finset (Fin n)) (hST : Disjoint S T)
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z)) n
      (fun i => M.presheaf.germ U.1 ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z) hU (f i)))
    (hE : (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i})
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (B : Closeds (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    (W : (Scheme.IdealSheafData.vanishingIdeal X).subscheme.Opens) (hzW : z ∈ W)
    (hBW : (B : Set (Scheme.IdealSheafData.vanishingIdeal X).subscheme) ∩ W =
      (Scheme.IdealSheafData.vanishingIdeal X).subschemeι.base ⁻¹' (E : Set M) ∩ W) :
    IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) z :=
  goodPoints_snc_aux _ z U hU f S T hST hf hE hX B W hzW hBW

variable {X : Closeds M} in

theorem isRegularLocalRing_stalk_subscheme_of_goodAt {E : Closeds M}
    (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    [IsRegularLocalRing (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z))]
    (hgood : GoodAt E X ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z)) :
    IsRegularLocalRing ((Scheme.IdealSheafData.vanishingIdeal X).subscheme.presheaf.stalk z) := by
  obtain ⟨U, hU, n, f, S, T, -, hf, -, hX⟩ := hgood
  exact (goodPoints_stalk_aux _ z U hU f T hf hX).1

variable {X : Closeds M} in

theorem isStrictNormalCrossingsAt_subscheme_of_goodAt [IsLocallyNoetherian M] {E : Closeds M}
    (z : (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    [IsRegularLocalRing (M.presheaf.stalk ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z))]
    (hgood : GoodAt E X ((Scheme.IdealSheafData.vanishingIdeal X).subschemeι z))
    (B : Closeds (Scheme.IdealSheafData.vanishingIdeal X).subscheme)
    (W : (Scheme.IdealSheafData.vanishingIdeal X).subscheme.Opens) (hzW : z ∈ W)
    (hBW : (B : Set (Scheme.IdealSheafData.vanishingIdeal X).subscheme) ∩ W =
      (Scheme.IdealSheafData.vanishingIdeal X).subschemeι.base ⁻¹' (E : Set M) ∩ W) :
    IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal B) z := by
  obtain ⟨U, hU, n, f, S, T, hST, hf, hE, hX⟩ := hgood
  exact goodPoints_snc_aux _ z U hU f S T hST hf hE hX B W hzW hBW

theorem isClosed_of_maximal_isIrreducible {Y : Type*} [TopologicalSpace Y] {E D : Set Y} (hE : IsClosed E)
    (hD : Maximal (fun s : Set Y => IsIrreducible s ∧ s ⊆ E) D) : IsClosed D := by
  have h := hD.eq_of_subset ⟨hD.1.1.closure, closure_minimal hD.1.2 hE⟩ subset_closure
  rw [h]
  exact isClosed_closure

theorem mem_vanishingIdeal_ideal_iff (Z : Closeds M) (U : M.affineOpens) (s : Γ(M, U.1)) :
    s ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U ↔ (Z : Set M) ∩ U.1 ⊆ M.zeroLocus {s} := by
  constructor
  · intro hs
    have h := (Scheme.IdealSheafData.vanishingIdeal Z).coe_support_inter U
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
    rw [h]
    intro y hy
    refine (M.mem_zeroLocus_iff _ y).mpr (fun g hg => ?_)
    rw [Set.mem_singleton_iff.mp hg]
    exact (M.mem_zeroLocus_iff _ y).mp hy.1 s hs
  · intro hZ
    rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    have hPU : U.2.fromSpec P ∈ U.1 := by
      have h0 : U.2.fromSpec P ∈ Set.range U.2.fromSpec := Set.mem_range_self P
      rw [U.2.range_fromSpec] at h0
      exact h0
    have h1 : P ∈ U.2.fromSpec ⁻¹' M.zeroLocus {s} := hZ ⟨hP, hPU⟩
    rw [U.2.fromSpec_preimage_zeroLocus] at h1
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp h1 rfl

theorem mem_closeds_iff_mem_zeroLocus (Z : Closeds M) (U : M.affineOpens) {y : M} (hy : y ∈ U.1) :
    y ∈ (Z : Set M) ↔ y ∈ M.zeroLocus ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U : Set Γ(M, U.1)) := by
  have h := Set.ext_iff.mp ((Scheme.IdealSheafData.vanishingIdeal Z).coe_support_inter U) y
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
  simp only [Set.mem_inter_iff] at h
  exact ⟨fun h' => (h.mp ⟨h', hy⟩).1, fun h' => (h.mpr ⟨h', hy⟩).1⟩

theorem fromSpecStalk_specializes {x : M} (Q : Spec (M.presheaf.stalk x)) :
    M.fromSpecStalk x Q ⤳ x := by
  have h : M.fromSpecStalk x Q ∈ Set.range (M.fromSpecStalk x) := Set.mem_range_self _
  rw [Scheme.range_fromSpecStalk] at h
  exact h

theorem fromSpecStalk_mem_zeroLocus_iff {U : M.Opens} {x : M} (hx : x ∈ U) (s : Γ(M, U))
    (Q : Spec (M.presheaf.stalk x)) :
    M.fromSpecStalk x Q ∈ M.zeroLocus {s} ↔ M.presheaf.germ U x hx s ∈ PrimeSpectrum.asIdeal Q := by
  have hQU : M.fromSpecStalk x Q ∈ U := (fromSpecStalk_specializes Q).mem_open U.2 hx
  rw [← Set.mem_preimage, Scheme.preimage_zeroLocus, Set.image_singleton, Scheme.fromSpecStalk_app hx]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← Set.image_singleton (f := ((Spec (M.presheaf.stalk x)).presheaf.map (homOfLE le_top).op).hom),
    Scheme.zeroLocus_map, Set.mem_union,
    ← Set.image_singleton (f := (Scheme.ΓSpecIso (M.presheaf.stalk x)).inv.hom),
    Spec_zeroLocus_eq_zeroLocus]
  constructor
  · rintro (h | h)
    · exact (PrimeSpectrum.mem_zeroLocus _ _).mp h rfl
    · exact absurd hQU h
  · intro h
    left
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (Set.singleton_subset_iff.mpr h)

theorem fromSpecStalk_mem_of_map_le (Z : Closeds M) (U : M.affineOpens) {x : M} (hx : x ∈ U.1)
    (Q : Spec (M.presheaf.stalk x))
    (hQ : ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U).map (M.presheaf.germ U.1 x hx).hom ≤
      PrimeSpectrum.asIdeal Q) :
    M.fromSpecStalk x Q ∈ (Z : Set M) := by
  have hQU : M.fromSpecStalk x Q ∈ U.1 := (fromSpecStalk_specializes Q).mem_open U.1.2 hx
  rw [mem_closeds_iff_mem_zeroLocus Z U hQU]
  refine (M.mem_zeroLocus_iff _ _).mpr (fun s hs => ?_)
  have h := (fromSpecStalk_mem_zeroLocus_iff hx s Q).mpr (hQ (Ideal.mem_map_of_mem _ hs))
  exact (M.mem_zeroLocus_iff _ _).mp h s rfl

theorem map_le_of_fromSpecStalk_mem (Z : Closeds M) (U : M.affineOpens) {x : M} (hx : x ∈ U.1)
    (Q : Spec (M.presheaf.stalk x)) (hQ : M.fromSpecStalk x Q ∈ (Z : Set M)) :
    ((Scheme.IdealSheafData.vanishingIdeal Z).ideal U).map (M.presheaf.germ U.1 x hx).hom ≤
      PrimeSpectrum.asIdeal Q := by
  have hQU : M.fromSpecStalk x Q ∈ U.1 := (fromSpecStalk_specializes Q).mem_open U.1.2 hx
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  exact (fromSpecStalk_mem_zeroLocus_iff hx s Q).mp ((mem_vanishingIdeal_ideal_iff Z U s).mp hs ⟨hQ, hQU⟩)

theorem component_ideal_eq_span_germ {E : Closeds M} {x : M} [IsRegularLocalRing (M.presheaf.stalk x)]
    (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ} (f : Fin n → Γ(M, U.1)) (S : Finset (Fin n))
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun i => M.presheaf.germ U.1 x hx (f i)))
    (hE : (Scheme.IdealSheafData.vanishingIdeal E).ideal U = Ideal.span {∏ i ∈ S, f i})
    (El : Closeds M) (hEl : Maximal (fun s : Set M => IsIrreducible s ∧ s ⊆ (E : Set M)) (El : Set M))
    (hxEl : x ∈ (El : Set M)) :
    ∃ i ∈ S, ((Scheme.IdealSheafData.vanishingIdeal El).ideal U).map (M.presheaf.germ U.1 x hx).hom =
      Ideal.span {M.presheaf.germ U.1 x hx (f i)} := by
  classical
  have hirr : IsIrreducible (El : Set M) := hEl.1.1
  have hη : IsGenericPoint hirr.genericPoint (El : Set M) := hirr.isGenericPoint_genericPoint El.2
  set η := hirr.genericPoint
  have hηx : η ⤳ x := hη.specializes hxEl
  have hηU : η ∈ U.1 := hηx.mem_open U.1.2 hx
  have hηE : η ∈ (E : Set M) := hEl.1.2 hη.mem
  have hηprod : η ∈ M.zeroLocus {∏ i ∈ S, f i} := by
    have := (mem_closeds_iff_mem_zeroLocus E U hηU).mp hηE
    rwa [hE, Scheme.zeroLocus_span] at this
  obtain ⟨i, hiS, hηi⟩ : ∃ i ∈ S, η ∈ M.zeroLocus {f i} := by
    by_contra hcon
    push Not at hcon
    have hu : ∀ j ∈ S, IsUnit (M.presheaf.germ U.1 η hηU (f j)) := by
      intro j hj
      have := hcon j hj
      rwa [Scheme.zeroLocus_singleton, Set.mem_compl_iff, not_not, SetLike.mem_coe,
        Scheme.mem_basicOpen _ _ _ hηU] at this
    rw [Scheme.zeroLocus_singleton, Set.mem_compl_iff, SetLike.mem_coe,
      Scheme.mem_basicOpen _ _ _ hηU, map_prod] at hηprod
    exact hηprod (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one hu)
  have hprime : (Ideal.span {M.presheaf.germ U.1 x hx (f i)}).IsPrime :=
    isPrime_span_singleton_of_isRegularSystemOfParameters hf i
  let Qi : Spec (M.presheaf.stalk x) := (⟨Ideal.span {M.presheaf.germ U.1 x hx (f i)}, hprime⟩ :
    PrimeSpectrum (M.presheaf.stalk x))
  have hζU : M.fromSpecStalk x Qi ∈ U.1 := (fromSpecStalk_specializes Qi).mem_open U.1.2 hx
  obtain ⟨Qη, hQη⟩ : ∃ Qη : Spec (M.presheaf.stalk x), M.fromSpecStalk x Qη = η := by
    have : η ∈ Set.range (M.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hηx
    exact this
  have hiQη : M.presheaf.germ U.1 x hx (f i) ∈ PrimeSpectrum.asIdeal Qη := by
    rw [← fromSpecStalk_mem_zeroLocus_iff hx, hQη]
    exact hηi
  have hζη : M.fromSpecStalk x Qi ⤳ η := by
    rw [← hQη]
    have hle : PrimeSpectrum.asIdeal Qi ≤ PrimeSpectrum.asIdeal Qη := (Ideal.span_singleton_le_iff_mem _).mpr hiQη
    have hsp := (PrimeSpectrum.le_iff_specializes (R := M.presheaf.stalk x) Qi Qη).mp
      ((PrimeSpectrum.asIdeal_le_asIdeal Qi Qη).mp hle)
    exact hsp.map (M.fromSpecStalk x).continuous
  have hζE : M.fromSpecStalk x Qi ∈ (E : Set M) := by
    rw [mem_closeds_iff_mem_zeroLocus E U hζU, hE, Scheme.zeroLocus_span, fromSpecStalk_mem_zeroLocus_iff hx]
    show M.presheaf.germ U.1 x hx (∏ j ∈ S, f j) ∈ Ideal.span {M.presheaf.germ U.1 x hx (f i)}
    rw [map_prod]
    exact Ideal.mem_span_singleton.mpr (Finset.dvd_prod_of_mem _ hiS)
  have hcl : (El : Set M) ⊆ closure {M.fromSpecStalk x Qi} := by
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hζη)) isClosed_closure
  have heq := hEl.eq_of_subset ⟨isIrreducible_singleton.closure,
    closure_minimal (Set.singleton_subset_iff.mpr hζE) E.2⟩ hcl
  have hζEl : M.fromSpecStalk x Qi ∈ (El : Set M) := by
    rw [heq]
    exact subset_closure rfl
  refine ⟨i, hiS, le_antisymm ?_ ?_⟩
  · exact map_le_of_fromSpecStalk_mem El U hx Qi hζEl
  · rw [Ideal.span_singleton_le_iff_mem]
    apply Ideal.mem_map_of_mem
    rw [mem_vanishingIdeal_ideal_iff]
    have hsub : (El : Set M) ⊆ M.zeroLocus {f i} := by
      rw [← hη.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηi) (M.zeroLocus_isClosed _)
    exact fun y hy => hsub hy.1

theorem isPrime_span_image_of_isRegularSystemOfParameters {R : Type u} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} {g : Fin n → R} (hg : IsRegularSystemOfParameters R n g) (T : Finset (Fin n)) :
    (Ideal.span (g '' (T : Set (Fin n)))).IsPrime := by
  have := isRegularLocalRing_quotient hg T
  exact (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance

theorem component_inter_spec {X Z El : Closeds M} {x : M} [IsRegularLocalRing (M.presheaf.stalk x)]
    (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ} (f : Fin n → Γ(M, U.1)) (T : Finset (Fin n)) (i : Fin n)
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun j => M.presheaf.germ U.1 x hx (f j)))
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (hxZ : x ∉ (Z : Set M))
    (hEli : ((Scheme.IdealSheafData.vanishingIdeal El).ideal U).map (M.presheaf.germ U.1 x hx).hom =
      Ideal.span {M.presheaf.germ U.1 x hx (f i)})
    (D : Set M)
    (hD : Maximal (fun s : Set M => IsIrreducible s ∧ s ⊆ ((El : Set M) ∩ X) \ Z) D) (hxD : x ∈ closure D) :
    ∃ Q : Spec (M.presheaf.stalk x),
      PrimeSpectrum.asIdeal Q =
        Ideal.span ((fun j => M.presheaf.germ U.1 x hx (f j)) '' ((insert i T : Finset (Fin n)) : Set (Fin n))) ∧
      D = closure {M.fromSpecStalk x Q} ∩ (((El : Set M) ∩ X) \ Z) ∧
      closure D = closure {M.fromSpecStalk x Q} ∧
      ((Scheme.IdealSheafData.vanishingIdeal ⟨closure D, isClosed_closure⟩).ideal U).map
          (M.presheaf.germ U.1 x hx).hom = PrimeSpectrum.asIdeal Q ∧
      ((Scheme.IdealSheafData.vanishingIdeal (El ⊓ X)).ideal U).map (M.presheaf.germ U.1 x hx).hom =
        PrimeSpectrum.asIdeal Q := by
  classical
  set A : Set M := ((El : Set M) ∩ X) \ Z
  have hAcl : closure D ⊆ (El : Set M) ∩ X :=
    closure_minimal (fun y hy => (hD.1.2 hy).1) (El.2.inter X.2)
  let Q : Spec (M.presheaf.stalk x) := (⟨_, isPrime_span_image_of_isRegularSystemOfParameters hf (insert i T)⟩ :
    PrimeSpectrum (M.presheaf.stalk x))
  set ζ := M.fromSpecStalk x Q
  have hζx : ζ ⤳ x := fromSpecStalk_specializes Q
  have hζU : ζ ∈ U.1 := hζx.mem_open U.1.2 hx
  have hiQ : M.presheaf.germ U.1 x hx (f i) ∈ PrimeSpectrum.asIdeal Q :=
    Ideal.subset_span ⟨i, by simp, rfl⟩
  have hTQ : ∀ j ∈ T, M.presheaf.germ U.1 x hx (f j) ∈ PrimeSpectrum.asIdeal Q :=
    fun j hj => Ideal.subset_span ⟨j, by simp [hj], rfl⟩
  have hXmap : ((Scheme.IdealSheafData.vanishingIdeal X).ideal U).map (M.presheaf.germ U.1 x hx).hom =
      Ideal.span ((fun j => M.presheaf.germ U.1 x hx (f j)) '' (T : Set (Fin n))) := by
    rw [hX, Ideal.map_span, ← Set.image_comp]
    rfl
  have hζEl : ζ ∈ (El : Set M) := by
    apply fromSpecStalk_mem_of_map_le El U hx Q
    rw [hEli, Ideal.span_singleton_le_iff_mem]
    exact hiQ
  have hζX : ζ ∈ (X : Set M) := by
    apply fromSpecStalk_mem_of_map_le X U hx Q
    rw [hXmap, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hTQ j hj
  have hζZ : ζ ∉ (Z : Set M) := fun h => hxZ (hζx.mem_closed Z.2 h)
  have hζA : ζ ∈ A := ⟨⟨hζEl, hζX⟩, hζZ⟩

  have hirr : IsIrreducible (closure D) := hD.1.1.closure
  have hθ : IsGenericPoint hirr.genericPoint (closure D) := hirr.isGenericPoint_genericPoint isClosed_closure
  set θ := hirr.genericPoint
  have hθx : θ ⤳ x := hθ.specializes hxD
  obtain ⟨Qθ, hQθ⟩ : ∃ Qθ : Spec (M.presheaf.stalk x), M.fromSpecStalk x Qθ = θ := by
    have : θ ∈ Set.range (M.fromSpecStalk x) := by
      rw [Scheme.range_fromSpecStalk]
      exact hθx
    exact this
  have hθEl : M.fromSpecStalk x Qθ ∈ (El : Set M) := hQθ ▸ (hAcl hθ.mem).1
  have hθX : M.fromSpecStalk x Qθ ∈ (X : Set M) := hQθ ▸ (hAcl hθ.mem).2
  have hQle : PrimeSpectrum.asIdeal Q ≤ PrimeSpectrum.asIdeal Qθ := by
    show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hjT
    · have := map_le_of_fromSpecStalk_mem El U hx Qθ hθEl
      rw [hEli] at this
      exact this (Ideal.mem_span_singleton_self _)
    · have := map_le_of_fromSpecStalk_mem X U hx Qθ hθX
      rw [hXmap] at this
      exact this (Ideal.subset_span ⟨j, hjT, rfl⟩)
  have hζθ : ζ ⤳ θ := by
    rw [← hQθ]
    have hsp := (PrimeSpectrum.le_iff_specializes (R := M.presheaf.stalk x) Q Qθ).mp
      ((PrimeSpectrum.asIdeal_le_asIdeal Q Qθ).mp hQle)
    exact hsp.map (M.fromSpecStalk x).continuous

  set C : Set M := closure {ζ} ∩ A
  have hCirr : IsIrreducible C := by
    have hcl : closure C = closure {ζ} := by
      apply le_antisymm
      · exact closure_minimal Set.inter_subset_left isClosed_closure
      · exact closure_mono (Set.singleton_subset_iff.mpr ⟨subset_closure rfl, hζA⟩)
    rw [← isIrreducible_iff_closure, hcl]
    exact isIrreducible_singleton.closure
  have hDC : D ⊆ C := by
    intro y hy
    refine ⟨?_, hD.1.2 hy⟩
    have h1 : y ∈ closure {θ} := by rw [hθ.def]; exact subset_closure hy
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hζθ))
      isClosed_closure h1
  have hDeq : D = C := hD.eq_of_subset ⟨hCirr, Set.inter_subset_right⟩ hDC
  have hζD : ζ ∈ D := by rw [hDeq]; exact ⟨subset_closure rfl, hζA⟩
  have hclD : closure D = closure {ζ} := by
    apply le_antisymm
    · rw [hDeq]; exact closure_minimal Set.inter_subset_left isClosed_closure
    · exact closure_mono (Set.singleton_subset_iff.mpr hζD)
  refine ⟨Q, rfl, hDeq, hclD, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact map_le_of_fromSpecStalk_mem ⟨closure D, isClosed_closure⟩ U hx Q (subset_closure hζD)
  · show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hjT
    · have hle : (Scheme.IdealSheafData.vanishingIdeal El).ideal U ≤
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure D, isClosed_closure⟩).ideal U :=
        Scheme.IdealSheafData.vanishingIdeal_antimono (fun y hy => (hAcl hy).1) U
      have := Ideal.map_mono (f := (M.presheaf.germ U.1 x hx).hom) hle
      rw [hEli] at this
      exact this (Ideal.mem_span_singleton_self _)
    · have hle : (Scheme.IdealSheafData.vanishingIdeal X).ideal U ≤
          (Scheme.IdealSheafData.vanishingIdeal ⟨closure D, isClosed_closure⟩).ideal U :=
        Scheme.IdealSheafData.vanishingIdeal_antimono (fun y hy => (hAcl hy).2) U
      have := Ideal.map_mono (f := (M.presheaf.germ U.1 x hx).hom) hle
      rw [hXmap] at this
      exact this (Ideal.subset_span ⟨j, hjT, rfl⟩)
  · exact map_le_of_fromSpecStalk_mem (El ⊓ X) U hx Q ⟨hζEl, hζX⟩
  · show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hjT
    · have hle : (Scheme.IdealSheafData.vanishingIdeal El).ideal U ≤
          (Scheme.IdealSheafData.vanishingIdeal (El ⊓ X)).ideal U :=
        Scheme.IdealSheafData.vanishingIdeal_antimono inf_le_left U
      have := Ideal.map_mono (f := (M.presheaf.germ U.1 x hx).hom) hle
      rw [hEli] at this
      exact this (Ideal.mem_span_singleton_self _)
    · have hle : (Scheme.IdealSheafData.vanishingIdeal X).ideal U ≤
          (Scheme.IdealSheafData.vanishingIdeal (El ⊓ X)).ideal U :=
        Scheme.IdealSheafData.vanishingIdeal_antimono inf_le_right U
      have := Ideal.map_mono (f := (M.presheaf.germ U.1 x hx).hom) hle
      rw [hXmap] at this
      exact this (Ideal.subset_span ⟨j, hjT, rfl⟩)

theorem component_inter_unique {X Z El : Closeds M} {x : M} [IsRegularLocalRing (M.presheaf.stalk x)]
    (U : M.affineOpens) (hx : x ∈ U.1) {n : ℕ} (f : Fin n → Γ(M, U.1)) (T : Finset (Fin n)) (i : Fin n)
    (hf : IsRegularSystemOfParameters (M.presheaf.stalk x) n (fun j => M.presheaf.germ U.1 x hx (f j)))
    (hX : (Scheme.IdealSheafData.vanishingIdeal X).ideal U = Ideal.span (f '' (T : Set (Fin n))))
    (hxZ : x ∉ (Z : Set M))
    (hEli : ((Scheme.IdealSheafData.vanishingIdeal El).ideal U).map (M.presheaf.germ U.1 x hx).hom =
      Ideal.span {M.presheaf.germ U.1 x hx (f i)})
    (D D' : Set M)
    (hD : Maximal (fun s : Set M => IsIrreducible s ∧ s ⊆ ((El : Set M) ∩ X) \ Z) D) (hxD : x ∈ closure D)
    (hD' : Maximal (fun s : Set M => IsIrreducible s ∧ s ⊆ ((El : Set M) ∩ X) \ Z) D') (hxD' : x ∈ closure D') :
    D = D' := by
  obtain ⟨Q, hQ, hDQ, -⟩ := component_inter_spec U hx f T i hf hX hxZ hEli D hD hxD
  obtain ⟨Q', hQ', hDQ', -⟩ := component_inter_spec U hx f T i hf hX hxZ hEli D' hD' hxD'
  have : Q = Q' := PrimeSpectrum.ext (hQ.trans hQ'.symm)
  rw [hDQ, hDQ', this]

end Schemes

end Together.Embedded.GoodPoints
