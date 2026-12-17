import Mathlib

open IsLocalRing Module

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

noncomputable def cotangentImageOfIdeal (J : Ideal R) : Submodule (ResidueField R) (CotangentSpace R) :=
  Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' {y | (y : R) ∈ J})

lemma span_eq_top_of_maximalIdeal_le (s : Set (maximalIdeal R))
    (h : maximalIdeal R ≤ Submodule.span R (Subtype.val '' s)) :
    Submodule.span R s = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have h1 : x ∈ Submodule.span R (Subtype.val '' s) := h hx
  have h2 : Submodule.span R (Subtype.val '' s) =
      (Submodule.span R s).map (maximalIdeal R).subtype := by
    rw [Submodule.map_span]; rfl
  rw [h2] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  have : y = ⟨x, hx⟩ := Subtype.ext hyx
  rwa [← this]

lemma maximalIdeal_le_span_image_of_span_eq_top (s : Set (maximalIdeal R)) (h : Submodule.span R s = ⊤) :
    maximalIdeal R ≤ Submodule.span R (Subtype.val '' s) := by
  intro x hx
  have h2 : Submodule.span R (Subtype.val '' s) =
      (Submodule.span R s).map (maximalIdeal R).subtype := by
    rw [Submodule.map_span]; rfl
  rw [h2, h]
  exact ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩

lemma exists_lift_complement_cotangentImageOfIdeal (J : Ideal R) :
    ∃ (n : ℕ) (y : Fin n → maximalIdeal R),
      n + finrank (ResidueField R) (cotangentImageOfIdeal J) ≤ finrank (ResidueField R) (CotangentSpace R) ∧
      maximalIdeal R ≤ J ⊔ Ideal.span (Set.range fun i ↦ (y i : R)) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (cotangentImageOfIdeal J)
  let b := Module.finBasis (ResidueField R) q
  choose y hy using fun i ↦ (maximalIdeal R).toCotangent_surjective (b i : CotangentSpace R)
  refine ⟨_, y, ?_, ?_⟩
  · rw [add_comm, Submodule.finrank_add_eq_of_isCompl hq]
  · let s : Set (maximalIdeal R) := {y | (y : R) ∈ J} ∪ Set.range y
    have hs : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' s) = ⊤ := by
      rw [Set.image_union, Submodule.span_union, eq_top_iff, ← hq.sup_eq_top]
      refine sup_le_sup le_rfl ?_
      have : q = Submodule.span (ResidueField R) (Set.range fun i ↦ (b i : CotangentSpace R)) := by
        rw [show (fun i ↦ (b i : CotangentSpace R)) = q.subtype ∘ b from rfl, Set.range_comp,
          Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
      refine this.le.trans (Submodule.span_mono ?_)
      rintro _ ⟨i, rfl⟩
      exact ⟨y i, ⟨i, rfl⟩, hy i⟩
    have := maximalIdeal_le_span_image_of_span_eq_top s ((CotangentSpace.span_image_eq_top_iff).mp hs)
    refine this.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨z, hz | ⟨i, rfl⟩, rfl⟩
    · exact Ideal.mem_sup_left hz
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)

lemma spanFinrank_span_range_le {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] {n : ℕ}
    (f : Fin n → M) : (Submodule.span S (Set.range f)).spanFinrank ≤ n := by
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

lemma spanFinrank_quotient_add_finrank_cotangentImage_le (J : Ideal R) [IsLocalRing (R ⧸ J)] :
    (maximalIdeal (R ⧸ J)).spanFinrank + finrank (ResidueField R) (cotangentImageOfIdeal J) ≤
      finrank (ResidueField R) (CotangentSpace R) := by
  obtain ⟨n, y, hn, hy⟩ := exists_lift_complement_cotangentImageOfIdeal J
  refine le_trans (Nat.add_le_add_right ?_ _) hn
  have hm : maximalIdeal (R ⧸ J) =
      Ideal.span (Set.range fun i ↦ Ideal.Quotient.mk J (y i : R)) := by
    rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
    refine le_antisymm ?_ ?_
    · refine (Ideal.map_mono hy).trans ?_
      rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp]
      rfl
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (y i).2
  rw [hm]
  exact spanFinrank_span_range_le _

lemma finrank_cotangentSpace_le_spanFinrank_quotient_add (J : Ideal R) (hJ : J ≤ maximalIdeal R) [IsLocalRing (R ⧸ J)] :
    finrank (ResidueField R) (CotangentSpace R) ≤
      (maximalIdeal (R ⧸ J)).spanFinrank + finrank (ResidueField R) (cotangentImageOfIdeal J) := by
  have hfg : (maximalIdeal (R ⧸ J)).FG := (maximalIdeal (R ⧸ J)).fg_of_isNoetherianRing
  obtain ⟨t, ht, hts⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  choose l hl using fun z : t ↦ Ideal.Quotient.mk_surjective (I := J) (z : R ⧸ J)
  have hlm : ∀ z, l z ∈ maximalIdeal R := by
    intro z
    rw [← maximalIdeal_comap (Ideal.Quotient.mk J), Ideal.mem_comap, hl, ← hts]
    exact Submodule.subset_span z.2
  let s : Set (maximalIdeal R) := {y | (y : R) ∈ J} ∪ Set.range fun z ↦ ⟨l z, hlm z⟩
  have hs : Submodule.span R s = ⊤ := by
    apply span_eq_top_of_maximalIdeal_le
    intro x hx
    have hx' : Ideal.Quotient.mk J x ∈ Ideal.map (Ideal.Quotient.mk J) (Ideal.span (Set.range l)) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have : Set.range (Ideal.Quotient.mk J ∘ l) = (t : Set (R ⧸ J)) := by
        ext w; constructor
        · rintro ⟨z, rfl⟩; simp [hl]
        · intro hw; exact ⟨⟨w, hw⟩, by simp [hl]⟩
      rw [this]
      change _ ∈ Submodule.span (R ⧸ J) (t : Set (R ⧸ J))
      rw [hts, ← Ideal.mem_comap, maximalIdeal_comap]
      exact hx
    obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hx'
    have hxz : x - z ∈ J := by
      rw [← Ideal.Quotient.eq]; exact hzx.symm
    have h1 : J ≤ Submodule.span R (Subtype.val '' s) := fun j hj ↦
      Submodule.subset_span ⟨⟨j, hJ hj⟩, Or.inl hj, rfl⟩
    have h2 : Ideal.span (Set.range l) ≤ Submodule.span R (Subtype.val '' s) := by
      rw [Ideal.span, Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span ⟨⟨l z, hlm z⟩, Or.inr ⟨z, rfl⟩, rfl⟩
    have := Submodule.add_mem _ (h1 hxz) (h2 hz)
    simpa using this
  have hs' := (CotangentSpace.span_image_eq_top_iff (s := s)).mpr hs
  rw [Set.image_union, Submodule.span_union] at hs'
  have key := Submodule.finrank_add_le_finrank_add_finrank (cotangentImageOfIdeal J)
    (Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent ''
      Set.range fun z ↦ (⟨l z, hlm z⟩ : maximalIdeal R)))
  rw [show cotangentImageOfIdeal J = Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' {y | (y : R) ∈ J})
    from rfl, hs', finrank_top] at key
  refine key.trans ?_
  rw [add_comm]
  refine Nat.add_le_add_right ?_ _
  rw [← ht, ← Set.range_comp]
  refine (finrank_range_le_card (R := ResidueField R) _).trans ?_
  simp

lemma spanFinrank_quotient_add_finrank_cotangentImage_eq (J : Ideal R) (hJ : J ≤ maximalIdeal R) [IsLocalRing (R ⧸ J)] :
    (maximalIdeal (R ⧸ J)).spanFinrank + finrank (ResidueField R) (cotangentImageOfIdeal J) =
      finrank (ResidueField R) (CotangentSpace R) :=
  le_antisymm (spanFinrank_quotient_add_finrank_cotangentImage_le J) (finrank_cotangentSpace_le_spanFinrank_quotient_add J hJ)

lemma maximalIdeal_not_le_sq {S : Type*} [CommRing S] [IsLocalRing S]
    (h : finrank (ResidueField S) (CotangentSpace S) ≠ 0) :
    ¬ maximalIdeal S ≤ maximalIdeal S ^ 2 := by
  intro hle
  apply h
  have : Subsingleton (CotangentSpace S) := by
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨a, rfl⟩ := (maximalIdeal S).toCotangent_surjective a
    obtain ⟨b, rfl⟩ := (maximalIdeal S).toCotangent_surjective b
    rw [((maximalIdeal S).toCotangent_eq_zero a).mpr (hle a.2),
      ((maximalIdeal S).toCotangent_eq_zero b).mpr (hle b.2)]
  exact Module.finrank_zero_of_subsingleton

lemma maximalIdeal_not_le_of_mem_minimalPrimes {S : Type*} [CommRing S] [IsLocalRing S] (h : ringKrullDim S ≠ 0)
    (p : Ideal S) (hp : p ∈ minimalPrimes S) : ¬ maximalIdeal S ≤ p := by
  intro hle
  have : p.IsPrime := hp.1.1
  have heq : p = maximalIdeal S := le_antisymm (le_maximalIdeal this.ne_top) hle
  have h0 : (maximalIdeal S).height = 0 := by
    rw [Ideal.height_eq_zero_iff, ← heq]; exact hp
  apply h
  rw [← maximalIdeal_height_eq_ringKrullDim, h0]
  rfl

lemma exists_notMem_sq_notMem_minimalPrimes {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (h1 : finrank (ResidueField S) (CotangentSpace S) ≠ 0) (h2 : ringKrullDim S ≠ 0) :
    ∃ x ∈ maximalIdeal S, x ∉ maximalIdeal S ^ 2 ∧ ∀ p ∈ minimalPrimes S, x ∉ p := by
  classical
  have hmin : (minimalPrimes S).Finite := minimalPrimes.finite_of_isNoetherianRing S
  let s : Finset (Ideal S) := insert (maximalIdeal S ^ 2) hmin.toFinset
  have hnot : ¬ ((maximalIdeal S : Set S) ⊆ ⋃ i ∈ (↑s : Set (Ideal S)), ((id i : Ideal S) : Set S)) := by
    rw [Ideal.subset_union_prime (maximalIdeal S ^ 2) (maximalIdeal S ^ 2)]
    · rintro ⟨i, hi, hle⟩
      rcases Finset.mem_insert.mp hi with hi | hi
      · subst hi; exact maximalIdeal_not_le_sq h1 hle
      · exact maximalIdeal_not_le_of_mem_minimalPrimes h2 i (hmin.mem_toFinset.mp hi) hle
    · intro i hi hne _
      rcases Finset.mem_insert.mp hi with hi | hi
      · exact absurd hi hne
      · exact (hmin.mem_toFinset.mp hi).1.1
  obtain ⟨x, hxm, hx⟩ := Set.not_subset.mp hnot
  refine ⟨x, hxm, fun h ↦ hx ?_, fun p hp h ↦ hx ?_⟩
  · exact Set.mem_biUnion (x := maximalIdeal S ^ 2) (by simp [s]) h
  · exact Set.mem_biUnion (x := p) (by simp [s, hp]) h

lemma one_le_finrank_cotangentImageOfIdeal_span_singleton {S : Type*} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (x : S)
    (hxm : x ∈ maximalIdeal S) (hx2 : x ∉ maximalIdeal S ^ 2) :
    1 ≤ finrank (ResidueField S) (cotangentImageOfIdeal (Ideal.span {x})) := by
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hbot
  have : (maximalIdeal S).toCotangent ⟨x, hxm⟩ ∈ cotangentImageOfIdeal (Ideal.span {x}) :=
    Submodule.subset_span ⟨⟨x, hxm⟩, Ideal.mem_span_singleton_self x, rfl⟩
  rw [hbot, Submodule.mem_bot, Ideal.toCotangent_eq_zero] at this
  exact hx2 this

lemma exists_nat_of_ringKrullDim_le {S : Type*} [CommRing S] [Nontrivial S] {n : ℕ}
    (h : ringKrullDim S ≤ n) : ∃ k : ℕ, ringKrullDim S = k ∧ k ≤ n := by
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := S)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot (by simp) h0)
  have het : e ≠ ⊤ := by
    rintro rfl
    rw [← he] at h
    have h' : (⊤ : ℕ∞) ≤ n := by exact_mod_cast h
    exact absurd h' (by simp)
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp het
  refine ⟨k, he.symm, ?_⟩
  rw [← he] at h
  exact_mod_cast h

lemma isDomain_of_bot_isPrime {S : Type*} [CommRing S] (h : (⊥ : Ideal S).IsPrime) : IsDomain S := by
  have : IsDomain (S ⧸ (⊥ : Ideal S)) := (Ideal.Quotient.isDomain_iff_prime ⊥).mpr h
  exact Function.Injective.isDomain (RingEquiv.quotientBot S).symm.toRingHom
    (RingEquiv.quotientBot S).symm.injective

set_option synthInstance.maxHeartbeats 200000 in
theorem isDomain_of_spanFinrank_maximalIdeal_eq : ∀ (d : ℕ) (S : Type*) [CommRing S] [IsRegularLocalRing S],
    (maximalIdeal S).spanFinrank = d → IsDomain S := by
  intro d
  induction d with
  | zero =>
    intro S _ _ hd
    have hm : maximalIdeal S = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (maximalIdeal S).fg_of_isNoetherianRing).mp hd
    apply isDomain_of_bot_isPrime
    rw [← hm]; exact (maximalIdeal.isMaximal S).isPrime
  | succ d ih =>
    intro S _ _ hd
    have hdim : ringKrullDim S = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← hd]; exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
    have hV : finrank (ResidueField S) (CotangentSpace S) = d + 1 := by
      rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hd]
    obtain ⟨x, hxm, hx2, hxp⟩ := exists_notMem_sq_notMem_minimalPrimes (S := S) (by omega) (by rw [hdim]; norm_cast)
    let J : Ideal S := Ideal.span {x}
    have hJm : J ≤ maximalIdeal S := (Ideal.span_singleton_le_iff_mem _).mpr hxm
    have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (maximalIdeal.isMaximal S).ne_top hJm)
    have : IsLocalRing (S ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hW : 1 ≤ finrank (ResidueField S) (cotangentImageOfIdeal J) := one_le_finrank_cotangentImageOfIdeal_span_singleton x hxm hx2
    have hq := spanFinrank_quotient_add_finrank_cotangentImage_eq J hJm
    rw [hV] at hq
    have hq' : (maximalIdeal (S ⧸ J)).spanFinrank ≤ d := by omega
    obtain ⟨k, hk, hkd⟩ := exists_nat_of_ringKrullDim_le
      ((ringKrullDim_le_spanFinrank_maximalIdeal (R := S ⧸ J)).trans (by exact_mod_cast hq'))
    have hkrull := ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank J
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hJm)
    have hJ1 : J.spanFinrank ≤ 1 := by
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)).trans ?_
      simp
    rw [hdim, hk] at hkrull
    have hkrull' : d + 1 ≤ k + J.spanFinrank := by exact_mod_cast hkrull
    have hk' : (maximalIdeal (S ⧸ J)).spanFinrank = d := by
      have h3 : k ≤ (maximalIdeal (S ⧸ J)).spanFinrank := by
        have := ringKrullDim_le_spanFinrank_maximalIdeal (R := S ⧸ J)
        rw [hk] at this; exact_mod_cast this
      omega
    have : IsRegularLocalRing (S ⧸ J) := by
      apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
      rw [hk, hk']; exact_mod_cast (by omega : d ≤ k)
    have hdom := ih (S ⧸ J) hk'
    have hJp : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp hdom
    obtain ⟨p, hp, hpJ⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := J) bot_le
    have hpm : p ∈ minimalPrimes S := hp
    have hpp : p.IsPrime := hp.1.1
    have hle : p ≤ maximalIdeal S • p := by
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hpJ hy)
      have ha : a ∈ p := (hpp.mem_or_mem hy).resolve_right (hxp p hpm)
      rw [mul_comm]
      exact Submodule.smul_mem_smul hxm ha
    have hbot : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) p
      p.fg_of_isNoetherianRing hle (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    apply isDomain_of_bot_isPrime
    rw [← hbot]; exact hpp

instance (priority := 100) instIsDomainOfIsRegularLocalRing (S : Type*) [CommRing S] [IsRegularLocalRing S] : IsDomain S :=
  isDomain_of_spanFinrank_maximalIdeal_eq _ S rfl

lemma nontrivial_quotient_of_le_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S] (J : Ideal S)
    (hJ : J ≤ maximalIdeal S) : Nontrivial (S ⧸ J) :=
  Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hJ)

theorem exists_span_eq_linearIndependent_toCotangent {P : Type*} [CommRing P] [IsRegularLocalRing P] (I : Ideal P)
    (hI : I ≤ maximalIdeal P) [IsRegularLocalRing (P ⧸ I)] :
    ∃ (n : ℕ) (f : Fin n → maximalIdeal P), Ideal.span (Set.range fun i ↦ (f i : P)) = I ∧
      LinearIndependent (ResidueField P) (fun i ↦ (maximalIdeal P).toCotangent (f i)) := by
  classical
  obtain ⟨b, hbT, hbspan, hbli⟩ := exists_linearIndependent (ResidueField P)
    ((maximalIdeal P).toCotangent '' {y | (y : P) ∈ I})
  have hbfin : b.Finite := hbli.setFinite
  have : Finite b := hbfin
  let e := Finite.equivFin b
  choose pre hpreI hpre using fun v : b ↦ hbT v.2
  let f : Fin (Nat.card b) → maximalIdeal P := fun i ↦ pre (e.symm i)
  have hfI : ∀ i, ((f i : maximalIdeal P) : P) ∈ I := fun i ↦ hpreI _
  have hf : ∀ i, (maximalIdeal P).toCotangent (f i) = (e.symm i : CotangentSpace P) :=
    fun i ↦ hpre _
  refine ⟨Nat.card b, f, ?_, ?_⟩
  swap
  · have : (fun i ↦ (maximalIdeal P).toCotangent (f i)) = ((↑) : b → CotangentSpace P) ∘ e.symm := by
      funext i; exact hf i
    rw [this]
    exact hbli.comp _ e.symm.injective
  set J : Ideal P := Ideal.span (Set.range fun i ↦ (f i : P)) with hJdef
  have hJI : J ≤ I := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hfI i)
  have hJm : J ≤ maximalIdeal P := hJI.trans hI
  have hW : cotangentImageOfIdeal J = cotangentImageOfIdeal I := by
    refine le_antisymm (Submodule.span_mono (Set.image_mono fun y hy ↦ hJI hy)) ?_
    change Submodule.span _ _ ≤ _
    rw [← hbspan, Submodule.span_le]
    intro v hv
    refine Submodule.subset_span ⟨f (e ⟨v, hv⟩), Ideal.subset_span ⟨e ⟨v, hv⟩, rfl⟩, ?_⟩
    rw [hf, Equiv.symm_apply_apply]
  have : Nontrivial (P ⧸ J) := nontrivial_quotient_of_le_maximalIdeal J hJm
  have : IsLocalRing (P ⧸ J) := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have h1 := spanFinrank_quotient_add_finrank_cotangentImage_eq J hJm
  have h2 := spanFinrank_quotient_add_finrank_cotangentImage_eq I hI
  rw [hW] at h1
  have hsp : (maximalIdeal (P ⧸ J)).spanFinrank = (maximalIdeal (P ⧸ I)).spanFinrank := by omega
  have hregI := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := P ⧸ I))
  have hsurj := Ideal.Quotient.factor_surjective hJI
  have hdimJI : ringKrullDim (P ⧸ I) ≤ ringKrullDim (P ⧸ J) := ringKrullDim_le_of_surjective _ hsurj
  have : IsRegularLocalRing (P ⧸ J) := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hsp, hregI]; exact hdimJI
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hfI i)) ?_
  intro z hz
  by_contra hzJ
  have hz0 : Ideal.Quotient.mk J z ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hnzd : Ideal.Quotient.mk J z ∈ nonZeroDivisors (P ⧸ J) := mem_nonZeroDivisors_of_ne_zero hz0
  have h3 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
  have hlift : ∀ a ∈ Ideal.span {Ideal.Quotient.mk J z}, Ideal.Quotient.factor hJI a = 0 := by
    intro a ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hz, mul_zero]
  have h4 : ringKrullDim (P ⧸ I) ≤ ringKrullDim ((P ⧸ J) ⧸ Ideal.span {Ideal.Quotient.mk J z}) := by
    refine ringKrullDim_le_of_surjective (Ideal.Quotient.lift _ (Ideal.Quotient.factor hJI) hlift) ?_
    intro w
    obtain ⟨w, rfl⟩ := hsurj w
    exact ⟨Ideal.Quotient.mk _ w, rfl⟩
  have h5 := ringKrullDim_le_spanFinrank_maximalIdeal (R := P ⧸ J)
  rw [hsp] at h5
  rw [← hregI] at h4
  have h6 : ((maximalIdeal (P ⧸ I)).spanFinrank : WithBot ℕ∞) + 1 ≤
      (maximalIdeal (P ⧸ I)).spanFinrank :=
    ((by gcongr : ((maximalIdeal (P ⧸ I)).spanFinrank : WithBot ℕ∞) + 1 ≤ _ + 1).trans h3).trans h5
  have h7 : (maximalIdeal (P ⧸ I)).spanFinrank + 1 ≤ (maximalIdeal (P ⧸ I)).spanFinrank := by
    exact_mod_cast h6
  omega

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent
