import Desingularization.LogResolution.ResolutionOverIntegers.RegularSequences.CycleRationalEquivalenceDefs
import Desingularization.LogResolution.ResolutionOverIntegers.FamilyExtensions.RegularLocalRingQuotientByNonSquare
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UniqueFactorizationRegularLocalRing
noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence

universe u

namespace RegularQuotient

open IsLocalRing Ideal

lemma ringKrullDim_eq_spanFinrank_maximalIdeal (O : Type*) [CommRing O] [IsRegularLocalRing O] :
    ringKrullDim O = ((maximalIdeal O).spanFinrank : WithBot ℕ∞) :=
  IsRegularLocalRing.spanFinrank_maximalIdeal.symm

lemma withBot_natCast_le_iff {a b : ℕ} : (a : WithBot ℕ∞) ≤ (b : WithBot ℕ∞) ↔ a ≤ b := by
  exact_mod_cast Iff.rfl

lemma withBot_natCast_add_one (a : ℕ) : (a : WithBot ℕ∞) + 1 = ((a + 1 : ℕ) : WithBot ℕ∞) := by
  push_cast; rfl

lemma spanFinrank_maximalIdeal_le_of_le_sq {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    (J : Ideal O) [IsLocalRing (O ⧸ J)] (hJ : J ≤ maximalIdeal O ^ 2) :
    (maximalIdeal O).spanFinrank ≤ (maximalIdeal (O ⧸ J)).spanFinrank := by
  classical
  set m := maximalIdeal O
  have hfg : (maximalIdeal (O ⧸ J)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  let lift : O ⧸ J → O := fun z => (Ideal.Quotient.mk_surjective z).choose
  have hlift : ∀ z, Ideal.Quotient.mk J (lift z) = z := fun z =>
    (Ideal.Quotient.mk_surjective z).choose_spec
  set t : Finset O := s.image lift
  have hmapt : (Ideal.span (t : Set O)).map (Ideal.Quotient.mk J) = maximalIdeal (O ⧸ J) := by
    rw [Ideal.map_span, Finset.coe_image, Set.image_image]
    simp only [hlift, Set.image_id']
    exact hspan
  have hJm : J ≤ m := hJ.trans (Ideal.pow_le_self two_ne_zero)
  have hmq : maximalIdeal (O ⧸ J) = m.map (Ideal.Quotient.mk J) :=
    Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.maximalIdeal_quotient_eq_map J
  have hle : m ≤ Ideal.span (t : Set O) ⊔ J := by
    intro a ha
    have h1 : Ideal.Quotient.mk J a ∈ (Ideal.span (t : Set O)).map (Ideal.Quotient.mk J) := by
      rw [hmapt, hmq]; exact Ideal.mem_map_of_mem _ ha
    have h2 := Ideal.mem_comap.mpr h1
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker] at h2
  have htm : Ideal.span (t : Set O) ≤ m := by
    have : Ideal.span (t : Set O) ≤ (maximalIdeal (O ⧸ J)).comap (Ideal.Quotient.mk J) :=
      Ideal.le_comap_of_map_le hmapt.le
    refine this.trans ?_
    rw [hmq, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_le le_rfl hJm
  have hnak : m ≤ Ideal.span (t : Set O) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := m) (IsNoetherian.noetherian _) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · refine hle.trans (sup_le_sup_left ?_ _)
      rw [smul_eq_mul, ← pow_two]; exact hJ
  have heq : m = Ideal.span (t : Set O) := le_antisymm hnak htm
  rw [heq]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite t.finite_toSet).trans ?_
  rw [Set.ncard_coe_finset, ← hs]
  exact Finset.card_image_le

lemma isDomain_of_isRegularLocalRing (O : Type u) [CommRing O] [IsRegularLocalRing O] : IsDomain O :=
  (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing O).1

lemma ne_top_of_isLocalRing_quotient {O : Type*} [CommRing O] (J : Ideal O) [IsLocalRing (O ⧸ J)] : J ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp inferInstance

lemma exists_quotient_span_isRegularLocalRing_of_not_mem_sq {O : Type*} [CommRing O] [IsRegularLocalRing O] {x : O}
    (hx : x ∈ maximalIdeal O) (hx2 : x ∉ maximalIdeal O ^ 2) :
    ∃ _ : IsRegularLocalRing (O ⧸ Ideal.span {x}),
      (maximalIdeal (O ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal O).spanFinrank := by
  have hreg : IsRegularLocalRing (O ⧸ Ideal.span {x}) :=
    Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.isRegularLocalRing_quotient_of_not_mem_sq hx hx2
  refine ⟨hreg, le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.RegularLocalQuotient.spanFinrank_maximalIdeal_quotient_add_one_le hx hx2) ?_⟩
  have h2 : ringKrullDim O ≤ ringKrullDim (O ⧸ Ideal.span {x}) + 1 := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_encard {x} (by
      rw [Set.singleton_subset_iff, Ring.jacobson_eq_sInf_isMaximal]
      refine (Submodule.mem_sInf).mpr fun I hI => ?_
      rw [IsLocalRing.eq_maximalIdeal hI]; exact hx)
    simpa using this
  rw [ringKrullDim_eq_spanFinrank_maximalIdeal, ringKrullDim_eq_spanFinrank_maximalIdeal, withBot_natCast_add_one, withBot_natCast_le_iff] at h2
  exact h2

lemma succ_le_height_of_le_height_map_quotient {O : Type*} [CommRing O] [IsDomain O] {x : O} (hx0 : x ≠ 0) (J : Ideal O)
    [hJ : J.IsPrime] (hxJ : x ∈ J) [hJ' : (J.map (Ideal.Quotient.mk (Ideal.span {x}))).IsPrime]
    (n : ℕ) (h : (n : ℕ∞) ≤ (J.map (Ideal.Quotient.mk (Ideal.span {x}))).height) :
    ((n + 1 : ℕ) : ℕ∞) ≤ J.height := by
  set I := Ideal.span {x}
  set J' := J.map (Ideal.Quotient.mk I)
  have e1 : J.height = Order.height (⟨J, hJ⟩ : PrimeSpectrum O) :=
    PrimeSpectrum.height_eq_orderHeight ⟨J, hJ⟩
  have e2 : J'.height = Order.height (⟨J', hJ'⟩ : PrimeSpectrum (O ⧸ I)) :=
    PrimeSpectrum.height_eq_orderHeight ⟨J', hJ'⟩
  rw [e2] at h
  obtain ⟨p, hlast, hlen⟩ := Order.exists_series_of_le_height _ h
  let f : PrimeSpectrum (O ⧸ I) → PrimeSpectrum O := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hf : StrictMono f := by
    intro a b hab
    have hab' : a.asIdeal < b.asIdeal := hab
    show (f a).asIdeal < (f b).asIdeal
    simp only [f, PrimeSpectrum.comap_asIdeal]
    refine lt_of_le_of_ne (Ideal.comap_mono hab'.le) (fun heq => hab'.ne ?_)
    exact Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective heq
  let z : PrimeSpectrum O := ⟨⊥, Ideal.isPrime_bot⟩
  have hz : z < (p.map f hf).head := by
    rw [LTSeries.head_map]
    show (⊥ : Ideal O) < Ideal.comap (Ideal.Quotient.mk I) p.head.asIdeal
    refine lt_of_le_of_ne bot_le (fun heq => hx0 ?_)
    have : x ∈ Ideal.comap (Ideal.Quotient.mk I) p.head.asIdeal := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)]
      exact zero_mem _
    rw [← heq] at this
    exact (Submodule.mem_bot O).mp this
  let q := (p.map f hf).cons z hz
  have hqlast : q.last = ⟨J, hJ⟩ := by
    simp only [q, RelSeries.last_cons, LTSeries.last_map, hlast]
    ext1
    show Ideal.comap (Ideal.Quotient.mk I) J' = J
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem J).mpr hxJ)
  have hqlen : q.length = n + 1 := by
    simp [q, hlen]
  rw [e1, ← hqlen]
  exact Order.length_le_height hqlast.le

theorem exists_span_eq_and_le_height_of_spanFinrank_eq_add : ∀ (n : ℕ) (O : Type u) [CommRing O] [IsRegularLocalRing O] (J : Ideal O)
    [IsRegularLocalRing (O ⧸ J)],
    (maximalIdeal O).spanFinrank = (maximalIdeal (O ⧸ J)).spanFinrank + n →
      ∃ g : Fin n → O, J = Ideal.span (Set.range g) ∧ (n : ℕ∞) ≤ J.height := by
  intro n
  induction n with
  | zero =>
    intro O _ _ J _ hn
    refine ⟨Fin.elim0, ?_, by simp⟩
    have := isDomain_of_isRegularLocalRing O
    rw [Set.range_eq_empty, Ideal.span_empty]
    by_contra hne
    obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hy0)
    have h2 := ringKrullDim_le_of_surjective
      (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem J).mpr hyJ))
      (Ideal.Quotient.factor_surjective _)
    have h3 : ringKrullDim (O ⧸ J) + 1 ≤ ringKrullDim O := (add_le_add_left h2 1).trans h1
    rw [ringKrullDim_eq_spanFinrank_maximalIdeal, ringKrullDim_eq_spanFinrank_maximalIdeal, withBot_natCast_add_one, withBot_natCast_le_iff] at h3
    omega
  | succ n ih =>
    intro O _ _ J _ hn
    have := isDomain_of_isRegularLocalRing O
    have hJm : J ≤ maximalIdeal O := IsLocalRing.le_maximalIdeal (ne_top_of_isLocalRing_quotient J)
    obtain ⟨x, hxJ, hx2⟩ : ∃ x ∈ J, x ∉ maximalIdeal O ^ 2 := by
      by_contra hcon
      push Not at hcon
      have := spanFinrank_maximalIdeal_le_of_le_sq J hcon
      omega
    have hx : x ∈ maximalIdeal O := hJm hxJ
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    obtain ⟨hreg, hdrop⟩ := exists_quotient_span_isRegularLocalRing_of_not_mem_sq hx hx2
    have hSpanLe : Ideal.span {x} ≤ J := (Ideal.span_singleton_le_iff_mem J).mpr hxJ
    let e : (O ⧸ Ideal.span {x}) ⧸ J.map (Ideal.Quotient.mk (Ideal.span {x})) ≃+* O ⧸ J :=
      DoubleQuot.quotQuotEquivQuotOfLE hSpanLe
    have : IsRegularLocalRing ((O ⧸ Ideal.span {x}) ⧸ J.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
      IsRegularLocalRing.of_ringEquiv e.symm
    have hdimeq : (maximalIdeal ((O ⧸ Ideal.span {x}) ⧸
        J.map (Ideal.Quotient.mk (Ideal.span {x})))).spanFinrank =
        (maximalIdeal (O ⧸ J)).spanFinrank := by
      have := ringKrullDim_eq_of_ringEquiv e
      rw [ringKrullDim_eq_spanFinrank_maximalIdeal, ringKrullDim_eq_spanFinrank_maximalIdeal] at this
      exact le_antisymm (withBot_natCast_le_iff.mp this.le) (withBot_natCast_le_iff.mp this.ge)
    obtain ⟨g', hg', hht'⟩ := ih (O ⧸ Ideal.span {x}) (J.map (Ideal.Quotient.mk (Ideal.span {x})))
      (by omega)
    choose y hy using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (g' i)
    refine ⟨Matrix.vecCons x y, ?_, ?_⟩
    · rw [Matrix.range_cons, Ideal.span_union]
      have hmap : J.map (Ideal.Quotient.mk (Ideal.span {x})) =
          (Ideal.span (Set.range y)).map (Ideal.Quotient.mk (Ideal.span {x})) := by
        rw [hg', Ideal.map_span, ← Set.range_comp]
        congr 2
        funext i
        exact (hy i).symm
      have := congrArg (Ideal.comap (Ideal.Quotient.mk (Ideal.span {x}))) hmap
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
        Ideal.mk_ker, sup_eq_left.mpr hSpanLe] at this
      rw [this, sup_comm]
    · have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime J).mp (isDomain_of_isRegularLocalRing (O ⧸ J))
      have : (J.map (Ideal.Quotient.mk (Ideal.span {x}))).IsPrime :=
        (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_of_isRegularLocalRing _)
      exact succ_le_height_of_le_height_map_quotient hx0 J hxJ n hht'

end RegularQuotient

end Desingularization.LogResolution.ExistenceOfResolution.ChowGroupRegularSequence
