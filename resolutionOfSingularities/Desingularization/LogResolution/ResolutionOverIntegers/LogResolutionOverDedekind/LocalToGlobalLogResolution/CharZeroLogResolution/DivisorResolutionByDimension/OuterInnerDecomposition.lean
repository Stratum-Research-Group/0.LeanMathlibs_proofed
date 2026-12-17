import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization

namespace StalkIdealPrimeDecomposition

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal

theorem isSncIdealFamily_eq_top_or_span_prime {O : Type u} [CommRing O] [IsLocalRing O] {J : Type} (H : J → Ideal O) (hs : IsSncIdealFamily O ⊤ H) :
    (∀ j, H j = ⊤ ∨ ∃ w, Prime w ∧ H j = Ideal.span {w}) ∧ ∀ j j', H j = H j' → H j ≠ ⊤ → j = j' := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := hs
  have := hreg
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => by
    rw [← hz.1]; exact Ideal.subset_span ⟨k, rfl⟩
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.mp hP.symm
    have h4 : IsUnit (z k ^ b k) :=
      isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (mem_maximalIdeal _).mp (hzm k) ((isUnit_pow_iff hk).mp h4)
  have hval : ∀ j k, a j k ≠ 0 → H j = Ideal.span {z k} := by
    intro j k hk
    rw [hH j, Finset.prod_eq_single k]
    · have : a j k = 1 := le_antisymm (h1 _ _ (hb _)) (Nat.one_le_iff_ne_zero.mpr hk)
      rw [this, pow_one]
    · intro k' _ hk'
      have : a j k' = 0 := by
        by_contra hne
        exact hk' (h2 _ _ _ (hb _) (hb _) hne hk)
      rw [this, pow_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htop : ∀ j, (∀ k, a j k = 0) → H j = ⊤ := by
    intro j hj
    rw [hH j]
    simp [hj]
  have hex : ∀ j, H j ≠ ⊤ → ∃ k, a j k ≠ 0 := by
    intro j hj
    by_contra hc
    exact hj (htop j fun k => by_contra fun hk => hc ⟨k, hk⟩)
  refine ⟨fun j => ?_, fun j j' hjj hj => ?_⟩
  · by_cases hj : H j = ⊤
    · exact Or.inl hj
    · obtain ⟨k, hk⟩ := hex j hj
      exact Or.inr ⟨z k, GlobalToLocalStrictNormalCrossings.prime_of_isRegularParameterSystem z hz k, hval j k hk⟩
  · obtain ⟨k, hk⟩ := hex j hj
    obtain ⟨k', hk'⟩ := hex j' (hjj ▸ hj)
    have he : Ideal.span {z k} = Ideal.span {z k'} := by rw [← hval j k hk, ← hval j' k' hk', hjj]
    have hkk : k = k' := by
      by_contra hne
      obtain ⟨c, hc⟩ : z k ∣ z k' := Ideal.span_singleton_le_span_singleton.1 he.ge
      have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem z hz
      have hsum : ∑ i, ((if i = k' then (1 : O) else 0) - (if i = k then c else 0)) * z i = 0 := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
        rw [hc, mul_comm, sub_self]
      have h5 := hI.2 (fun i => (if i = k' then (1 : O) else 0) - (if i = k then c else 0))
        (by rw [hsum]; exact zero_mem _) k'
      rw [if_pos rfl, if_neg (fun h => hne h.symm), sub_zero] at h5
      exact (mem_maximalIdeal _).mp h5 isUnit_one
    subst hkk
    exact h3 j j' k (hb k) hk hk'

theorem prod_dvd_of_prime_dvd {O : Type u} [CommRing O] [IsDomain O] {J : Type} (f : J → O) (S : Finset J)
    (hpr : ∀ j ∈ S, IsUnit (f j) ∨ Prime (f j))
    (hinj : ∀ j ∈ S, ∀ j' ∈ S, Associated (f j) (f j') → ¬ IsUnit (f j) → j = j') (a : O) (ha : ∀ j ∈ S, f j ∣ a) :
    ∏ j ∈ S, f j ∣ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j0 S hj0 ih =>
    rw [Finset.prod_insert hj0]
    obtain ⟨c, hc⟩ := ih (fun j hj => hpr j (Finset.mem_insert_of_mem hj))
      (fun j hj j' hj' => hinj j (Finset.mem_insert_of_mem hj) j' (Finset.mem_insert_of_mem hj'))
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    rcases hpr j0 (Finset.mem_insert_self _ _) with hu | hp
    · exact (hu.mul_left_dvd).2 ⟨c, hc⟩
    · have h0 : f j0 ∣ (∏ j ∈ S, f j) * c := hc ▸ ha j0 (Finset.mem_insert_self _ _)
      rcases hp.dvd_or_dvd h0 with h | h
      · exfalso
        obtain ⟨j, hj, hjd⟩ := (hp.dvd_finsetProd_iff f).1 h
        have hnu : ¬ IsUnit (f j) := fun hu => hp.not_isUnit (isUnit_of_dvd_unit hjd hu)
        have hpj := (hpr j (Finset.mem_insert_of_mem hj)).resolve_left hnu
        have h6 := hinj j0 (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          ((hp.dvd_prime_iff_associated hpj).1 hjd) hp.not_isUnit
        exact hj0 (h6 ▸ hj)
      · obtain ⟨e, he⟩ := h
        exact ⟨e, by rw [hc, he]; ring⟩

theorem eq_span_prime_of_span_le {O : Type u} [CommRing O] [IsDomain O] {w f : O} (hw : Prime w) {I : Ideal O}
    (hI : I = Ideal.span {f})
    (hle : Ideal.span {w} ≤ I) (hne : I ≠ ⊤) : I = Ideal.span {w} := by
  subst hI
  obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.1 hle
  have hf : ¬ IsUnit f := fun h => hne (Ideal.span_singleton_eq_top.2 h)
  have hcu : IsUnit c := (hw.irreducible.isUnit_or_isUnit hc).resolve_left hf
  obtain ⟨v, rfl⟩ := hcu
  exact Ideal.span_singleton_eq_span_singleton.2 ⟨v, hc.symm⟩

theorem stalkIdeal_mono {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A ≤ B) (x : Y) :
    stalkIdeal A x ≤ stalkIdeal B x :=
  iSup₂_mono fun U _ => Ideal.map_mono (h U)

theorem le_of_stalkIdeal_le {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : ∀ x, stalkIdeal A x ≤ stalkIdeal B x) :
    A ≤ B := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [U.2.ideal_le_iff]
  intro x hx
  rw [← InvertibleIdealPullback.stalkIdeal_eq_map_germ A x U hx, ← InvertibleIdealPullback.stalkIdeal_eq_map_germ B x U hx]
  exact h x

theorem stalkIdeal_prod {Y : Scheme.{u}} {J : Type} (S : Finset J) (P : J → Y.IdealSheafData) (x : Y) :
    stalkIdeal (∏ j ∈ S, P j) x = ∏ j ∈ S, stalkIdeal (P j) x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    exact SncLocusOpen.stalkIdeal_top x
  | insert j0 S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, InvertibleStalkIdeal.stalkIdeal_mul, ih]

theorem isLocallyGeneratedByNonZeroDivisor_prod {Y : Scheme.{u}} {J : Type} (S : Finset J) (P : J → Y.IdealSheafData)
    (h : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (P j)) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ j ∈ S, P j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_top
  | insert j0 S h0 ih =>
    rw [Finset.prod_insert h0]
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_mul (h j0) ih

theorem isPrime_stalkVanishingIdeal {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (hT : IsIrreducible (T : Set X)) (x : X)
    (hx : x ∈ T) :
    (stalkVanishingIdeal T x).IsPrime := by
  have hη : IsGenericPoint hT.genericPoint (T : Set X) := by
    have := hT.isGenericPoint_genericPoint_closure
    rwa [T.isClosed.closure_eq] at this
  have h : hT.genericPoint ⤳ x := hη.specializes hx
  rw [show stalkVanishingIdeal T x = generalizationPrime h from stalk_vanishingIdeal_eq_generalization_prime X T _ x hη h]
  exact Ideal.comap_isPrime _ _

theorem le_prod_vanishingIdeal {X : Scheme.{u}} (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x)) {J : Type}
    (V : J → TopologicalSpace.Closeds X)
    (hirr : ∀ j, IsIrreducible (V j : Set X)) (hinc : ∀ j j', (V j : Set X) ⊆ V j' → j = j')
    (hc : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal (V j))) (S : Finset J)
    (A : X.IdealSheafData)
    (hA : ∀ j ∈ S, A ≤ Scheme.IdealSheafData.vanishingIdeal (V j)) :
    A ≤ ∏ j ∈ S, Scheme.IdealSheafData.vanishingIdeal (V j) := by
  refine le_of_stalkIdeal_le fun x => ?_
  have := hdom x
  rw [stalkIdeal_prod]
  have hf := fun j => PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span (hc j) x
  choose f hfn hfe using hf
  rw [Finset.prod_congr rfl (fun j _ => hfe j), Ideal.prod_span_singleton]
  intro a ha
  rw [Ideal.mem_span_singleton]
  have hmem : ∀ j, ¬ IsUnit (f j) → x ∈ V j := by
    intro j hj
    by_contra hx
    have h1 := stalkVanishingIdeal_eq_top_of_not_mem (V j) x hx
    rw [show stalkVanishingIdeal (V j) x = Ideal.span {f j} from hfe j] at h1
    exact hj (Ideal.span_singleton_eq_top.1 h1)
  refine prod_dvd_of_prime_dvd f S (fun j _ => ?_) (fun j _ j' _ has hj => ?_) a (fun j hj => ?_)
  · by_cases hu : IsUnit (f j)
    · exact Or.inl hu
    · right
      have h1 := isPrime_stalkVanishingIdeal (V j) (hirr j) x (hmem j hu)
      rw [show stalkVanishingIdeal (V j) x = Ideal.span {f j} from hfe j] at h1
      exact (Ideal.span_singleton_prime (nonZeroDivisors.ne_zero (hfn j))).1 h1
  · refine hinc j j' (subset_of_stalkVanishingIdeal_le (V j) (V j') (hirr j) x (hmem j hj) ?_)
    show stalkIdeal _ x ≤ stalkIdeal _ x
    rw [hfe j, hfe j', Ideal.span_singleton_eq_span_singleton.2 has]
  · rw [← Ideal.mem_span_singleton, ← hfe j]
    exact stalkIdeal_mono (hA j hj) x ha

theorem stalkIdeal_of_isSimpleNormalCrossingsBoundaryAt {X : Scheme.{u}} {ι : Type} (B : ι → X.IdealSheafData) (x : X) (hx : IsSimpleNormalCrossingsBoundaryAt B [] x) :
    (∀ i, stalkIdeal (B i) x = ⊤ ∨ ∃ w, Prime w ∧ stalkIdeal (B i) x = Ideal.span {w}) ∧
      ∀ i i', stalkIdeal (B i) x = stalkIdeal (B i') x → stalkIdeal (B i) x ≠ ⊤ → i = i' := by
  unfold IsSimpleNormalCrossingsBoundaryAt IsSncAt at hx
  rw [SncLocusOpen.stalkIdeal_top] at hx
  obtain ⟨h1, h2⟩ := isSncIdealFamily_eq_top_or_span_prime _ hx
  exact ⟨fun i => h1 (Sum.inl i), fun i i' h h' => Sum.inl_injective (h2 (Sum.inl i) (Sum.inl i') h h')⟩

theorem stalkVanishingIdeal_eq_stalkIdeal_and_prime {X : Scheme.{u}} {ι : Type} (B : ι → X.IdealSheafData) (x : X) (hx : IsSimpleNormalCrossingsBoundaryAt B [] x)
    [IsDomain (X.presheaf.stalk x)]
    (i : ι) (T : TopologicalSpace.Closeds X) (hT : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal T))
    (hxT : x ∈ T) (hle : B i ≤ Scheme.IdealSheafData.vanishingIdeal T) :
    stalkVanishingIdeal T x = stalkIdeal (B i) x ∧ ∃ w, Prime w ∧ stalkIdeal (B i) x = Ideal.span {w} := by
  have hne : stalkVanishingIdeal T x ≠ ⊤ := by
    refine (memSupportIffStalkIdealNeTop X _ x).1 ?_
    show x ∈ ((Scheme.IdealSheafData.vanishingIdeal T).support : Set X)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hxT
  have hle' : stalkIdeal (B i) x ≤ stalkVanishingIdeal T x := stalkIdeal_mono hle x
  rcases (stalkIdeal_of_isSimpleNormalCrossingsBoundaryAt B x hx).1 i with h | ⟨w, hw, h⟩
  · exact absurd (top_le_iff.1 (h ▸ hle')) hne
  · obtain ⟨f, -, hf⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hT x
    exact ⟨(eq_span_prime_of_span_le hw hf (h ▸ hle') hne).trans h.symm, w, hw, h⟩

end StalkIdealPrimeDecomposition

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkIdealPrimeDecomposition Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.StalkVanishingIdeal in
theorem outerInnerDecomposition : OuterInnerDecomposition.{u} := by
  classical
  intro k _ _ X p _ _ _ ι _ B hB
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := {}
  have hdom : ∀ x : X, IsDomain (X.presheaf.stalk x) := fun x => Desingularization.LogResolution.CharZeroEmbeddedResolution.smooth_isDomain_stalk p inferInstance x
  have hex := fun i => existsIrreducibleComponentList X ((B i).support : Set X) (B i).support.isClosed
  choose q V hV using hex
  let T : Type := {s : Σ i, Fin (q i) // ¬ ((V s.1 s.2 : Set X) ⊆ nonSimpleNormalCrossingsLocus B [])}
  have hTle : ∀ s : T, B s.1.1 ≤ Scheme.IdealSheafData.vanishingIdeal (V s.1.1 s.1.2) := fun s => by
    rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    intro y hy
    have h1 : y ∈ ((B s.1.1).support : Set X) := by
      rw [← (hV s.1.1).2.1]
      exact Set.mem_iUnion.2 ⟨s.1.2, hy⟩
    exact h1
  have hTc : ∀ s : T, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal (V s.1.1 s.1.2)) :=
    fun s => isEffectiveCartierOfIrreducibleComponent k X p (B s.1.1) (hB _) (q _) (V _) (hV _) _
  have hTinc : ∀ s t : T, (V s.1.1 s.1.2 : Set X) ⊆ V t.1.1 t.1.2 → s = t := by
    rintro ⟨⟨i, j⟩, hs⟩ ⟨⟨i', j'⟩, ht⟩ hst
    obtain ⟨x, hxV, hxZ⟩ := Set.not_subset.1 hs
    have hx : IsSimpleNormalCrossingsBoundaryAt B [] x := not_not.1 hxZ
    have := hdom x
    have h1 := stalkVanishingIdeal_eq_stalkIdeal_and_prime B x hx i (V i j) (hTc ⟨⟨i, j⟩, hs⟩) hxV (hTle ⟨⟨i, j⟩, hs⟩)
    have h2 := stalkVanishingIdeal_eq_stalkIdeal_and_prime B x hx i' (V i j) (hTc ⟨⟨i, j⟩, hs⟩) hxV
      ((hTle ⟨⟨i', j'⟩, ht⟩).trans (Scheme.IdealSheafData.vanishingIdeal_antimono hst))
    have hii : i = i' := (stalkIdeal_of_isSimpleNormalCrossingsBoundaryAt B x hx).2 i i' (h1.1.symm.trans h2.1) (by
      obtain ⟨w, hw, e⟩ := h1.2
      rw [e]
      exact fun h => hw.not_isUnit (Ideal.span_singleton_eq_top.1 h))
    subst hii
    have hjj : j = j' := (hV i).2.2 j j' hst
    subst hjj
    rfl
  let e : T ≃ Fin (Nat.card T) := Finite.equivFin T
  let W : Fin (Nat.card T) → TopologicalSpace.Closeds X := fun n => V (e.symm n).1.1 (e.symm n).1.2
  have hWinc : ∀ n m, (W n : Set X) ⊆ W m → n = m := fun n m h => e.symm.injective (hTinc _ _ h)
  have hWirr : ∀ n, IsIrreducible (W n : Set X) := fun n => (hV _).1 _
  have hWc : ∀ n, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal (W n)) := fun n => hTc _
  have hsupp : ∀ n, ((Scheme.IdealSheafData.vanishingIdeal (W n)).support : Set X) = W n := fun n =>
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hdiv : ∀ i, ∃ R : X.IdealSheafData, B i =
      (∏ n ∈ Finset.univ.filter (fun n => (e.symm n).1.1 = i), Scheme.IdealSheafData.vanishingIdeal (W n)) * R :=
    fun i =>
    exists_eq_mul_of_le_effectiveCartier X (B i) _ (isLocallyGeneratedByNonZeroDivisor_prod _ _ hWc) (le_prod_vanishingIdeal hdom W hWirr hWinc hWc _ (B i) (fun n hn => by
      have h1 := hTle (e.symm n)
      have hi := (Finset.mem_filter.1 hn).2
      calc B i = B (e.symm n).1.1 := by rw [hi]
        _ ≤ _ := h1))
  choose R hR using hdiv
  refine ⟨Nat.card T, fun n => Scheme.IdealSheafData.vanishingIdeal (W n), fun n => (e.symm n).1.1, R,
    fun n => ⟨hWc n, ?_, ?_⟩, ?_, ?_, ?_, ?_, hR⟩
  · exact congrArg Scheme.IdealSheafData.vanishingIdeal (TopologicalSpace.Closeds.ext (hsupp n)).symm
  · show IsIrreducible ((Scheme.IdealSheafData.vanishingIdeal (W n)).support : Set X)
    rw [hsupp n]
    exact hWirr n
  · intro n m h
    have h' : Scheme.IdealSheafData.vanishingIdeal (W n) = Scheme.IdealSheafData.vanishingIdeal (W m) := h
    apply hWinc
    rw [← hsupp n, ← hsupp m, h']
  · exact fun n h => (e.symm n).2 ((hsupp n).symm.subset.trans h)
  · intro i
    have h := hB i
    rw [hR i] at h
    exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul h
  · intro i x hxR
    by_contra hxZ
    have hx : IsSimpleNormalCrossingsBoundaryAt B [] x := not_not.1 hxZ
    have := hdom x
    refine (memSupportIffStalkIdealNeTop X (R i) x).1 hxR ?_
    have hst : stalkIdeal (B i) x =
        (∏ n ∈ Finset.univ.filter (fun n => (e.symm n).1.1 = i), stalkVanishingIdeal (W n) x) * stalkIdeal (R i) x := by
      conv_lhs => rw [hR i]
      rw [InvertibleStalkIdeal.stalkIdeal_mul, stalkIdeal_prod]
    by_cases hxB : x ∈ (B i).support
    · have hxB' : x ∈ ⋃ j, (V i j : Set X) := by
        rw [(hV i).2.1]
        exact hxB
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hxB'
      let s : T := ⟨⟨i, j⟩, fun h => hxZ (h hj)⟩
      have hn : e s ∈ Finset.univ.filter (fun n => (e.symm n).1.1 = i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, congrArg (fun t : T => t.1.1) (e.symm_apply_apply s)⟩
      obtain ⟨h1, w, hw, h2⟩ := stalkVanishingIdeal_eq_stalkIdeal_and_prime B x hx i (V i j) (hTc s) hj (hTle s)
      have h3 : stalkVanishingIdeal (W (e s)) x = Ideal.span {w} := by
        have h4 : ∀ t : T, t = s → V t.1.1 t.1.2 = V i j := by
          rintro _ rfl
          rfl
        have h5 : W (e s) = V i j := h4 _ (e.symm_apply_apply s)
        rw [h5, h1, h2]
      rw [← Finset.mul_prod_erase _ _ hn, h3, h2, mul_assoc] at hst
      have h6 := PrincipalTransformUniqueness.eq_of_span_singleton_mul_eq (mem_nonZeroDivisors_of_ne_zero hw.ne_zero) ((mul_one _).trans hst)
      rw [eq_top_iff, ← Ideal.one_eq_top, h6]
      exact Ideal.mul_le_right
    · have h1 : stalkIdeal (B i) x = ⊤ := by_contra fun h => hxB ((memSupportIffStalkIdealNeTop X (B i) x).2 h)
      rw [h1] at hst
      rw [eq_top_iff, hst]
      exact Ideal.mul_le_right

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
