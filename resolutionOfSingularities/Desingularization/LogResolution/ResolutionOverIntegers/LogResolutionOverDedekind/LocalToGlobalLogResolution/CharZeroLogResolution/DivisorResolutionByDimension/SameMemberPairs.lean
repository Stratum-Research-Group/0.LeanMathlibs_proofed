import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.InnerDivisorPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.BoundarySupportTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization

open Classical

namespace SameMemberPairs

theorem isInvertibleIdeal_left_of_mul {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O] (I K : Ideal O) (h : IsInvertibleIdeal O (I * K)) :
    IsInvertibleIdeal O I := by
  obtain ⟨f, hf, hIK⟩ := h
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  have hmem : ∀ i ∈ I, ∀ k ∈ K, i * k ∈ Ideal.span {f} := fun i hi k hk => by
    rw [← hIK]
    exact Ideal.mul_mem_mul hi hk
  have hex : ∃ i ∈ I, ∃ k ∈ K, ∃ c : O, IsUnit c ∧ i * k = f * c := by
    by_contra hcon
    push Not at hcon
    have hle : I * K ≤ maximalIdeal O * Ideal.span {f} := by
      rw [Ideal.mul_le]
      intro i hi k hk
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hmem i hi k hk)
      have hcu : ¬ IsUnit c := fun hu => hcon i hi k hk c hu (by rw [← hc, mul_comm])
      rw [← hc]
      exact Ideal.mul_mem_mul ((mem_maximalIdeal c).2 hcu) (Ideal.mem_span_singleton_self f)
    have hfm : f ∈ maximalIdeal O * Ideal.span {f} := hle (by rw [hIK]; exact Ideal.mem_span_singleton_self f)
    obtain ⟨m, hm, hmf⟩ := Ideal.mem_mul_span_singleton.1 hfm
    have h1 : m = 1 := mul_right_cancel₀ hf0 (by rw [hmf, one_mul])
    exact (mem_maximalIdeal m).1 hm (h1 ▸ isUnit_one)
  obtain ⟨i, hi, k, hk, c, hc, hik⟩ := hex
  have hfc : f * c ≠ 0 := mul_ne_zero hf0 hc.ne_zero
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hik
    exact hfc hik.symm
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hik
    exact hfc hik.symm
  refine ⟨i, mem_nonZeroDivisors_of_ne_zero hi0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 hi)⟩
  intro j hj
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hmem j hj k hk)
  obtain ⟨v, rfl⟩ := hc
  rw [Ideal.mem_span_singleton]
  refine ⟨d * ↑v⁻¹, mul_right_cancel₀ hk0 ?_⟩
  calc j * k = d * f := hd.symm
    _ = d * (f * ↑v * ↑v⁻¹) := by rw [Units.mul_inv_cancel_right]
    _ = d * (i * k * ↑v⁻¹) := by rw [hik]
    _ = i * (d * ↑v⁻¹) * k := by ring

theorem span_le_or_le_of_isInvertibleIdeal_sup {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O] (α β : O)
    (h : IsInvertibleIdeal O (Ideal.span {α} ⊔ Ideal.span {β})) :
    Ideal.span {α} ≤ Ideal.span {β} ∨ Ideal.span {β} ≤ Ideal.span {α} := by
  obtain ⟨g, hg, hs⟩ := h
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have ha : α ∈ Ideal.span {g} := by
    rw [← hs]
    exact (le_sup_left : Ideal.span {α} ≤ _) (Ideal.mem_span_singleton_self α)
  have hb : β ∈ Ideal.span {g} := by
    rw [← hs]
    exact (le_sup_right : Ideal.span {β} ≤ _) (Ideal.mem_span_singleton_self β)
  obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.1 ha
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.1 hb
  have hgm : g ∈ Ideal.span {α} ⊔ Ideal.span {β} := by
    rw [hs]
    exact Ideal.mem_span_singleton_self g
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 hgm
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have h1 : r * a' + s * b' = 1 := by
    refine mul_left_cancel₀ hg0 ?_
    calc g * (r * a' + s * b') = r * (g * a') + s * (g * b') := by ring
      _ = r * α + s * β := by rw [← ha', ← hb']
      _ = g * 1 := by rw [hxy, mul_one]
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with hu | hu
  · right
    obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_right hu
    rw [Ideal.span_singleton_le_span_singleton]
    have h2 : α ∣ g := ⟨↑v⁻¹, by rw [ha', ← hv, Units.mul_inv_cancel_right]⟩
    exact h2.trans ⟨b', hb'⟩
  · left
    obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_right hu
    rw [Ideal.span_singleton_le_span_singleton]
    have h2 : β ∣ g := ⟨↑v⁻¹, by rw [hb', ← hv, Units.mul_inv_cancel_right]⟩
    exact h2.trans ⟨a', ha'⟩

theorem stalkIdeal_sup {Y : Scheme.{u}} (I J : Y.IdealSheafData) (x : Y) :
    stalkIdeal (I ⊔ J) x = stalkIdeal I x ⊔ stalkIdeal J x := by
  rw [InvertibleIdealPullback.stalkIdeal_eq_hironakaStalkIdeal, InvertibleIdealPullback.stalkIdeal_eq_hironakaStalkIdeal, InvertibleIdealPullback.stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_sup]

theorem stalkIdeal_mul {Y : Scheme.{u}} (I J : Y.IdealSheafData) (x : Y) :
    stalkIdeal (I * J) x = stalkIdeal I x * stalkIdeal J x := by
  rw [InvertibleIdealPullback.stalkIdeal_eq_hironakaStalkIdeal, InvertibleIdealPullback.stalkIdeal_eq_hironakaStalkIdeal, InvertibleIdealPullback.stalkIdeal_eq_hironakaStalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mul]

theorem stalkIdeal_prod {Y : Scheme.{u}} {J : Type} (S : Finset J) (P : J → Y.IdealSheafData) (x : Y) :
    stalkIdeal (∏ j ∈ S, P j) x = ∏ j ∈ S, stalkIdeal (P j) x := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top, Scheme.IdealSheafData.one_eq_top]
    exact PrincipalizationInvariant.stalkIdeal_top x
  | insert j0 S h ih => rw [Finset.prod_insert h, Finset.prod_insert h, stalkIdeal_mul, ih]

theorem support_subset_of_stalkIdeal_le {W : Scheme.{u}} (S : W.IdealSheafData) (hS : IsReducedPrimeDivisor S) (I : W.IdealSheafData) (w : W)
    (hw : w ∈ S.support) (hle : stalkIdeal I w ≤ stalkIdeal S w) : (S.support : Set W) ⊆ I.support := by
  obtain ⟨-, hred, hT⟩ := hS
  have hη : IsGenericPoint hT.genericPoint (S.support : Set W) := by
    have := hT.isGenericPoint_genericPoint_closure
    rwa [S.support.isClosed.closure_eq] at this
  have h : hT.genericPoint ⤳ w := hη.specializes hw
  have hmem : hT.genericPoint ∈ I.support := by
    rw [memSupportIffStalkIdealNeTop W I _, stalkIdealGeneralizationEqMap W I _ w h]
    intro htop
    rw [hred, stalk_vanishingIdeal_eq_generalization_prime W S.support _ w hη h] at hle
    have h2 := Ideal.map_le_iff_le_comap.2 hle
    rw [htop] at h2
    exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h2)
  rw [← hη.def]
  exact I.support.isClosed.closure_subset_iff.2 (Set.singleton_subset_iff.2 hmem)

theorem preimage_subset_support_union_of_isReachable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z : Set X) {ι : Type}
    (S : Set X) (i : ι) (s t : BlowupSequenceState X ι) (h : IsReachableByAdmissibleBlowups p Z s t)
    (hs : s.π.base ⁻¹' S ⊆ ((s.M i).support : Set s.W) ∪ supportUnion s.Ex) :
    t.π.base ⁻¹' S ⊆ ((t.M i).support : Set t.W) ∪ supportUnion t.Ex := by
  induction h with
  | refl => exact hs
  | @tail s' t' _ hst ih =>
    obtain ⟨C, f, -, -, -, hπ, hM, Ex', hE, hEx⟩ := hst
    intro w hw
    have hw' : f.base w ∈ s'.π.base ⁻¹' S := by
      have h0 : t'.π.base w ∈ S := hw
      rw [hπ] at h0
      exact h0
    have hC : f.base w ∈ (C.support : Set s'.W) → w ∈ supportUnion t'.Ex := fun hc => by
      rw [MemberTransformProduct.mem_supportUnion, hEx]
      exact ⟨C.comap f, by simp, (BoundarySupportPreimage.mem_support_comap_iff f C w).2 hc⟩
    rcases ih hw' with h1 | h1
    · rcases BoundarySupportPreimage.mem_support_or_map_mem_center_of_isPrincipalTransform (hM i) h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (hC h2)
    · rw [MemberTransformProduct.mem_supportUnion] at h1
      obtain ⟨D, hD, hDw⟩ := h1
      obtain ⟨D', hD', hDD⟩ := BoundarySupportPreimage.exists_related_of_mem_left hE D hD
      rcases BoundarySupportPreimage.mem_support_or_map_mem_center_of_isPrincipalTransform hDD hDw with h2 | h2
      · right
        rw [MemberTransformProduct.mem_supportUnion, hEx]
        exact ⟨D', List.mem_append_left _ hD', h2⟩
      · exact Or.inr (hC h2)

theorem isSimpleNormalCrossingsBoundaryAt_ofFn_append_of_sumElim {W : Scheme.{u}} {ι : Type} (Mm : ι → W.IdealSheafData) {n : ℕ} (B : Fin n → W.IdealSheafData)
    (E : List W.IdealSheafData) (w : W)
    (h : IsSimpleNormalCrossingsBoundaryAt (Sum.elim (Sum.elim Mm B) (fun e : Fin E.length => E.get e)) [] w) : IsSimpleNormalCrossingsBoundaryAt Mm (List.ofFn B ++ E) w := by
  have hlen : (List.ofFn B ++ E).length = n + E.length := by rw [List.length_append, List.length_ofFn]
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := ((ι ⊕ Fin n) ⊕ Fin E.length) ⊕ Fin ([] : List W.IdealSheafData).length)
    (Sum.elim (fun i => some (Sum.inl (Sum.inl (Sum.inl i))))
      (fun m => if hm : m.1 < n then some (Sum.inl (Sum.inl (Sum.inr ⟨m.1, hm⟩)))
          else some (Sum.inl (Sum.inr ⟨m.1 - n, by have := m.2; omega⟩)))) ?_ ?_ ?_ h
  · rintro (i | m) (i' | m') c h1 h2 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2
    · have h3 := h1.trans h2.symm
      simp only [Option.some.injEq, Sum.inl.injEq] at h3
      rw [h3]
    · split_ifs at h2 <;> have h3 := h1.trans h2.symm <;> simp at h3
    · split_ifs at h1 <;> have h3 := h1.trans h2.symm <;> simp at h3
    · split_ifs at h1 h2 <;> have h3 := h1.trans h2.symm <;>
        simp only [Option.some.injEq, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] at h3
      · congr 1
        exact Fin.ext h3
      · congr 1
        apply Fin.ext
        omega
  · rintro (i | m) h1 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1
    · simp at h1
    · split_ifs at h1
  · rintro (i | m) c h1 <;> simp only [Sum.elim_inl, Sum.elim_inr] at h1
    · simp only [Option.some.injEq] at h1
      subst h1
      rfl
    · split_ifs at h1 with a1
      · simp only [Option.some.injEq] at h1
        subst h1
        simp only [Sum.elim_inl, Sum.elim_inr, List.get_eq_getElem]
        rw [List.getElem_append_left (by rw [List.length_ofFn]; exact a1), List.getElem_ofFn]
      · simp only [Option.some.injEq] at h1
        subst h1
        simp only [Sum.elim_inl, Sum.elim_inr, List.get_eq_getElem]
        rw [List.getElem_append_right (by rw [List.length_ofFn]; omega)]
        simp only [List.length_ofFn]

noncomputable def sameMemberPairs {N : ℕ} {ι : Type} (σ : Fin N → ι) : Finset (Fin N × Fin N) :=
  Finset.univ.filter (fun q => q.1 ≠ q.2 ∧ σ q.1 = σ q.2)

noncomputable def prodSupSameMemberPairs {X : Scheme.{u}} {N : ℕ} {ι : Type} (P : Fin N → X.IdealSheafData) (σ : Fin N → ι) : X.IdealSheafData :=
  ∏ q ∈ sameMemberPairs σ, (P q.1 ⊔ P q.2)

theorem mem_sameMemberPairs_iff {N : ℕ} {ι : Type} (σ : Fin N → ι) (a b : Fin N) : (a, b) ∈ sameMemberPairs σ ↔ a ≠ b ∧ σ a = σ b := by
  simp [sameMemberPairs]

theorem support_prodSupSameMemberPairs_subset {X : Scheme.{u}} {N : ℕ} {ι : Type} (P : Fin N → X.IdealSheafData) (σ : Fin N → ι) (T : Set X)
    (h : ∀ a b, a ≠ b → σ a = σ b → ((P a).support : Set X) ∩ (P b).support ⊆ T) : ((prodSupSameMemberPairs P σ).support : Set X) ⊆ T := by
  refine MemberTransformProduct.support_prod_subset _ _ T ?_
  rintro ⟨a, b⟩ hq
  obtain ⟨h1, h2⟩ := (mem_sameMemberPairs_iff σ a b).1 hq
  rw [Scheme.IdealSheafData.support_sup, TopologicalSpace.Closeds.coe_inf]
  exact h a b h1 h2

theorem interior_support_prodSupSameMemberPairs_eq_empty {X : Scheme.{u}} {N : ℕ} {ι : Type} (P : Fin N → X.IdealSheafData) (σ : Fin N → ι)
    (hP : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (P j)) : interior ((prodSupSameMemberPairs P σ).support : Set X) = ∅ := by
  have hD : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (∏ j, P j) := MemberTransformProduct.isLocallyGeneratedByNonZeroDivisor_prod _ _ fun j _ => hP j
  have hint : interior ((∏ j, P j).support : Set X) = ∅ :=
    interior_eq_empty_iff_dense_compl.2 (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hD)
  refine Set.subset_eq_empty (interior_mono (support_prodSupSameMemberPairs_subset P σ _ fun a b _ _ => ?_)) hint
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem P (Finset.mem_univ a)
  have hle : ∏ j, P j ≤ P a := hc ▸ MemberTransformProduct.mul_le_left _ _
  exact Set.inter_subset_left.trans (Scheme.IdealSheafData.support_antitone hle)

theorem isInvertibleIdeal_stalkIdeal_sup_of_isInvertibleAt {W X : Scheme.{u}} (π : W ⟶ X) {N : ℕ} {ι : Type} (P : Fin N → X.IdealSheafData) (σ : Fin N → ι) (w : W)
    [IsDomain (W.presheaf.stalk w)] (h : IsInvertibleAt ((prodSupSameMemberPairs P σ).comap π) w) (a b : Fin N) (hab : a ≠ b) (hσ : σ a = σ b) :
    IsInvertibleIdeal (W.presheaf.stalk w) (stalkIdeal ((P a).comap π) w ⊔ stalkIdeal ((P b).comap π) w) := by
  unfold IsInvertibleAt at h
  rw [InvertibleIdealPullback.stalkIdeal_comap, prodSupSameMemberPairs, stalkIdeal_prod, ← Finset.mul_prod_erase _ _ ((mem_sameMemberPairs_iff σ a b).2 ⟨hab, hσ⟩), Ideal.map_mul] at h
  have h1 := isInvertibleIdeal_left_of_mul _ _ h
  rw [stalkIdeal_sup, Ideal.map_sup, ← InvertibleIdealPullback.stalkIdeal_comap, ← InvertibleIdealPullback.stalkIdeal_comap] at h1
  exact h1

theorem support_strictTransformReduced_subset {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) :
    ((strictTransformReduced π Z P).support : Set W) ⊆ π.base ⁻¹' (P.support : Set X) := by
  unfold strictTransformReduced
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact closure_minimal (Set.preimage_mono Set.sdiff_subset) (P.support.isClosed.preimage π.continuous)

theorem comap_le_strictTransformReduced {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (P : X.IdealSheafData) : P.comap π ≤ strictTransformReduced π Z P := by
  unfold strictTransformReduced
  rw [← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
  intro w hw
  refine (BoundarySupportPreimage.mem_support_comap_iff π P w).2 ?_
  exact closure_minimal (Set.preimage_mono Set.sdiff_subset) (P.support.isClosed.preimage π.continuous) hw

theorem not_stalkIdeal_comap_le_of_mem_support {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (Pa Pb : X.IdealSheafData) (hSa : IsReducedPrimeDivisor (strictTransformReduced π Z Pa))
    (hna : ¬ ((strictTransformReduced π Z Pa).support : Set W) ⊆ π.base ⁻¹' Z) (hZ : (Pa.support : Set X) ∩ Pb.support ⊆ Z) (w : W)
    (hw : w ∈ (strictTransformReduced π Z Pa).support) : ¬ stalkIdeal (Pb.comap π) w ≤ stalkIdeal (Pa.comap π) w := by
  intro hle
  have h1 := support_subset_of_stalkIdeal_le _ hSa (Pb.comap π) w hw (hle.trans (PrincipalizationInvariant.stalkIdeal_mono (comap_le_strictTransformReduced π Z Pa) w))
  refine hna fun y hy => hZ ⟨support_strictTransformReduced_subset π Z Pa hy, ?_⟩
  exact (BoundarySupportPreimage.mem_support_comap_iff π Pb y).1 (h1 hy)

theorem strictTransformReduced_sup_eq_top {W X : Scheme.{u}} (π : W ⟶ X) (Z : Set X) (Pa Pb : X.IdealSheafData)
    (hdom : ∀ w : W, IsDomain (W.presheaf.stalk w)) (ha : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor Pa)
    (hb : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor Pb) (hSa : IsReducedPrimeDivisor (strictTransformReduced π Z Pa)) (hSb : IsReducedPrimeDivisor (strictTransformReduced π Z Pb))
    (hna : ¬ ((strictTransformReduced π Z Pa).support : Set W) ⊆ π.base ⁻¹' Z) (hnb : ¬ ((strictTransformReduced π Z Pb).support : Set W) ⊆ π.base ⁻¹' Z)
    (hZ : (Pa.support : Set X) ∩ Pb.support ⊆ Z)
    (hinv : ∀ w, IsInvertibleIdeal (W.presheaf.stalk w) (stalkIdeal (Pa.comap π) w ⊔ stalkIdeal (Pb.comap π) w)) :
    strictTransformReduced π Z Pa ⊔ strictTransformReduced π Z Pb = ⊤ := by
  refine PrincipalTransformUniqueness.ext_of_stalkIdeal_eq fun w => ?_
  rw [stalkIdeal_sup, PrincipalizationInvariant.stalkIdeal_top]
  by_cases h1 : stalkIdeal (strictTransformReduced π Z Pa) w = ⊤
  · rw [h1, top_sup_eq]
  by_cases h2 : stalkIdeal (strictTransformReduced π Z Pb) w = ⊤
  · rw [h2, sup_top_eq]
  exfalso
  have hwa : w ∈ (strictTransformReduced π Z Pa).support := (memSupportIffStalkIdealNeTop W _ w).2 h1
  have hwb : w ∈ (strictTransformReduced π Z Pb).support := (memSupportIffStalkIdealNeTop W _ w).2 h2
  have := hdom w
  obtain ⟨α, -, hα⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span ha (π.base w)
  obtain ⟨β, -, hβ⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span hb (π.base w)
  have hα' : stalkIdeal (Pa.comap π) w = Ideal.span {(π.stalkMap w).hom α} := by
    rw [InvertibleIdealPullback.stalkIdeal_comap, hα, Ideal.map_span, Set.image_singleton]
  have hβ' : stalkIdeal (Pb.comap π) w = Ideal.span {(π.stalkMap w).hom β} := by
    rw [InvertibleIdealPullback.stalkIdeal_comap, hβ, Ideal.map_span, Set.image_singleton]
  have h3 := hinv w
  rw [hα', hβ'] at h3
  rcases span_le_or_le_of_isInvertibleIdeal_sup _ _ h3 with h4 | h4
  · exact not_stalkIdeal_comap_le_of_mem_support π Z Pb Pa hSb hnb (by rwa [Set.inter_comm]) w hwb (by rw [hα', hβ']; exact h4)
  · exact not_stalkIdeal_comap_le_of_mem_support π Z Pa Pb hSa hna hZ w hwa (by rw [hα', hβ']; exact h4)

end SameMemberPairs

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
