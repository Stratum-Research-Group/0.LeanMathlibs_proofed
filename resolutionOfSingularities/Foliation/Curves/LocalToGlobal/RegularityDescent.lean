import Mathlib

namespace Foliation.Curves.LocalToGlobal

open IsLocalRing

section Cot

variable {R : Type*} [CommRing R] [IsLocalRing R]

theorem toCotangent_sum {ι : Type*} [Fintype ι] (a : ι → R) (ha : ∀ i, a i ∈ maximalIdeal R)
    (r : ι → R) (hs : ∑ i, r i * a i ∈ maximalIdeal R) :
    ((maximalIdeal R).toCotangent ⟨∑ i, r i * a i, hs⟩ : CotangentSpace R) =
      ∑ i, algebraMap R (ResidueField R) (r i) •
        ((maximalIdeal R).toCotangent ⟨a i, ha i⟩ : CotangentSpace R) := by
  have h1 : (⟨∑ i, r i * a i, hs⟩ : maximalIdeal R) = ∑ i, r i • (⟨a i, ha i⟩ : maximalIdeal R) := by
    apply Subtype.ext
    simp [smul_eq_mul]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, algebraMap_smul]

theorem linearIndependent_cotangent_of_minimal_generators [IsNoetherianRing R] {ι : Type*} [Fintype ι] (a : ι → R)
    (ha : Ideal.span (Set.range a) = maximalIdeal R)
    (hd : Fintype.card ι = (maximalIdeal R).spanFinrank) :
    LinearIndependent (ResidueField R)
      (fun i => ((maximalIdeal R).toCotangent ⟨a i, ha ▸ Ideal.subset_span ⟨i, rfl⟩⟩ :
        CotangentSpace R)) := by
  have ham : ∀ i, a i ∈ maximalIdeal R := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rintro v -
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal R) v
    have hx' : x ∈ Ideal.span (Set.range a) := ha ▸ hx
    obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hx'
    subst hr
    rw [toCotangent_sum a ham r hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [hd, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]

theorem coeff_mem_maximalIdeal_of_sum_mem_sq [IsNoetherianRing R] {ι : Type*} [Fintype ι] (a : ι → R)
    (ha : Ideal.span (Set.range a) = maximalIdeal R)
    (hd : Fintype.card ι = (maximalIdeal R).spanFinrank) (r : ι → R)
    (hr : ∑ i, r i * a i ∈ maximalIdeal R ^ 2) (i : ι) : r i ∈ maximalIdeal R := by
  have ham : ∀ i, a i ∈ maximalIdeal R := fun i => ha ▸ Ideal.subset_span ⟨i, rfl⟩
  have hs : ∑ i, r i * a i ∈ maximalIdeal R :=
    Ideal.pow_le_self two_ne_zero hr
  have h0 : ((maximalIdeal R).toCotangent ⟨∑ i, r i * a i, hs⟩ : CotangentSpace R) = 0 := by
    rw [Ideal.toCotangent_eq_zero]; exact hr
  rw [toCotangent_sum a ham r hs] at h0
  have := (Fintype.linearIndependent_iff.1 (linearIndependent_cotangent_of_minimal_generators a ha hd)) _ h0 i
  rwa [ResidueField.algebraMap_eq, residue_eq_zero_iff] at this

end Cot

section Descent

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem isNoetherianRing_of_faithfullyFlat [Module.FaithfullyFlat A B] [IsNoetherianRing B] :
    IsNoetherianRing A := by
  let f : Ideal A ↪o Ideal B := OrderEmbedding.ofMapLEIff (fun I => I.map (algebraMap A B))
    (fun I J => ⟨fun h => by
      have := Ideal.comap_mono (f := algebraMap A B) h
      rwa [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.comap_map_eq_self_of_faithfullyFlat]
        at this, fun h => Ideal.map_mono h⟩)
  have : WellFoundedGT (Ideal B) := isNoetherian_iff'.1 inferInstance
  exact isNoetherian_iff'.2 (f.strictMono.wellFoundedGT)

variable [IsLocalRing A]

theorem regularity_descends_along_flatLocalMap [Module.Flat A B] [IsRegularLocalRing B]
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) : IsRegularLocalRing A := by
  classical
  have hloc : IsLocalHom (algebraMap A B) :=
    ((local_hom_TFAE (algebraMap A B)).out 1 3).mpr hm.le
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsNoetherianRing A := isNoetherianRing_of_faithfullyFlat (B := B)

  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal A))
  let a : s → A := Subtype.val
  have ha : Ideal.span (Set.range a) = maximalIdeal A := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]; exact hspan
  have hd : Fintype.card s = (maximalIdeal A).spanFinrank := by
    rw [Fintype.card_coe, hcard]
  let a' : s → B := fun i => algebraMap A B (a i)
  have ha' : Ideal.span (Set.range a') = maximalIdeal B := by
    rw [← hm, ← ha, Ideal.map_span, ← Set.range_comp]; rfl
  have ham' : ∀ i, a' i ∈ maximalIdeal B := fun i => ha' ▸ Ideal.subset_span ⟨i, rfl⟩

  have hli : LinearIndependent (ResidueField B)
      (fun i => ((maximalIdeal B).toCotangent ⟨a' i, ham' i⟩ : CotangentSpace B)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose b hb using fun j => residue_surjective (c j)
    have hs : ∑ j, b j * a' j ∈ maximalIdeal B :=
      Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ham' j)
    have h0 : ((maximalIdeal B).toCotangent ⟨∑ j, b j * a' j, hs⟩ : CotangentSpace B) = 0 := by
      rw [toCotangent_sum a' ham' b hs]
      simp_rw [ResidueField.algebraMap_eq, hb]; exact hc
    rw [Ideal.toCotangent_eq_zero] at h0
    have h0' : ∑ j, b j * a' j ∈ maximalIdeal B • Ideal.span (Set.range a') := by
      rw [ha', Ideal.smul_eq_mul, ← pow_two]; exact h0
    obtain ⟨y, hy, hyx⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 h0'
    rw [Finsupp.sum_fintype _ _ (by simp)] at hyx
    have hrel : ∑ j, a j • (b j - y j) = 0 := by
      have e1 : ∑ j, a j • (b j - y j) = ∑ j, b j * a' j - ∑ j, y j • a' j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [a', Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]; ring
      rw [e1, hyx, sub_self]
    obtain ⟨k, α, z, hz, hα⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B)
      (f := a) (x := fun j => b j - y j) hrel
    have hαm : ∀ i j, α i j ∈ maximalIdeal A := fun i j =>
      coeff_mem_maximalIdeal_of_sum_mem_sq a ha hd (fun i => α i j)
        (by rw [show ∑ i, α i j * a i = 0 by simpa [mul_comm] using hα j]; exact zero_mem _) i
    have hbm : b i ∈ maximalIdeal B := by
      have e2 : b i = (b i - y i) + y i := by ring
      rw [e2, show b i - y i = _ from hz i]
      refine add_mem (Ideal.sum_mem _ fun j _ => ?_) (hy i)
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ (hm ▸ Ideal.mem_map_of_mem _ (hαm i j))
    rw [← hb i, residue_eq_zero_iff]; exact hbm

  have hdim : (maximalIdeal B).height ≤ (maximalIdeal A).height := by
    obtain ⟨t, ht, htc⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal A)
    have hspan' : Ideal.span ((t.image (algebraMap A B) : Finset B) : Set B) =
        (Ideal.span (t : Set A)).map (algebraMap A B) := by
      rw [Ideal.map_span, Finset.coe_image]
    have hmin : maximalIdeal B ∈ (Ideal.span ((t.image (algebraMap A B) : Finset B) : Set B)).minimalPrimes := by
      rw [hspan']
      refine ⟨⟨inferInstance, ?_⟩, ?_⟩
      · rw [← hm]; exact Ideal.map_mono ht.1.2
      · rintro Q ⟨hQ, hIQ⟩ -
        have hQc : (Q.comap (algebraMap A B)).IsPrime := Ideal.comap_isPrime _ _
        have h1 : Ideal.span (t : Set A) ≤ Q.comap (algebraMap A B) := Ideal.map_le_iff_le_comap.1 hIQ
        have h2 : Q.comap (algebraMap A B) ≤ maximalIdeal A := le_maximalIdeal hQc.ne_top
        have hc : maximalIdeal A ≤ Q.comap (algebraMap A B) := ht.2 ⟨hQc, h1⟩ h2
        rw [← hm]; exact Ideal.map_le_iff_le_comap.2 hc
    calc (maximalIdeal B).height ≤ (t.image (algebraMap A B)).card :=
          Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
      _ ≤ t.card := by exact_mod_cast Finset.card_image_le
      _ = _ := htc
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h1 : (maximalIdeal A).spanFinrank ≤ Module.finrank (ResidueField B) (CotangentSpace B) := by
    rw [← hd]; exact hli.fintype_card_le_finrank
  rw [← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h1
  have h2 : ((maximalIdeal B).spanFinrank : WithBot ℕ∞) = ringKrullDim B :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  rw [← maximalIdeal_height_eq_ringKrullDim] at h2 ⊢
  calc ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤ ((maximalIdeal B).spanFinrank : WithBot ℕ∞) := by
        exact_mod_cast h1
    _ = ((maximalIdeal B).height : WithBot ℕ∞) := h2
    _ ≤ _ := by exact_mod_cast hdim

end Descent

end Foliation.Curves.LocalToGlobal
