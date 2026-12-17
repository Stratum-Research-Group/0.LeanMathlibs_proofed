import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization
open IsLocalRing

theorem exists_subset_image_eq_ncard_eq {α β : Type*} (f : α → β) (T : Set α) (U : Set β) (hU : U ⊆ f '' T) :
    ∃ G ⊆ T, f '' G = U ∧ G.ncard = U.ncard := by
  have : U ⊆ Set.range (f ∘ (Subtype.val : T → α)) := by
    rw [Set.range_comp, Subtype.range_coe]; exact hU
  obtain ⟨s, hs, hinj⟩ := Set.exists_image_eq_injOn_of_subset_range this
  refine ⟨Subtype.val '' s, Subtype.coe_image_subset _ _, ?_, ?_⟩
  · rw [← Set.image_comp]; exact hs
  · rw [Set.ncard_image_of_injective _ Subtype.val_injective, ← hs, hinj.ncard_image]

theorem exists_subset_span_eq_ncard_le_spanFinrank {S : Type*} [CommRing S] [IsLocalRing S] (T : Set S) (hT : T.Finite) :
    ∃ U ⊆ T, Ideal.span U = Ideal.span T ∧ U.ncard ≤ (Ideal.span T).spanFinrank := by
  classical
  set J : Ideal S := Ideal.span T with hJ
  have hfg : J.FG := ⟨hT.toFinset, by simp [J]⟩
  have : Module.Finite S J := Module.Finite.iff_fg.mpr hfg
  let π := TensorProduct.mk S (ResidueField S) J 1
  let T0 : Set J := Subtype.val ⁻¹' T
  have hT0' : Subtype.val '' T0 = T := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, Ideal.subset_span hx⟩, hx, rfl⟩
  have hT0 : Submodule.span S T0 = ⊤ := by
    apply Submodule.map_injective_of_injective J.injective_subtype
    rw [Submodule.map_span, Submodule.map_subtype_top]
    simp only [Submodule.coe_subtype]
    rw [hT0']
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' (ResidueField S) (fun x : T0 => π x)
  have : Finite κ := hli.finite
  have htop : Submodule.span (ResidueField S) (Set.range (fun x : T0 => π x)) = ⊤ := by
    rw [← Submodule.restrictScalars_eq_top_iff S, Submodule.restrictScalars_span _ _
      (by exact residue_surjective), ← Set.image_eq_range (fun x : J => π x) T0, ← Submodule.map_span]
    exact (map_tensorProduct_mk_eq_top).mpr hT0
  let g : κ → J := fun j => (a j : J)
  have hg : Submodule.span S (Set.range g) = ⊤ := by
    rw [← map_tensorProduct_mk_eq_top (R := S), Submodule.map_span, ← Set.range_comp,
      ← Submodule.restrictScalars_span S (ResidueField S) (by exact residue_surjective),
      Submodule.restrictScalars_eq_top_iff]
    rw [htop] at hsp
    exact hsp
  refine ⟨Set.range (fun j => ((g j : J) : S)), ?_, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩; exact (a j).2
  · have := congrArg (Submodule.map J.subtype) hg
    rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this
  · have h1 : (Set.range (fun j => ((g j : J) : S))).ncard ≤ Nat.card κ := by
      rw [← Set.image_univ, ← Set.ncard_univ]
      exact Set.ncard_image_le Set.finite_univ
    have : Fintype κ := Fintype.ofFinite κ
    have h2 := hli.fintype_card_le_finrank
    rw [Module.finrank_eq_spanFinrank_of_free,
      TensorProduct.spanFinrank_top_eq_of_residueField J hfg] at h2
    rw [Nat.card_eq_fintype_card] at h1
    exact h1.trans h2

theorem eq_span_of_map_le_span_of_faithfullyFlat {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]
    (I : Ideal R) (G : Set R) (hG : G ⊆ I)
    (h : I.map (algebraMap R A) ≤ Ideal.span (algebraMap R A '' G)) : I = Ideal.span G := by
  refine le_antisymm ?_ (Ideal.span_le.mpr hG)
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := A) (Ideal.span G), Ideal.map_span]
  exact Ideal.map_le_iff_le_comap.mp h

theorem spanFinrank_le_spanFinrank_map {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [IsLocalRing A]
    [Module.FaithfullyFlat R A] (I : Ideal R) (hI : I.FG) :
    I.spanFinrank ≤ (I.map (algebraMap R A)).spanFinrank := by
  classical
  obtain ⟨s, hs⟩ := hI
  have hT : ((s : Set R)).Finite := s.finite_toSet
  obtain ⟨U, hU, hspan, hcard⟩ := exists_subset_span_eq_ncard_le_spanFinrank (algebraMap R A '' (s : Set R)) (hT.image _)
  obtain ⟨G, hGT, hGU, hGc⟩ := exists_subset_image_eq_ncard_eq (algebraMap R A) (s : Set R) U hU
  have hGI : G ⊆ I := fun x hx => hs ▸ Ideal.subset_span (hGT hx)
  have hmap : I.map (algebraMap R A) = Ideal.span (algebraMap R A '' (s : Set R)) := by
    rw [← hs, Ideal.map_span]
  have hIG := eq_span_of_map_le_span_of_faithfullyFlat (A := A) I G hGI (by rw [hmap, ← hspan, hGU])
  rw [hIG]
  refine (Submodule.spanFinrank_span_le_ncard_of_finite (hT.subset hGT)).trans ?_
  rw [hGc, ← hIG, hmap]; exact hcard

theorem faithfullyFlat_localization_of_comap_eq_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] {A : Type*} [CommRing A] [Algebra R A]
    [Module.Flat R A] (P : Ideal A) [P.IsPrime]
    (h : P.comap (algebraMap R A) = maximalIdeal R) :
    Module.FaithfullyFlat R (Localization.AtPrime P) := by
  have : Module.Flat A (Localization.AtPrime P) := IsLocalization.flat _ P.primeCompl
  have : Module.Flat R (Localization.AtPrime P) := Module.Flat.trans R A _
  have : IsLocalHom (algebraMap R (Localization.AtPrime P)) := by
    refine ⟨fun x hx => ?_⟩
    by_contra hn
    have hm : x ∈ maximalIdeal R := hn
    rw [← h, Ideal.mem_comap] at hm
    have h2 : algebraMap A (Localization.AtPrime P) (algebraMap R A x) ∈ maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ P _).mpr hm
    rw [← IsScalarTower.algebraMap_apply] at h2
    exact h2 hx
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization
