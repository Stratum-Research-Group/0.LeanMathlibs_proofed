import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FiniteEtaleDescent
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift

open MvPolynomial

theorem exists_finset_mem_closure_image_union {α B : Type*} [Ring B] (f : α → B) (V : Set B) (x : B) (hx : x ∈ Subring.closure (Set.range f ∪ V)) :
    ∃ F : Finset α, x ∈ Subring.closure (f '' (F : Set α) ∪ V) := by
  classical
  have mono : ∀ {F G : Finset α}, F ⊆ G → Subring.closure (f '' (F : Set α) ∪ V) ≤ Subring.closure (f '' (G : Set α) ∪ V) :=
    fun h => Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono (Finset.coe_subset.mpr h)))
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | hv
    · exact ⟨{a}, Subring.subset_closure (Or.inl ⟨a, by simp, rfl⟩)⟩
    · exact ⟨∅, Subring.subset_closure (Or.inr hv)⟩
  | zero => exact ⟨∅, zero_mem _⟩
  | one => exact ⟨∅, one_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    exact ⟨F ∪ G, add_mem (mono Finset.subset_union_left hF) (mono Finset.subset_union_right hG)⟩
  | neg x _ hx =>
    obtain ⟨F, hF⟩ := hx
    exact ⟨F, neg_mem hF⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F, hF⟩ := hx
    obtain ⟨G, hG⟩ := hy
    exact ⟨F ∪ G, mul_mem (mono Finset.subset_union_left hF) (mono Finset.subset_union_right hG)⟩

section
variable {A Bc : Type u} {σ : Type} [CommRing A] [CommRing Bc]

noncomputable def generatedSubring (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) (U : Set A) : Subring Bc :=
  Subring.closure ((fun a => s (C a)) '' U ∪ (Set.range (fun i => s (X i)) ∪ Y))

theorem generatedSubring_mono (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) {U U' : Set A} (h : U ⊆ U') : generatedSubring s Y U ≤ generatedSubring s Y U' :=
  Subring.closure_mono (Set.union_subset_union_left _ (Set.image_mono h))

theorem map_C_mem_generatedSubring (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) {U : Set A} {a : A} (h : a ∈ U) : s (C a) ∈ generatedSubring s Y U :=
  Subring.subset_closure (Or.inl ⟨a, h, rfl⟩)

theorem map_X_mem_generatedSubring (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) (U : Set A) (i : σ) : s (X i) ∈ generatedSubring s Y U :=
  Subring.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))

theorem mem_generatedSubring_of_mem (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) (U : Set A) {y : Bc} (h : y ∈ Y) : y ∈ generatedSubring s Y U :=
  Subring.subset_closure (Or.inr (Or.inr h))

theorem closure_map_union_eq_generatedSubring {R₁ : Type u} [CommRing R₁] (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) (ι : R₁ →+* A) :
    Subring.closure (Set.range (s.comp (MvPolynomial.map ι)) ∪ Y) = generatedSubring s Y (Set.range ι) := by
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro _ (⟨p, rfl⟩ | hy)
    · show s (MvPolynomial.map ι p) ∈ generatedSubring s Y (Set.range ι)
      induction p using MvPolynomial.induction_on with
      | C a => rw [map_C]; exact map_C_mem_generatedSubring s Y ⟨a, rfl⟩
      | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
      | mul_X p j hp => rw [map_mul, map_mul, map_X]; exact mul_mem hp (map_X_mem_generatedSubring s Y _ j)
    · exact mem_generatedSubring_of_mem s Y _ hy
  · refine Subring.closure_le.mpr ?_
    rintro _ (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨j, rfl⟩ | hy)
    · exact Subring.subset_closure (Or.inl ⟨C r, by simp⟩)
    · exact Subring.subset_closure (Or.inl ⟨X j, by simp⟩)
    · exact Subring.subset_closure (Or.inr hy)

theorem generatedSubring_univ_eq_top (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) (h : Subring.closure (Set.range s ∪ Y) = ⊤) : generatedSubring s Y Set.univ = ⊤ := by
  have := closure_map_union_eq_generatedSubring s Y (RingHom.id A)
  have h1 : s.comp (MvPolynomial.map (RingHom.id A)) = s := by ext <;> simp
  rw [h1, h] at this
  rw [this]; congr 1; ext a; simp

theorem exists_finset_mem_generatedSubring (s : MvPolynomial σ A →+* Bc) (Y : Set Bc) (h : Subring.closure (Set.range s ∪ Y) = ⊤) (b : Bc) :
    ∃ F : Finset A, b ∈ generatedSubring s Y (F : Set A) := by
  have hb : b ∈ generatedSubring s Y Set.univ := by rw [generatedSubring_univ_eq_top s Y h]; trivial
  unfold generatedSubring at hb
  rw [Set.image_univ] at hb
  exact exists_finset_mem_closure_image_union _ _ b hb

theorem generatedSubring_le (s t : MvPolynomial σ A →+* Bc) (Ys Yt : Set Bc) (U : Subring A) (Z Φ : Set A) (hU : U = Subring.closure (Z ∪ Φ))
    (hZ : ∀ a ∈ Z, t (C a) = s (C a)) (hΦ : ∀ f ∈ Φ, t (C f) ∈ generatedSubring s Ys U) (hX : ∀ i, t (X i) = s (X i))
    (hY : ∀ y ∈ Yt, y ∈ generatedSubring s Ys U) : generatedSubring t Yt U ≤ generatedSubring s Ys U := by
  refine Subring.closure_le.mpr ?_
  rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩ | hy)
  · have ha' : a ∈ Subring.closure (Z ∪ Φ) := hU ▸ ha
    show t (C a) ∈ generatedSubring s Ys U
    induction ha' using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · rw [hZ x hx]; exact map_C_mem_generatedSubring s Ys (by rw [hU]; exact Subring.subset_closure (Or.inl hx))
      · exact hΦ x hx
    | zero => simp
    | one => simp
    | add x y hx' hy' hx hy => rw [map_add, map_add]; exact add_mem (hx (hU ▸ hx')) (hy (hU ▸ hy'))
    | neg x hx' hx => rw [map_neg, map_neg]; exact neg_mem (hx (hU ▸ hx'))
    | mul x y hx' hy' hx hy => rw [map_mul, map_mul]; exact mul_mem (hx (hU ▸ hx')) (hy (hU ▸ hy'))
  · show t (X j) ∈ _
    rw [hX]; exact map_X_mem_generatedSubring s Ys _ j
  · exact hY _ hy

theorem exists_etale_descent_pair_of_map_X_eq (s t : MvPolynomial σ A →+* Bc) (hs : s.Etale) (ht : t.Etale) (hX : ∀ i, t (X i) = s (X i)) (Φ : Finset A) :
    ∃ (Sg : Set A) (Y : Set Bc), Sg.Finite ∧ Y.Finite ∧ Subring.closure (Set.range s ∪ Y) = ⊤ ∧
      ∀ (R₁ : Type u) [CommRing R₁] (ι : R₁ →+* A), Function.Injective ι → Sg ⊆ Set.range ι →
        (∃ Z : Set A, (∀ a ∈ Z, t (C a) = s (C a)) ∧ ι.range = Subring.closure (Z ∪ (Φ : Set A))) →
        ∃ (s₁ t₁ : MvPolynomial σ R₁ →+* generatedSubring s Y (Set.range ι)), s₁.Etale ∧ t₁.Etale ∧
          (∀ p, (s₁ p : Bc) = s (MvPolynomial.map ι p)) ∧ (∀ p, (t₁ p : Bc) = t (MvPolynomial.map ι p)) := by
  classical
  obtain ⟨Ss, Ys, hSs, hYs, htops, hds⟩ := exists_finite_etale_descent s hs
  obtain ⟨St, Yt, hSt, hYt, htopt, hdt⟩ := exists_finite_etale_descent t ht
  choose Fs hFs using exists_finset_mem_generatedSubring s Ys htops
  choose Ft hFt using exists_finset_mem_generatedSubring t Yt htopt
  refine ⟨(⋃ p ∈ Ss, (p.coeffs : Set A)) ∪ (⋃ p ∈ St, (p.coeffs : Set A)) ∪ (⋃ y ∈ Yt, (Fs y : Set A)) ∪ (⋃ y ∈ Ys, (Ft y : Set A)) ∪
    (⋃ f ∈ Φ, (Fs (t (C f)) : Set A)) ∪ (⋃ f ∈ Φ, (Ft (s (C f)) : Set A)), Ys, ?_, hYs, htops, ?_⟩
  · refine Set.Finite.union (Set.Finite.union (Set.Finite.union (Set.Finite.union (Set.Finite.union ?_ ?_) ?_) ?_) ?_) ?_
    · exact hSs.biUnion fun _ _ => Finset.finite_toSet _
    · exact hSt.biUnion fun _ _ => Finset.finite_toSet _
    · exact hYt.biUnion fun _ _ => Finset.finite_toSet _
    · exact hYs.biUnion fun _ _ => Finset.finite_toSet _
    · exact Φ.finite_toSet.biUnion fun _ _ => Finset.finite_toSet _
    · exact Φ.finite_toSet.biUnion fun _ _ => Finset.finite_toSet _
  · intro R₁ _ ι hι hSg ⟨Z, hZ, hU⟩
    have hinj := MvPolynomial.map_injective (σ := σ) ι hι
    have h1 : Ss ⊆ Set.range (MvPolynomial.map ι) := fun p hp => by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      exact fun a ha => hSg (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_biUnion hp ha))))))
    have h2 : St ⊆ Set.range (MvPolynomial.map ι) := fun p hp => by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      exact fun a ha => hSg (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hp ha))))))
    have hrange : ((ι.range : Subring A) : Set A) = Set.range ι := RingHom.coe_range ι
    have hle1 : generatedSubring t Yt (Set.range ι) ≤ generatedSubring s Ys (Set.range ι) := by
      rw [← hrange]
      refine generatedSubring_le s t Ys Yt ι.range Z Φ hU hZ (fun f hf => ?_) hX (fun y hy => ?_)
      · exact generatedSubring_mono s Ys (by rw [hrange]; exact fun a ha => hSg (Or.inl (Or.inr (Set.mem_biUnion hf ha)))) (hFs _)
      · exact generatedSubring_mono s Ys (by rw [hrange]; exact fun a ha => hSg (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hy ha)))))) (hFs _)
    have hle2 : generatedSubring s Ys (Set.range ι) ≤ generatedSubring t Yt (Set.range ι) := by
      rw [← hrange]
      refine generatedSubring_le t s Yt Ys ι.range Z Φ hU (fun a ha => (hZ a ha).symm) (fun f hf => ?_) (fun i => (hX i).symm) (fun y hy => ?_)
      · exact generatedSubring_mono t Yt (by rw [hrange]; exact fun a ha => hSg (Or.inr (Set.mem_biUnion hf ha))) (hFt _)
      · exact generatedSubring_mono t Yt (by rw [hrange]; exact fun a ha => hSg (Or.inl (Or.inl (Or.inr (Set.mem_biUnion hy ha))))) (hFt _)
    have hGG : generatedSubring t Yt (Set.range ι) = generatedSubring s Ys (Set.range ι) := le_antisymm hle1 hle2
    obtain ⟨B1, _, s', φs, hs', hφs, hφsi, hφsr⟩ := hds _ (MvPolynomial.map ι) hinj h1
    obtain ⟨B2, _, t', φt, ht', hφt, hφti, hφtr⟩ := hdt _ (MvPolynomial.map ι) hinj h2
    rw [closure_map_union_eq_generatedSubring] at hφsr hφtr
    rw [hGG] at hφtr
    let es : B1 ≃+* generatedSubring s Ys (Set.range ι) := RingEquiv.ofBijective (φs.codRestrict _ fun z => (hφsr _).mp ⟨z, rfl⟩)
      ⟨fun a b hab => hφsi (congrArg Subtype.val hab), fun w => by
        obtain ⟨z, hz⟩ := (hφsr _).mpr w.2
        exact ⟨z, Subtype.ext hz⟩⟩
    let et : B2 ≃+* generatedSubring s Ys (Set.range ι) := RingEquiv.ofBijective (φt.codRestrict _ fun z => (hφtr _).mp ⟨z, rfl⟩)
      ⟨fun a b hab => hφti (congrArg Subtype.val hab), fun w => by
        obtain ⟨z, hz⟩ := (hφtr _).mpr w.2
        exact ⟨z, Subtype.ext hz⟩⟩
    refine ⟨es.toRingHom.comp s', et.toRingHom.comp t', RingHom.Etale.respectsIso.1 s' es hs',
      RingHom.Etale.respectsIso.1 t' et ht', fun p => RingHom.congr_fun hφs p, fun p => RingHom.congr_fun hφt p⟩
end

end Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift
