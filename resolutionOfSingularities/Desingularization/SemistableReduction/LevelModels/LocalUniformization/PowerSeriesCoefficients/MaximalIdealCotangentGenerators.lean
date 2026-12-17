import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NonunitsGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
open IsLocalRing Module

section
theorem span_residueField_toCotangent_eq_top_iff {R : Type*} [CommRing R] [IsLocalRing R] (s : Set (maximalIdeal R)) :
    Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' s) = ⊤ ↔
      (Submodule.span R s).map (maximalIdeal R).toCotangent = ⊤ := by
  rw [← (Submodule.restrictScalars_injective R (ResidueField R) (CotangentSpace R)).eq_iff,
    Submodule.restrictScalars_span]
  · simp only [Submodule.restrictScalars_top, Submodule.map_span]
  · exact Ideal.Quotient.mk_surjective

theorem image_subtype_maximalIdeal_preimage_of_subset {R : Type*} [CommRing R] [IsLocalRing R] (S : Set R) (hS : S ⊆ maximalIdeal R) :
    ((maximalIdeal R).subtype '' {z : maximalIdeal R | (z : R) ∈ S}) = S := by
  ext x; constructor
  · rintro ⟨z, hz, rfl⟩; exact hz
  · intro hx; exact ⟨⟨x, hS hx⟩, hx, rfl⟩

theorem span_toCotangent_eq_top_of_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] (S : Set R) (hS : S ⊆ maximalIdeal R)
    (h : Ideal.span S = maximalIdeal R) :
    Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' {z : maximalIdeal R | (z : R) ∈ S}) = ⊤ := by
  rw [span_residueField_toCotangent_eq_top_iff]
  have h' : Submodule.span R {z : maximalIdeal R | (z : R) ∈ S} = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, image_subtype_maximalIdeal_preimage_of_subset S hS, Submodule.map_top, Submodule.range_subtype]
    exact h
  rw [h', Submodule.map_top, Ideal.toCotangent_range]

theorem span_eq_maximalIdeal_of_span_toCotangent_eq_top {R : Type*} [CommRing R] [IsLocalRing R] (M S : Set R) {c : ℕ} (y : Fin c → R)
    (h1 : Ideal.span (M ∪ Set.range y) = maximalIdeal R) (hMS : M ⊆ S) (hS : S ⊆ maximalIdeal R)
    (h : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' {z : maximalIdeal R | (z : R) ∈ S}) = ⊤) :
    Ideal.span S = maximalIdeal R := by
  have H := (span_residueField_toCotangent_eq_top_iff _).1 h
  have hsup : maximalIdeal R ≤ Ideal.span S ⊔ maximalIdeal R • maximalIdeal R := by
    have e : Ideal.span S = (Submodule.span R {z : maximalIdeal R | (z : R) ∈ S}).map (maximalIdeal R).subtype := by
      rw [Submodule.map_span, image_subtype_maximalIdeal_preimage_of_subset S hS]
    rw [e, smul_eq_mul, ← pow_two, ← Ideal.map_toCotangent_ker, ← Submodule.map_sup, ← Submodule.comap_map_eq, H,
      Submodule.comap_top, Submodule.map_top, Submodule.range_subtype]
  have hY : (Ideal.span (Set.range y)).FG := Submodule.fg_span (Set.finite_range y)
  have hmIY : maximalIdeal R = Ideal.span M ⊔ Ideal.span (Set.range y) := by rw [← h1, Ideal.span_union]
  have hIN : Ideal.span M ≤ Ideal.span S := Ideal.span_mono hMS
  have hmm : maximalIdeal R • maximalIdeal R ≤ Ideal.span S ⊔ maximalIdeal R • Ideal.span (Set.range y) :=
    calc maximalIdeal R • maximalIdeal R = maximalIdeal R • (Ideal.span M ⊔ Ideal.span (Set.range y)) := by rw [← hmIY]
      _ = maximalIdeal R • Ideal.span M ⊔ maximalIdeal R • Ideal.span (Set.range y) := Submodule.smul_sup _ _ _
      _ ≤ Ideal.span S ⊔ maximalIdeal R • Ideal.span (Set.range y) :=
        sup_le_sup_right (Submodule.smul_le_right.trans hIN) _
  have hYN : Ideal.span (Set.range y) ≤ Ideal.span S := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) hY
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
    exact ((le_sup_right.trans hmIY.ge).trans hsup).trans (sup_le le_sup_left hmm)
  exact le_antisymm (Ideal.span_le.2 hS) (hmIY.le.trans (sup_le hIN hYN))

theorem exists_mem_or_eq_zero_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R]
    (M H : Set R) {c : ℕ} (y : Fin c → R) (hM : M ⊆ maximalIdeal R) (hH : H ⊆ maximalIdeal R)
    (hy : ∀ i, y i ∈ maximalIdeal R)
    (h1 : Ideal.span (M ∪ Set.range y) = maximalIdeal R) (h2 : Ideal.span H = maximalIdeal R) :
    ∃ y' : Fin c → R, (∀ i, y' i ∈ H ∨ y' i = 0) ∧ Ideal.span (M ∪ Set.range y') = maximalIdeal R := by
  classical
  set m := maximalIdeal R with hm
  set κ := ResidueField R
  set φ := m.toCotangent
  set Mz : Set m := {z : m | (z : R) ∈ M}
  set W : Submodule κ (CotangentSpace R) := Submodule.span κ (φ '' Mz)
  set yz : Fin c → m := fun i => ⟨y i, hy i⟩
  have hyM : M ∪ Set.range y ⊆ m := Set.union_subset hM (Set.range_subset_iff.2 hy)
  have hV := span_toCotangent_eq_top_of_span_eq_maximalIdeal _ hyM h1
  have hset : {z : m | (z : R) ∈ M ∪ Set.range y} = Mz ∪ Set.range yz := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Mz, yz]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Subtype.ext hi⟩
    · rintro (h | ⟨i, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, rfl⟩
  rw [hset, Set.image_union, Submodule.span_union, ← Set.range_comp] at hV
  set b : Fin c → CotangentSpace R ⧸ W := fun i => W.mkQ (φ (yz i))
  have hb : Submodule.span κ (Set.range b) = ⊤ := by
    have := (Submodule.map_mkQ_eq_top (p := W) (p' := Submodule.span κ (Set.range (φ ∘ yz)))).2 hV
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hfin : Module.Finite κ (CotangentSpace R ⧸ W) := by
    have : Module.Finite κ (Submodule.span κ (Set.range b)) := Module.Finite.span_of_finite κ (Set.finite_range b)
    rw [hb] at this
    exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule κ _) rfl)
  have hrank : finrank κ (CotangentSpace R ⧸ W) ≤ c := by
    have := finrank_range_le_card (R := κ) b
    rw [Set.finrank, hb, finrank_top] at this
    simpa using this
  set Hz : Set m := {z : m | (z : R) ∈ H}
  have hVH := span_toCotangent_eq_top_of_span_eq_maximalIdeal _ hH h2
  set t : Set (CotangentSpace R ⧸ W) := W.mkQ '' (φ '' Hz)
  have ht : Submodule.span κ t = ⊤ := by
    have h3 : W ⊔ Submodule.span κ (φ '' Hz) = ⊤ := by rw [hVH]; exact sup_top_eq _
    have := (Submodule.map_mkQ_eq_top (p := W) (p' := Submodule.span κ (φ '' Hz))).2 h3
    rw [Submodule.map_span] at this
    exact this
  obtain ⟨bs, hbst, hbsspan, hli⟩ := exists_linearIndependent κ t
  have hbsfin : bs.Finite := hli.set_finite_of_isNoetherian
  lift bs to Finset (CotangentSpace R ⧸ W) using hbsfin
  have hcard : bs.card ≤ c := (hli.finset_card_le_finrank).trans hrank
  have hch : ∀ z ∈ bs, ∃ h : m, (h : R) ∈ H ∧ W.mkQ (φ h) = z := by
    intro z hz
    obtain ⟨w, ⟨h, hh, rfl⟩, rfl⟩ := hbst hz
    exact ⟨h, hh, rfl⟩
  choose! g hgH hgz using hch
  set n := bs.card
  set e := bs.equivFin
  set y' : Fin c → R := fun i => if hi : (i : ℕ) < n then ((g (e.symm ⟨i, hi⟩ : CotangentSpace R ⧸ W)) : R) else 0
  have hy'H : ∀ i, y' i ∈ H ∨ y' i = 0 := by
    intro i
    by_cases hi : (i : ℕ) < n
    · left; simp only [y', dif_pos hi]; exact hgH _ (e.symm ⟨i, hi⟩).2
    · right; simp only [y', dif_neg hi]
  refine ⟨y', hy'H, ?_⟩
  have hy'm : M ∪ Set.range y' ⊆ m := by
    refine Set.union_subset hM (Set.range_subset_iff.2 fun i => ?_)
    rcases hy'H i with h | h
    · exact hH h
    · rw [h]; exact m.zero_mem
  refine span_eq_maximalIdeal_of_span_toCotangent_eq_top M _ y h1 Set.subset_union_left hy'm ?_
  show Submodule.span κ (φ '' {z : m | (z : R) ∈ M ∪ Set.range y'}) = ⊤
  set S := Submodule.span κ (φ '' {z : m | (z : R) ∈ M ∪ Set.range y'})
  have hWS : W ≤ S := Submodule.span_mono (Set.image_mono fun z hz => Or.inl hz)
  have hbS : (bs : Set (CotangentSpace R ⧸ W)) ⊆ Submodule.map W.mkQ S := by
    intro z hz
    have hi : ((e ⟨z, hz⟩ : Fin n) : ℕ) < c := lt_of_lt_of_le (e ⟨z, hz⟩).2 hcard
    refine ⟨φ (g z), Submodule.subset_span ⟨g z, Or.inr ⟨⟨_, hi⟩, ?_⟩, rfl⟩, hgz z hz⟩
    simp only [y', Fin.eta, Equiv.symm_apply_apply]
    rw [dif_pos (e ⟨z, hz⟩).2]
  have hmap : Submodule.map W.mkQ S = ⊤ := by
    rw [eq_top_iff, ← ht, ← hbsspan]
    exact Submodule.span_le.2 hbS
  have := (Submodule.map_mkQ_eq_top (p := W) (p' := S)).1 hmap
  rwa [sup_eq_right.2 hWS] at this

end

section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_mem_or_eq_zero_nonunitsIn_eq_span (R : Subalgebra vk.integer K) [IsLocalRing R] (Mk Hk : Set K) {c : ℕ}
    (y : Fin c → K) (hM : Mk ⊆ nonunitsIn R) (hH : Hk ⊆ nonunitsIn R) (hy : ∀ i, y i ∈ nonunitsIn R)
    (h1 : nonunitsIn R = span R (Mk ∪ Set.range y)) (h2 : nonunitsIn R = span R Hk) :
    ∃ y' : Fin c → K, (∀ i, y' i ∈ Hk ∨ y' i = 0) ∧ nonunitsIn R = span R (Mk ∪ Set.range y') := by
  have hsub : nonunitsIn R ⊆ (R : Set K) := fun x hx => hx.1
  set MR : Set R := {x | (x : K) ∈ Mk}
  set HR : Set R := {x | (x : K) ∈ Hk}
  set yR : Fin c → R := fun i => ⟨y i, (hy i).1⟩
  have hMR : MR ⊆ maximalIdeal R := fun x hx => (mem_nonunitsIn_iff_mem_maximalIdeal R x).1 (hM hx)
  have hHR : HR ⊆ maximalIdeal R := fun x hx => (mem_nonunitsIn_iff_mem_maximalIdeal R x).1 (hH hx)
  have hyR : ∀ i, yR i ∈ maximalIdeal R := fun i => (mem_nonunitsIn_iff_mem_maximalIdeal R (yR i)).1 (hy i)
  have himM : ((↑) : R → K) '' MR = Mk := image_coe_preimage_of_subset R Mk (hM.trans hsub)
  have himH : ((↑) : R → K) '' HR = Hk := image_coe_preimage_of_subset R Hk (hH.trans hsub)
  have inj : Function.Injective (Set.image ((↑) : R → K)) := Set.image_injective.2 Subtype.coe_injective
  have e1 : Ideal.span (MR ∪ Set.range yR) = maximalIdeal R := by
    apply SetLike.coe_injective; apply inj
    rw [← span_image_coe, Set.image_union, himM, ← Set.range_comp, ← nonunitsIn_eq_image_maximalIdeal]
    exact h1.symm
  have e2 : Ideal.span HR = maximalIdeal R := by
    apply SetLike.coe_injective; apply inj
    rw [← span_image_coe, himH, ← nonunitsIn_eq_image_maximalIdeal]
    exact h2.symm
  obtain ⟨y'R, hy'H, hy'span⟩ := exists_mem_or_eq_zero_span_eq_maximalIdeal MR HR yR hMR hHR hyR e1 e2
  refine ⟨fun i => (y'R i : K), fun i => ?_, ?_⟩
  · rcases hy'H i with h | h
    · exact Or.inl h
    · right; show ((y'R i : R) : K) = 0; rw [h]; rfl
  · rw [nonunitsIn_eq_image_maximalIdeal, ← hy'span, ← span_image_coe, Set.image_union, himM, ← Set.range_comp]
    rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
