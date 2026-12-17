import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open scoped BigOperators

theorem exists_complement_of_isPartOfRegularSystemOfParameters {R : Type*} [CommRing R] [IsRegularLocalRing R] {s : ℕ} (x : Fin s → R)
    (hx : IsPartOfRegularSystemOfParameters x) :
    ∃ (c : ℕ) (y : Fin c → R), (∀ j, y j ∈ maximalIdeal R) ∧
      Ideal.span (Set.range x ∪ Set.range y) = maximalIdeal R ∧ ringKrullDim R = ((s + c : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨hm, hli⟩ := hx
  let cl : Fin s → CotangentSpace R := fun i => (maximalIdeal R).toCotangent ⟨x i, hm i⟩
  have hS0 : LinearIndepOn (ResidueField R) id (Set.range cl) :=
    (linearIndepOn_id_range_iff hli.injective).2 hli
  let b := hS0.extend (Set.subset_univ _)
  have hsub : Set.range cl ⊆ b := hS0.subset_extend _
  let B := Module.Basis.extend hS0
  have : Finite b := (IsNoetherian.finite_basis_index B).to_subtype
  have hcard : Nat.card b = Module.finrank (ResidueField R) (CotangentSpace R) :=
    (Module.finrank_eq_nat_card_basis B).symm
  let E : Set (CotangentSpace R) := b \ Set.range cl
  have : Finite E := Finite.Set.subset b Set.sdiff_subset
  let c := Nat.card E
  let ey : Fin c ≃ E := (Finite.equivFin E).symm
  let lift : CotangentSpace R → maximalIdeal R := fun v => (Ideal.toCotangent_surjective _ v).choose
  have hlift : ∀ v, (maximalIdeal R).toCotangent (lift v) = v :=
    fun v => (Ideal.toCotangent_surjective _ v).choose_spec
  let y : Fin c → R := fun j => (lift (ey j : CotangentSpace R) : R)
  refine ⟨c, y, fun j => (lift _).2, ?_, ?_⟩
  · let T : Set (maximalIdeal R) :=
      Set.range (fun i => (⟨x i, hm i⟩ : maximalIdeal R)) ∪ Set.range (fun j => lift (ey j : CotangentSpace R))
    have htop : Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' T) = ⊤ := by
      rw [eq_top_iff, ← Submodule.span_univ, ← hS0.span_extend_eq_span (Set.subset_univ _)]
      apply Submodule.span_mono
      intro v hv
      by_cases h0 : v ∈ Set.range cl
      · obtain ⟨i, rfl⟩ := h0
        exact ⟨⟨x i, hm i⟩, Or.inl ⟨i, rfl⟩, rfl⟩
      · have hvE : v ∈ E := ⟨hv, h0⟩
        refine ⟨lift (ey (ey.symm ⟨v, hvE⟩) : CotangentSpace R), Or.inr ⟨_, rfl⟩, ?_⟩
        rw [hlift, Equiv.apply_symm_apply]
    have hT := (CotangentSpace.span_image_eq_top_iff (R := R)).1 htop
    have hmap : Submodule.map (maximalIdeal R).subtype (Submodule.span R T) = maximalIdeal R := by
      rw [hT, Submodule.map_top, Submodule.range_subtype]
    rw [Submodule.map_span] at hmap
    have himg : ((maximalIdeal R).subtype : maximalIdeal R → R) '' T = Set.range x ∪ Set.range y := by
      simp only [T, Set.image_union, ← Set.range_comp]
      rfl
    rw [himg] at hmap
    exact hmap
  · have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).1 inferInstance
    rw [← h1]
    have hS : Nat.card (Set.range cl) = s := by
      rw [Nat.card_coe_set_eq, Set.ncard_range_of_injective hli.injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hdiff : (b \ Set.range cl).ncard + (Set.range cl).ncard = b.ncard :=
      Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite b)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hS, hcard] at hdiff
    have : c = Nat.card ↑(b \ Set.range cl) := rfl
    norm_cast
    omega

theorem ringKrullDim_quotient_span_eq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {s c : ℕ} (x : Fin s → R)
    (y : Fin c → R) (hx : ∀ i, x i ∈ maximalIdeal R) (hy : ∀ j, y j ∈ maximalIdeal R)
    (hspan : Ideal.span (Set.range x ∪ Set.range y) = maximalIdeal R)
    (hdim : ringKrullDim R = ((s + c : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ Ideal.span (Set.range x)) = (c : WithBot ℕ∞) := by
  classical
  set I := Ideal.span (Set.range x) with hIdef
  have hI : I ≤ maximalIdeal R := Ideal.span_le.2 (Set.range_subset_iff.2 hx)
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmemmax : ∀ t : R, Ideal.Quotient.mk I t ∈ maximalIdeal (R ⧸ I) ↔ t ∈ maximalIdeal R := by
    intro t
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    constructor
    · intro h ht; exact h (ht.map _)
    · intro h ht
      obtain ⟨u, hu⟩ := ht
      obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I)
      have h1 : Ideal.Quotient.mk I (t * v - 1) = 0 := by
        rw [map_sub, map_mul, hv, ← hu, map_one, Units.mul_inv, sub_self]
      have h2 : t * v - 1 ∈ maximalIdeal R := hI (Ideal.Quotient.eq_zero_iff_mem.1 h1)
      have h3 : t * v ∈ maximalIdeal R := Ideal.mul_mem_right _ _ (by
        by_contra hn; exact h ((mem_maximalIdeal _).not.1 hn |> fun h' => by simpa using h'))
      have : (1 : R) ∈ maximalIdeal R := by simpa using Ideal.sub_mem _ h3 h2
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hmax : maximalIdeal (R ⧸ I) = Ideal.span (Ideal.Quotient.mk I '' Set.range y) := by
    apply le_antisymm
    · intro t ht
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
      have ht' : t ∈ Ideal.span (Set.range x ∪ Set.range y) := hspan ▸ (hmemmax t).1 ht
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) ht'
      rw [Ideal.map_span] at this
      refine (Ideal.span_le.2 ?_) this
      rintro _ ⟨z, hz, rfl⟩
      rcases hz with hz | hz
      · obtain ⟨i, rfl⟩ := hz
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i) : x i ∈ I)]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨z, hz, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨z, ⟨j, rfl⟩, rfl⟩
      exact (hmemmax _).2 (hy j)
  have hup : ringKrullDim (R ⧸ I) ≤ (c : WithBot ℕ∞) := by
    refine (ringKrullDim_le_spanFinrank_maximalIdeal (R ⧸ I)).trans ?_
    rw [hmax]
    have hfin : (Ideal.Quotient.mk I '' Set.range y).Finite := (Set.finite_range y).image _
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ I) hfin
    have h2 : (Ideal.Quotient.mk I '' Set.range y).ncard ≤ c := by
      have e : (Ideal.Quotient.mk I '' Set.range y) =
          ↑(Finset.univ.image (fun j => Ideal.Quotient.mk I (y j))) := by ext; simp
      rw [e, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    exact_mod_cast h1.trans h2
  have hlow := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image x) (by
    rw [ringJacobson_eq_maximalIdeal]
    intro t ht
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at ht
    obtain ⟨i, rfl⟩ := ht
    exact hx i)
  have hIeq : Ideal.span ((Finset.univ.image x : Finset R) : Set R) = I := by
    simp [hIdef]
  rw [hIeq, hdim] at hlow
  have hcardle : (Finset.univ.image x).card ≤ s := Finset.card_image_le.trans (by simp)
  have hnn : (0 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := ringKrullDim_nonneg_of_nontrivial
  generalize ringKrullDim (R ⧸ I) = D at hup hlow hnn ⊢
  induction D using WithBot.recBotCoe with
  | bot => simp at hnn
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact absurd hup (by rw [not_le]; exact_mod_cast ENat.natCast_lt_top c)
    | coe d =>
      norm_cast at hup hlow ⊢
      omega

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
