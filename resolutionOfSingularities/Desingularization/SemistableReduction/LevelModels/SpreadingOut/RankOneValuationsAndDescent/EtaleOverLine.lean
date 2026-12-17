import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SeparableTranscendental
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_eq_div_of_mem_closure {k E : Type u} [Field k] [Field E] [Algebra k E] (C : Subalgebra k E) (Z : Set E)
    (hZ : ∀ y ∈ Z, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ y = a / b) {y : E} (hy : y ∈ Subring.closure Z) :
    ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ y = a / b := by
  induction hy using Subring.closure_induction with
  | mem y hy => exact hZ y hy
  | zero => exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hy
    obtain ⟨a', ha', b', hb', hb0', rfl⟩ := hz
    exact ⟨a * b' + b * a', add_mem (mul_mem ha hb') (mul_mem hb ha'), b * b', mul_mem hb hb', mul_ne_zero hb0 hb0',
      div_add_div _ _ hb0 hb0'⟩
  | neg y _ hy =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hy
    exact ⟨-a, neg_mem ha, b, hb, hb0, (neg_div _ _).symm⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hy
    obtain ⟨a', ha', b', hb', hb0', rfl⟩ := hz
    exact ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', mul_ne_zero hb0 hb0', div_mul_div_comm _ _ _ _⟩

theorem exists_fg_etale_over_line_of_trdeg_eq_one (k E : Type u) [Field k] [PerfectField k] [Field E] [Algebra k E] [Algebra.EssFiniteType k E]
    (htr : Algebra.trdeg k E = 1) (F : Finset E) :
    ∃ (x : E) (C₁ : Subalgebra k E), C₁.FG ∧ (∀ y ∈ F, y ∈ C₁) ∧ (∀ y : E, ∃ a ∈ C₁, ∃ b ∈ C₁, b ≠ 0 ∧ y = a / b) ∧
      Transcendental k x ∧ ∃ h : Algebra.adjoin k {x} ≤ C₁, (Subalgebra.inclusion h).toRingHom.Etale := by
  classical
  obtain ⟨x, hx, hsep⟩ := exists_transcendental_isSeparable_adjoin_of_trdeg_eq_one k E htr
  obtain ⟨S, Y, hSf, hYf, hcl, H⟩ := exists_etale_descent_of_injective (algebraMap (IntermediateField.adjoin k ({x} : Set E)) E)
    (etale_algebraMap_of_isSeparable k E (IntermediateField.adjoin k ({x} : Set E))) F
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (Algebra.adjoin k ({x} : Set E))) hSf.toFinset
  have hM : Submonoid.powers (b : Algebra.adjoin k ({x} : Set E)) ≤ nonZeroDivisors (Algebra.adjoin k ({x} : Set E)) :=
    (Submonoid.powers_le).2 b.2
  have hb0 : (b : Algebra.adjoin k ({x} : Set E)) ≠ 0 := nonZeroDivisors.ne_zero b.2
  let P₀ : Subalgebra (Algebra.adjoin k ({x} : Set E)) (IntermediateField.adjoin k ({x} : Set E)) :=
    Localization.subalgebra.ofField (IntermediateField.adjoin k ({x} : Set E)) (Submonoid.powers (b : Algebra.adjoin k ({x} : Set E))) hM
  have hLoc : IsLocalization.Away (b : Algebra.adjoin k ({x} : Set E)) P₀ :=
    Localization.subalgebra.isLocalization_ofField _ _ hM
  have hmemP₀ : ∀ p : IntermediateField.adjoin k ({x} : Set E), p ∈ P₀ ↔
      ∃ (a s : Algebra.adjoin k ({x} : Set E)) (_ : s ∈ Submonoid.powers (b : Algebra.adjoin k ({x} : Set E))),
        p = algebraMap _ _ a * (algebraMap _ _ s)⁻¹ := fun p => Iff.rfl
  have hS : S ⊆ Set.range (P₀.val.toRingHom) := by
    intro a ha
    obtain ⟨r, hr⟩ := hb a (hSf.mem_toFinset.2 ha)
    refine ⟨⟨a, (hmemP₀ a).2 ⟨r, b, Submonoid.mem_powers _, ?_⟩⟩, rfl⟩
    rw [hr, Algebra.smul_def, mul_comm, inv_mul_cancel_left₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0
  obtain ⟨B', _, t', φ, ht', hcomp, hinj, hF, hY, hcl'⟩ := H P₀ P₀.val.toRingHom Subtype.val_injective hS
  have hφt : ∀ p : P₀, φ (t' p) = ((p : IntermediateField.adjoin k ({x} : Set E)) : E) := fun p => RingHom.congr_fun hcomp p
  set vE : E := ((b : Algebra.adjoin k ({x} : Set E)) : E) with hvE
  let C₁ : Subalgebra k E := Algebra.adjoin k (({x, vE⁻¹} : Set E) ∪ Y)
  have hR : Algebra.adjoin k ({x} : Set E) ≤ C₁ := Algebra.adjoin_mono (by
    intro y hy; rw [Set.mem_singleton_iff] at hy; subst hy; exact Or.inl (Or.inl rfl))
  have hvC : vE⁻¹ ∈ C₁ := Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  have hP₀C : ∀ p : P₀, ((p : IntermediateField.adjoin k ({x} : Set E)) : E) ∈ C₁ := by
    intro p
    obtain ⟨a, s, ⟨n, hn⟩, hp⟩ := (hmemP₀ p).1 p.2
    have : ((p : IntermediateField.adjoin k ({x} : Set E)) : E) = (a : E) * (vE⁻¹) ^ n := by
      rw [hp, ← hn]; simp [hvE]
    rw [this]
    exact mul_mem (hR a.2) (pow_mem hvC n)
  have hφC : ∀ z, φ z ∈ C₁ := by
    intro z
    refine (Subring.closure_le (t := C₁.toSubring)).2 ?_ (hcl' z)
    rintro _ (⟨p, rfl⟩ | hy)
    · exact hP₀C p
    · exact Algebra.subset_adjoin (Or.inr hy)
  have hRφ : ∀ r : Algebra.adjoin k ({x} : Set E), (r : E) ∈ Set.range φ := fun r => ⟨t' (algebraMap _ P₀ r), hφt _⟩
  have hCφ : ∀ c ∈ C₁, c ∈ Set.range φ := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      rcases hc with (rfl | hc) | hc
      · exact hRφ ⟨c, Algebra.subset_adjoin rfl⟩
      · rw [Set.mem_singleton_iff] at hc
        subst hc
        refine ⟨t' ⟨(algebraMap _ _ (b : Algebra.adjoin k ({x} : Set E)))⁻¹,
          (hmemP₀ _).2 ⟨1, b, Submonoid.mem_powers _, by simp⟩⟩, ?_⟩
        rw [hφt]; simp [hvE]
      · exact hY c hc
    | algebraMap c => exact hRφ (algebraMap k _ c)
    | add y z _ _ hy hz =>
      obtain ⟨y', rfl⟩ := hy; obtain ⟨z', rfl⟩ := hz; exact ⟨y' + z', map_add _ _ _⟩
    | mul y z _ _ hy hz =>
      obtain ⟨y', rfl⟩ := hy; obtain ⟨z', rfl⟩ := hz; exact ⟨y' * z', map_mul _ _ _⟩
  refine ⟨x, C₁, ?_, ?_, ?_, hx, hR, ?_⟩
  · exact Subalgebra.fg_def.2 ⟨_, ((Set.finite_singleton _).insert _).union hYf, rfl⟩
  · intro y hy
    obtain ⟨z, rfl⟩ := hF y hy
    exact hφC z
  · intro y
    refine exists_eq_div_of_mem_closure C₁ _ ?_ (hcl ▸ Subring.mem_top y : y ∈ Subring.closure _)
    rintro _ (⟨p, rfl⟩ | hy)
    · obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin k ({x} : Set E)) p
      refine ⟨a, hR a.2, c, hR c.2, ?_, ?_⟩
      · intro h0; exact nonZeroDivisors.ne_zero hc (Subtype.ext h0)
      · simp
    · exact ⟨_, Algebra.subset_adjoin (Or.inr hy), 1, one_mem _, one_ne_zero, by simp⟩
  · let ψ : B' →+* C₁ := φ.codRestrict C₁ hφC
    have hψ : Function.Bijective ψ := by
      refine ⟨fun a c h => hinj (congrArg Subtype.val h), fun c => ?_⟩
      obtain ⟨z, hz⟩ := hCφ c c.2
      exact ⟨z, Subtype.ext hz⟩
    have h1 : (algebraMap (Algebra.adjoin k ({x} : Set E)) P₀).Etale :=
      RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (b : Algebra.adjoin k ({x} : Set E)))
    have h3 := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ h1 ht')
      (RingHom.Etale.of_bijective hψ)
    convert h3 using 1
    ext r
    exact (hφt (algebraMap _ P₀ r)).symm

end Desingularization.SemistableReduction.LevelSubrings
