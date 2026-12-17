import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts Desingularization.SemistableReduction.SchemeModels Compat.Regularity

theorem exists_pullbackSeq_top_iso_pullback {X X' : Scheme.{u}} (ψ : X' ⟶ X) (s' : Hironaka.BlowupSeq X') (s : Hironaka.BlowupSeq X)
    (h : Hironaka.IsPullbackSeq ψ s' s) :
    ∃ E : s'.top ≅ pullback ψ s.topMap, E.hom ≫ pullback.fst ψ s.topMap = s'.topMap := by
  obtain ⟨r, e, -, -, hr, -, hfst, -, -⟩ := h
  have key : ∀ n : ℕ, n = s.length → ∀ E : s'.obj s'.length ≅ pullback ψ (s.structMap n),
      E.hom ≫ pullback.fst ψ (s.structMap n) = s'.structMap s'.length →
      ∃ E : s'.top ≅ pullback ψ s.topMap, E.hom ≫ pullback.fst ψ s.topMap = s'.topMap := by
    rintro n rfl E hE
    exact ⟨E, hE⟩
  exact key _ hr _ (hfst _ le_rfl)

theorem functionFieldTop_ringHom_ext (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k]
    [CharZero k] {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
    [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] {F : Type u} [Field F] (g₁ g₂ : (ruleResolutionSeq R k Dd hD).top.functionField →+* F)
    (hg : haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
      ∀ d : Dd, g₁ ((ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤
        ((ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d))) =
        g₂ ((ruleResolutionSeq R k Dd hD).top.germToFunctionField ⊤
        ((ruleResolutionSeq R k Dd hD).topMap.appTop ((Scheme.ΓSpecIso (.of Dd)).inv d)))) :
    g₁ = g₂ := by
  haveI : Nonempty (⊤ : (Spec (.of Dd)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of Dd)) ⊤ (isAffineOpen_top _)
  have h : g₁.comp (functionFieldSpecEquivTop R hR k Dd hD).toRingHom = g₂.comp (functionFieldSpecEquivTop R hR k Dd hD).toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors Γ(Spec (.of Dd), ⊤))
    ext s
    obtain ⟨d, rfl⟩ : ∃ d, (Scheme.ΓSpecIso (.of Dd)).inv d = s :=
      ⟨(Scheme.ΓSpecIso (.of Dd)).hom s, by simp⟩
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have h1 := functionFieldSpecEquivTop_germ R hR k Dd hD ((Scheme.ΓSpecIso (.of Dd)).inv d)
    change g₁ (functionFieldSpecEquivTop R hR k Dd hD ((Spec (.of Dd)).germToFunctionField ⊤ _)) =
      g₂ (functionFieldSpecEquivTop R hR k Dd hD ((Spec (.of Dd)).germToFunctionField ⊤ _))
    rw [h1]
    exact hg d
  ext x
  have := congrArg (fun g => g ((functionFieldSpecEquivTop R hR k Dd hD).symm x)) h
  simpa using this

theorem modelOnOwnFunctionField_isUnit_stalk_iff {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] {k L : Type u} [Field k] [Field L] [Algebra k L]
    (M : FunctionFieldModel S k L) (y : S) (t : S.presheaf.stalk y) :
    IsUnit t ↔ ¬ IsNonunitIn (M.stalkSubalgebra y : Set L) (SeparatedModels.stalkToField M y t) := by
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range]
  unfold IsNonunitIn
  push Not
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, ⟨(u⁻¹ : (S.presheaf.stalk y)ˣ), ?_⟩⟩
    · intro h0
      have := congrArg (SeparatedModels.stalkToField M y) u.mul_inv
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    · have := congrArg (SeparatedModels.stalkToField M y) u.mul_inv
      rw [map_mul, map_one] at this
      exact (eq_inv_of_mul_eq_one_right this)
  · rintro ⟨h0, u, hu⟩
    have htu : t * u = 1 := SeparatedModels.stalkToField_injective M y (by rw [map_mul, hu, map_one, mul_inv_cancel₀ h0])
    exact ⟨⟨t, u, htu, by rw [mul_comm]; exact htu⟩, rfl⟩

theorem flat_map_genericPoint {Y Y' : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y'] (q : Y' ⟶ Y) [Flat q] :
    q (genericPoint Y') = genericPoint Y := by
  have h1 : genericPoint Y ⤳ q (genericPoint Y') := (genericPoint_spec Y).specializes trivial
  obtain ⟨x', hx', hqx'⟩ := Flat.generalizingMap q h1
  have h2 : genericPoint Y' ⤳ x' := (genericPoint_spec Y').specializes trivial
  rw [← (hx'.antisymm h2).eq]
  exact hqx'

theorem functionField_map_germ {Y Y' : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y'] (q : Y' ⟶ Y)
    (hsp : q (genericPoint Y') ⤳ genericPoint Y) (s : Γ(Y, ⊤)) :
    haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    haveI : Nonempty (⊤ : Y'.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    q.stalkMap (genericPoint Y') (Y.presheaf.stalkSpecializes hsp (Y.germToFunctionField ⊤ s)) =
      Y'.germToFunctionField ⊤ (q.appTop s) := by
  haveI : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty (⊤ : Y'.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  unfold Scheme.germToFunctionField
  rw [TopCat.Presheaf.germ_stalkSpecializes_apply]
  rw [Scheme.Hom.germ_stalkMap_apply]
  rfl

theorem modelOnOwnFunctionField_ev_compat_of_functionField {Y Y' : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y'] {k L L' : Type u} [Field k] [Field L] [Field L']
    [Algebra k L] [Algebra k L'] [Algebra L L'] (M : FunctionFieldModel Y k L) (M' : FunctionFieldModel Y' k L') (q : Y' ⟶ Y)
    (hsp : q (genericPoint Y') ⤳ genericPoint Y)
    (hff : ∀ t, M'.φ (q.stalkMap (genericPoint Y') (Y.presheaf.stalkSpecializes hsp t)) = algebraMap L L' (M.φ t))
    (y' : Y') (a : Y.presheaf.stalk (q y')) :
    SeparatedModels.stalkToField M' y' (q.stalkMap y' a) = algebraMap L L' (SeparatedModels.stalkToField M (q y') a) := by
  unfold SeparatedModels.stalkToField
  simp only [RingHom.comp_apply]
  rw [← hff]
  congr 1
  have h' : genericPoint Y' ⤳ y' := (genericPoint_spec Y').specializes trivial
  have := Scheme.Hom.stalkSpecializes_stalkMap_apply q (genericPoint Y') y' h' a
  unfold stalkToFunctionField
  rw [← this]
  congr 1
  change _ = (Y.presheaf.stalkSpecializes _ ≫ Y.presheaf.stalkSpecializes hsp) a
  rw [TopCat.Presheaf.stalkSpecializes_comp]

theorem modelOnOwnFunctionField_mem_pt_iff_of_flat {Y Y' : Scheme.{u}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y'] {k L L' : Type u} [Field k] [Field L] [Field L']
    [Algebra k L] [Algebra k L'] [Algebra L L'] (M : FunctionFieldModel Y k L) (M' : FunctionFieldModel Y' k L') (q : Y' ⟶ Y) [Flat q]
    (y' : Y') (hc : ∀ a, SeparatedModels.stalkToField M' y' (q.stalkMap y' a) = algebraMap L L' (SeparatedModels.stalkToField M (q y') a)) (x : L) :
    algebraMap L L' x ∈ (M'.stalkSubalgebra y' : Set L') ↔ x ∈ (M.stalkSubalgebra (q y') : Set L) := by
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range, SeparatedModels.coe_stalkSubalgebra_eq_range]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨t, rfl⟩ := M.bij.2 x
    obtain ⟨a, c, hc0, rfl⟩ := IsFractionRing.div_surjective (A := Y.presheaf.stalk (q y')) t
    have hca : algebraMap _ Y.functionField c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hc0
    have hea : M.φ (algebraMap _ Y.functionField a) = SeparatedModels.stalkToField M (q y') a := rfl
    have hec : M.φ (algebraMap _ Y.functionField c) = SeparatedModels.stalkToField M (q y') c := rfl
    have hne : SeparatedModels.stalkToField M (q y') c ≠ 0 := by
      rw [← hec]; intro h0; exact hca (M.bij.1 (h0.trans (map_zero _).symm))
    rw [map_div₀, hea, hec] at hb ⊢
    letI := (q.stalkMap y').hom.toAlgebra
    haveI : Module.Flat (Y.presheaf.stalk (q y')) (Y'.presheaf.stalk y') := Flat.stalkMap q y'
    haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (q y')) (Y'.presheaf.stalk y')) :=
      (inferInstance : IsLocalHom (q.stalkMap y').hom)
    haveI := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (q y'))
      (B := Y'.presheaf.stalk y')
    have key : algebraMap _ (Y'.presheaf.stalk y') a ∈ (Ideal.span {c}).map (algebraMap _ (Y'.presheaf.stalk y')) := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton']
      refine ⟨b, SeparatedModels.stalkToField_injective M' y' ?_⟩
      show SeparatedModels.stalkToField M' y' (b * q.stalkMap y' c) = SeparatedModels.stalkToField M' y' (q.stalkMap y' a)
      rw [map_mul, hb, hc, hc, ← map_mul, div_mul_cancel₀ _ hne]
    rw [← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton'] at key
    obtain ⟨t, rfl⟩ := key
    refine ⟨t, ?_⟩
    rw [map_mul, mul_div_cancel_right₀ _ hne]
  · rintro ⟨a, rfl⟩
    exact ⟨q.stalkMap y' a, hc a⟩

end Foliation.Curves.GaloisCharts
