import Foliation.AllRanks.Global.Assembly.ChartSectionRing

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem locSet_eq_of_ringEquiv {k F E : Type*} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]
    (e : F →+* E) (A : Subalgebra k F) (B : Subalgebra k E) (g : A ≃+* B) (hg : ∀ a, (g a : E) = e a)
    (Q : Ideal B) : localizationSet k B Q = e '' localizationSet k A (Q.comap g.toRingHom) := by
  ext z
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨a', rfl⟩ := g.surjective a
    obtain ⟨b', rfl⟩ := g.surjective b
    refine ⟨(a' : F) / b', ⟨a', b', hb, rfl⟩, ?_⟩
    rw [map_div₀, hg, hg]
  · rintro ⟨w, ⟨a, b, hb, rfl⟩, rfl⟩
    exact ⟨g a, g b, hb, by rw [map_div₀, hg, hg]⟩

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

theorem mem_openSectionsSubalgebra_of_eq (V W : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) (hW : W = V) [Nonempty W]
    (t : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, W)) :
    principalizedSpecSectionsEmbedding R hR P k D hD f hf hP W t ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h := by
  subst hW
  exact (mem_openSectionsSubalgebra R hR P k D hD f hf hP W h _).2 ⟨t, rfl⟩

theorem openSectionsSubalgebra_map_le_of_lift (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V)
    (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    (hVτ : τ.hom ⁻¹ᵁ V = V) (z : E) (hz : z ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h) :
    σ z ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h := by
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  obtain ⟨s, rfl⟩ := (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h z).1 hz
  have h' : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ τ.hom ⁻¹ᵁ V := by rw [hVτ]; exact h
  haveI : Nonempty (τ.hom ⁻¹ᵁ V) := ⟨⟨_, h'⟩⟩
  have hE := congrArg (fun g => g ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField V s))
    (principalizedSpecFunctionFieldEmbedding_comp_functionFieldMapOfGenericPoint R hR P k D hD f hf hP σ hσ τ hτ)
  simp only [RingHom.comp_apply] at hE
  rw [Curves.GaloisCharts.functionFieldMapOfGenericPoint_germ τ.hom (principalizationOfResolvedSpec_iso_genericPoint R hR P k D hD f hf hP τ) V s] at hE
  have key : σ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V s) = principalizedSpecSectionsEmbedding R hR P k D hD f hf hP (τ.hom ⁻¹ᵁ V) (τ.hom.app V s) :=
    hE.symm
  rw [key]
  exact mem_openSectionsSubalgebra_of_eq R hR P k D hD f hf hP V _ h hVτ _

theorem exists_logarithmic_schemeDerivation_lift (hG : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (hIC : IsIntegrallyClosed D) (δ : Derivation k E E)
    (hδ : ∀ a ∈ D, δ a ∈ D) (hu : ∃ u ∈ D, δ (f : E) = u * f) :
    ∃ θ : SchemeDerivation k (Spec (.of D)) (Curves.GaloisCharts.specStructureMap k D),
      (∀ d : D, θ.der ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of D)).inv d) =
        (Scheme.ΓSpecIso (.of D)).inv (Curves.GaloisCharts.derivationRestrictOfStable k D δ hδ d)) ∧
      ∃ θ2 : SchemeDerivation k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top (principalizedSpecStructureMap R hR P k D hD f hf),
        θ2.IsLift (principalizedSpecToSpec R hR P k D hD f hf) θ ∧ ∀ Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors, θ2.Preserves Dv := by
  obtain ⟨θ, hθ⟩ := Curves.GaloisCharts.exists_schemeDerivation_spec_of_derivation k D δ hδ
  obtain ⟨θ1, hθ1⟩ := Curves.GaloisCharts.exists_schemeDerivation_lift_resolutionTop R k D hD hG hIC θ
  have hpres : θ1.Preserves ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap) :=
    EquivariantResolution.preserves_comap_of_isLift hθ1 (schemeDerivation_preserves_principalIdealSheaf k D f δ hδ hu θ hθ)
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := specResolutionSeq_smooth R hR k D hD
  haveI := specResolutionSeq_isProper R hR k D hD
  obtain ⟨θ2, hθ2, hpD⟩ := hP.derivationLifts k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D)
    ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap) (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf) θ1 hpres
  let θ2' : SchemeDerivation k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top (principalizedSpecStructureMap R hR P k D hD f hf) := θ2
  have hlift : θ2'.IsLift (principalizedSpecToSpec R hR P k D hD f hf) θ := EquivariantResolution.isLift_comp_of_isLift hθ2 hθ1
  exact ⟨θ, hθ, θ2', hlift, hpD⟩

theorem derivation_mem_openSectionsSubalgebra (hG : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (hIC : IsIntegrallyClosed D) (δ : Derivation k E E)
    (hδ : ∀ a ∈ D, δ a ∈ D) (hu : ∃ u ∈ D, δ (f : E) = u * f)
    (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) (z : E) (hz : z ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h) :
    δ z ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h := by
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  obtain ⟨θ, hθ, θ2, hlift, -⟩ := exists_logarithmic_schemeDerivation_lift R hR P k D hD f hf hP hG hIC δ hδ hu
  obtain ⟨s, rfl⟩ := (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h z).1 hz
  haveI : Nonempty (⟨V, hV⟩ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.affineOpens).1 := ⟨⟨_, h⟩⟩
  rw [liftedSchemeDerivation_agrees_principalizationOfResolvedSpec R hR P k D hD f hf hP δ hδ θ hθ θ2 hlift ⟨V, hV⟩ s]
  exact (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h _).2 ⟨_, rfl⟩

theorem localGenerator_logarithmic (hG : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (hIC : IsIntegrallyClosed D) (δ : Derivation k E E)
    (hδ : ∀ a ∈ D, δ a ∈ D) (hu : ∃ u ∈ D, δ (f : E) = u * f)
    (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V)
    (Dv : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.IdealSheafData) (hDv : Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors)
    (s : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)) (hs : Dv.ideal ⟨V, hV⟩ = Ideal.span {s}) :
    haveI : Nonempty V := ⟨⟨_, h⟩⟩
    ∃ b ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h, δ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V s) = b * principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V s := by
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  obtain ⟨θ, hθ, θ2, hlift, hpres⟩ := exists_logarithmic_schemeDerivation_lift R hR P k D hD f hf hP hG hIC δ hδ hu
  haveI : Nonempty (⟨V, hV⟩ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.affineOpens).1 := ⟨⟨_, h⟩⟩
  have hmem : θ2.der ⟨V, hV⟩ s ∈ Dv.ideal ⟨V, hV⟩ :=
    hpres Dv hDv ⟨V, hV⟩ s (by rw [hs]; exact Ideal.subset_span rfl)
  rw [hs, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, hc⟩ := hmem
  refine ⟨principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V c, (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h _).2 ⟨c, rfl⟩, ?_⟩
  rw [liftedSchemeDerivation_agrees_principalizationOfResolvedSpec R hR P k D hD f hf hP δ hδ θ hθ θ2 hlift ⟨V, hV⟩ s]
  show principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (θ2.der ⟨V, hV⟩ s) = _
  rw [← hc, map_mul]

theorem exists_prime_localization_eq_stalk (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) (hy : y ∈ V) :
    ∃ Pr : Ideal (openSectionsSubalgebra R hR P k D hD f hf hP V h), Pr.IsPrime ∧
      principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y = localizationSet k (openSectionsSubalgebra R hR P k D hD f hf hP V h) Pr := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  set M := principalizedSpecModel R hR P k D hD f hf hP
  obtain ⟨p, hp, hpt⟩ := AffineCharts.stalkSubalgebra_mem_spec_chartSubalgebra M (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hV y hy
  have e1 : (M.stalkSubalgebra y : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField) = localizationSet k (AffineCharts.chartSubalgebra M V h) p := by
    rw [hpt]
    exact (Curves.GlobalStep.localizationSet_eq_localizationAt hp).symm
  rw [principalizedSpecModel_pt] at e1
  let gE : AffineCharts.chartSubalgebra M V h ≃+* openSectionsSubalgebra R hR P k D hD f hf hP V h :=
    ((AffineCharts.chartSubalgebra M V h).equivMapOfInjective (blowupFunctionFieldAlgHom R hR P k D hD f hf hP) (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).injective).toRingEquiv
  haveI : (p.comap gE.symm.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨p.comap gE.symm.toRingHom, inferInstance, ?_⟩
  rw [locSet_eq_of_ringEquiv (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) (AffineCharts.chartSubalgebra M V h) _ gE (fun _ => rfl), Ideal.comap_comap,
    RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.comap_id, e1]

theorem exists_point_stalk_eq_localization (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) (Pr : Ideal (openSectionsSubalgebra R hR P k D hD f hf hP V h))
    (hPr : Pr.IsPrime) :
    ∃ y, y ∈ V ∧ localizationSet k (openSectionsSubalgebra R hR P k D hD f hf hP V h) Pr = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  set M := principalizedSpecModel R hR P k D hD f hf hP
  let gE : AffineCharts.chartSubalgebra M V h ≃+* openSectionsSubalgebra R hR P k D hD f hf hP V h :=
    ((AffineCharts.chartSubalgebra M V h).equivMapOfInjective (blowupFunctionFieldAlgHom R hR P k D hD f hf hP) (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).injective).toRingEquiv
  haveI : (Pr.comap gE.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨x, hx, hxe⟩ := AffineCharts.exists_eq_stalkSubalgebra_of_mem_spec M (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hV h _
    ⟨Pr.comap gE.toRingHom, inferInstance, rfl⟩
  refine ⟨x, hx, ?_⟩
  have e1 : localizationSet k (AffineCharts.chartSubalgebra M V h) (Pr.comap gE.toRingHom) = Curves.GaloisCharts.stalkImage x := by
    rw [Curves.GlobalStep.localizationSet_eq_localizationAt inferInstance, hxe, principalizedSpecModel_pt]
  rw [locSet_eq_of_ringEquiv (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP) (AffineCharts.chartSubalgebra M V h) _ gE (fun _ => rfl), e1]

theorem point_eq_of_stalk_image_eq (y z : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (h : principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y = principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage z) : y = z := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  apply stalkSubalgebra_injective (principalizedSpecModel R hR P k D hD f hf hP)
  apply SetLike.coe_injective
  rw [principalizedSpecModel_pt, principalizedSpecModel_pt]
  exact (Set.image_injective.2 (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).injective) h

end

end Foliation.AllRanks.Global.Assembly
