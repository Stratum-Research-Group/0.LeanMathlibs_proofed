import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecIsoOffDivisor
import Foliation.Curves.GaloisCharts.ResolutionDerivationStability
import Foliation.EquivariantResolution.PreservedIdealSheaf
import Foliation.EquivariantResolution.LiftIsoFamilies

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (f : D)

theorem schemeDerivation_preserves_principalIdealSheaf (δ : Derivation k E E) (hδ : ∀ a ∈ D, δ a ∈ D) (hu : ∃ u ∈ D, δ (f : E) = u * f)
    (θ : SchemeDerivation k (Spec (.of D)) (Curves.GaloisCharts.specStructureMap k D))
    (hθ : ∀ d : D, θ.der ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of D)).inv d) =
        (Scheme.ΓSpecIso (.of D)).inv (Curves.GaloisCharts.derivationRestrictOfStable k D δ hδ d)) :
    θ.Preserves (principalIdealSheaf k D f) := by
  obtain ⟨u, huD, hfu⟩ := hu
  apply EquivariantResolution.preserves_of_locally_preservesOnAffine
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, ?_⟩
  intro a ha
  have hI : (principalIdealSheaf k D f).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {(Scheme.ΓSpecIso (.of D)).inv f} :=
    Scheme.IdealSheafData.ofIdealTop_ideal_top _
  rw [hI] at ha ⊢
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  letI := Hironaka.sectionsAlgebra k (Curves.GaloisCharts.specStructureMap k D) (⊤ : (Spec (.of D)).Opens)
  obtain ⟨D', hD'⟩ := θ.isDerivation ⟨⊤, isAffineOpen_top _⟩
  have hδf : Curves.GaloisCharts.derivationRestrictOfStable k D δ hδ f = ⟨u, huD⟩ * f := Subtype.ext hfu
  have hθf : θ.der ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of D)).inv f) =
      (Scheme.ΓSpecIso (.of D)).inv ⟨u, huD⟩ * (Scheme.ΓSpecIso (.of D)).inv f := by
    rw [hθ, hδf, map_mul]
  rw [← hD', D'.leibniz, hD', hθf, smul_eq_mul, smul_eq_mul]
  apply Ideal.mem_span_singleton'.2
  exact ⟨c * (Scheme.ΓSpecIso (.of D)).inv ⟨u, huD⟩ + θ.der ⟨⊤, isAffineOpen_top _⟩ c, by ring⟩

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

noncomputable def principalizedSpecSectionsEmbedding (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) [Nonempty V] :
    Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V) →+* E :=
  (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).comp ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField V).hom

theorem principalizedSpecSectionsEmbedding_injective (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) [Nonempty V] :
    Function.Injective (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V) :=
  (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).injective.comp ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField_injective V)

theorem principalizedSpecSectionsEmbedding_appLE (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) [Nonempty V]
    (h : V ≤ (principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens)) (d : D) :
    principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (((principalizedSpecToSpec R hR P k D hD f hf).appLE ⊤ V h).hom ((Scheme.ΓSpecIso (.of D)).inv d)) = d := by
  haveI : Nonempty (⊤ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty ((principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  have e1 : ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField V).hom
      (((principalizedSpecToSpec R hR P k D hD f hf).appLE ⊤ V h).hom ((Scheme.ΓSpecIso (.of D)).inv d)) =
      ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.germToFunctionField ((principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ ⊤)).hom
        (((principalizedSpecToSpec R hR P k D hD f hf).app ⊤).hom ((Scheme.ΓSpecIso (.of D)).inv d)) := by
    rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  show principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP _ = _
  rw [e1]
  exact principalizedSpecFunctionFieldEmbedding_germ R hR P k D hD f hf hP d

theorem liftedSchemeDerivation_agrees_principalizationOfResolvedSpec (δ : Derivation k E E) (hδ : ∀ a ∈ D, δ a ∈ D)
    (θ : SchemeDerivation k (Spec (.of D)) (Curves.GaloisCharts.specStructureMap k D))
    (hθ : ∀ d : D, θ.der ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of D)).inv d) =
        (Scheme.ΓSpecIso (.of D)).inv (Curves.GaloisCharts.derivationRestrictOfStable k D δ hδ d))
    (θt : SchemeDerivation k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top (principalizedSpecStructureMap R hR P k D hD f hf))
    (hθt : θt.IsLift (principalizedSpecToSpec R hR P k D hD f hf) θ) (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.affineOpens) [Nonempty V.1]
    (a : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V.1)) :
    δ (principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V.1 a) = principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V.1 (θt.der V a) := by
  have h : V.1 ≤ (principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens) := fun _ _ => trivial
  let ι := principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V.1
  let pull : D → Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V.1) := fun d =>
    ((principalizedSpecToSpec R hR P k D hD f hf).appLE ⊤ V.1 h).hom ((Scheme.ΓSpecIso (.of D)).inv d)
  have hpull : ∀ d, ι (pull d) = d := fun d => principalizedSpecSectionsEmbedding_appLE R hR P k D hD f hf hP V.1 h d
  have hder : ∀ d : D, ι (θt.der V (pull d)) = δ d := by
    intro d
    have := hθt ⟨⊤, isAffineOpen_top _⟩ V h ((Scheme.ΓSpecIso (.of D)).inv d)
    show ι (θt.der V (pull d)) = δ d
    rw [show pull d = ((principalizedSpecToSpec R hR P k D hD f hf).appLE ⊤ V.1 h).hom ((Scheme.ΓSpecIso (.of D)).inv d) from rfl,
      this, hθ d, hpull]
    rfl
  obtain ⟨p, hp, q, hq, hq0, hpq⟩ : ∃ p ∈ D, ∃ q ∈ D, q ≠ 0 ∧ ι a = p / q :=
    principalizedSpecFunctionFieldEmbedding_exists_div R hR P k D hD f hf hP _
  have hmul : a * pull ⟨q, hq⟩ = pull ⟨p, hp⟩ := by
    apply principalizedSpecSectionsEmbedding_injective R hR P k D hD f hf hP V.1
    show ι (a * pull ⟨q, hq⟩) = ι (pull ⟨p, hp⟩)
    rw [map_mul, hpull, hpull, hpq]
    exact div_mul_cancel₀ _ hq0
  letI := Hironaka.sectionsAlgebra k (principalizedSpecStructureMap R hR P k D hD f hf) V.1
  obtain ⟨D', hD'⟩ := θt.isDerivation V
  have hl := D'.leibniz a (pull ⟨q, hq⟩)
  rw [hmul, hD'] at hl
  have hl2 := congrArg ι hl
  simp only [smul_eq_mul, map_add, map_mul] at hl2
  rw [hder, hder, hpull] at hl2
  have hl3 : δ p = p / q * δ q + q * ι (θt.der V a) := by rw [← hpq]; exact hl2
  have hδp : δ p = p / q * δ q + q * δ (p / q) := by
    have := δ.leibniz (p / q) q
    rw [div_mul_cancel₀ _ hq0, smul_eq_mul, smul_eq_mul] at this
    rw [this]
  have h4 := add_left_cancel (hδp.symm.trans hl3)
  show δ (ι a) = ι (θt.der V a)
  rw [hpq]
  exact mul_left_cancel₀ hq0 h4

theorem derivation_mem_of_mem_principalizedResolutionLocalRings (hG : Curves.GaloisCharts.IsFunctorialEquivariantResolutionRule R) (hIC : IsIntegrallyClosed D) (δ : Derivation k E E) (hδ : ∀ a ∈ D, δ a ∈ D)
    (hu : ∃ u ∈ D, δ (f : E) = u * f) (O : Subalgebra k E) (hO : O ∈ principalizedResolutionLocalRings R P k D hD f)
    (z : E) (hz : z ∈ O) : δ z ∈ O := by
  obtain ⟨θ, hθ⟩ := Curves.GaloisCharts.exists_schemeDerivation_spec_of_derivation k D δ hδ
  obtain ⟨θ1, hθ1⟩ := Curves.GaloisCharts.exists_schemeDerivation_lift_resolutionTop R k D hD hG hIC θ
  have hpres : θ1.Preserves ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap) :=
    EquivariantResolution.preserves_comap_of_isLift hθ1 (schemeDerivation_preserves_principalIdealSheaf k D f δ hδ hu θ hθ)
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := specResolutionSeq_smooth R hR k D hD
  haveI := specResolutionSeq_isProper R hR k D hD
  obtain ⟨θ2, hθ2, -⟩ := hP.derivationLifts k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D)
    ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap) (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf) θ1 hpres
  let θ2' : SchemeDerivation k (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top (principalizedSpecStructureMap R hR P k D hD f hf) := θ2
  have hlift : θ2'.IsLift (principalizedSpecToSpec R hR P k D hD f hf) θ := EquivariantResolution.isLift_comp_of_isLift hθ2 hθ1
  obtain ⟨y, hy⟩ := (mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O).1 hO
  have hz' : z ∈ (O : Set E) := hz
  show δ z ∈ (O : Set E)
  rw [hy, ← principalizedSpecStalkEmbedding_range] at hz' ⊢
  obtain ⟨t, rfl⟩ := hz'
  obtain ⟨W, hyW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf t
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.isBasis_affineOpens.exists_subset_of_mem_open hyW W.isOpen
  haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
  let s' := ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hVW).op).hom s
  have hgerm : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.germ W y hyW s =
      (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.germ V y hyV s' :=
    (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have hev : ∀ b : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V),
      principalizedSpecStalkEmbedding R hR P k D hD f hf hP y ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.germ V y hyV b) =
        principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V b := by
    intro b
    show principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP ((stalkToFunctionField y).hom _) = _
    rw [Curves.GaloisCharts.stalkToFunctionField_germ_eq_germToFunctionField]
    rfl
  rw [hgerm, hev]
  refine ⟨(principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.germ V y hyV (θ2'.der ⟨V, hV⟩ s'), ?_⟩
  rw [hev]
  exact (liftedSchemeDerivation_agrees_principalizationOfResolvedSpec R hR P k D hD f hf hP δ hδ θ hθ θ2' hlift ⟨V, hV⟩ s').symm

end

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsDerivationStable : ResolvedLocalRingsDerivationStable.{u} := by
  intro R hR P hP k E _ _ _ _ _ K _ D hD hIC _ f hf _ δ hδ hu O hO z hz
  haveI := specResolutionSeq_isIntegral R hR.1 k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR.1 P k D hD f hf hP
  exact derivation_mem_of_mem_principalizedResolutionLocalRings R hR.1 P k D hD f hf hP hR hIC δ hδ hu O hO z hz

theorem principalizedResolutionProperties_of_autStable_smoothStableCover (h6 : ResolvedLocalRingsAutStable.{u}) (h7 : ResolvedLocalRingsSmoothStableCover.{u}) : PrincipalizedResolutionProperties.{u} :=
  principalizedResolutionProperties_of_clauses resolvedLocalRingsContainBase resolvedLocalRingsInFractionField resolvedLocalRingsSeparated resolvedLocalRingsComplete resolvedLocalRingsRegular resolvedLocalRingsIsoOffDivisor
    resolvedLocalRingsDerivationStable h6 h7

end Foliation.AllRanks.Global.Assembly
