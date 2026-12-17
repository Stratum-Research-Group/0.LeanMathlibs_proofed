import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof
import Foliation.EquivariantResolution.DerivationSheaf

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

section Der
variable (k : Type u) [Field k] [CharZero k] {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L)

def derivationRestrictOfStable (δ : Derivation k L L) (hδ : ∀ a ∈ Dd, δ a ∈ Dd) : Derivation k Dd Dd where
  toFun d := ⟨δ d, hδ d d.2⟩
  map_add' a b := Subtype.ext (map_add δ (a : L) b)
  map_smul' c a := Subtype.ext (δ.map_smul c (a : L))
  map_one_eq_zero' := Subtype.ext δ.map_one_eq_zero
  leibniz' a b := Subtype.ext (by
    show δ ((a : L) * b) = (a : L) * δ b + (b : L) * δ a
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])

theorem sectionsAlgebraMap_specStructureMap_top (c : k) :
    Hironaka.sectionsAlgebraMap k (specStructureMap k Dd) ⊤ c = (Scheme.ΓSpecIso (.of Dd)).inv (algebraMap k Dd c) := by
  rw [← specStructureMap_appTop_algebraMap, Hironaka.sectionsAlgebraMap_eq]
  show ((Scheme.ΓSpecIso (.of k)).inv ≫ (specStructureMap k Dd).appLE ⊤ ((specStructureMap k Dd) ⁻¹ᵁ ⊤) le_rfl).hom c = _
  rw [Scheme.Hom.appLE_eq_app]
  rfl

noncomputable def derivationGlobalSectionsSpec (δ : Derivation k L L) (hδ : ∀ a ∈ Dd, δ a ∈ Dd) :
    letI := Hironaka.sectionsAlgebra k (specStructureMap k Dd) ⊤
    Derivation k Γ(Spec (.of Dd), ⊤) Γ(Spec (.of Dd), ⊤) :=
  letI := Hironaka.sectionsAlgebra k (specStructureMap k Dd) ⊤
  transportDerivation' (globalSectionsSpecEquiv' k Dd).symm (fun c => (sectionsAlgebraMap_specStructureMap_top k Dd c).symm) (derivationRestrictOfStable k Dd δ hδ)

theorem derivationGlobalSectionsSpec_apply (δ : Derivation k L L) (hδ : ∀ a ∈ Dd, δ a ∈ Dd) (d : Dd) :
    letI := Hironaka.sectionsAlgebra k (specStructureMap k Dd) ⊤
    derivationGlobalSectionsSpec k Dd δ hδ ((Scheme.ΓSpecIso (.of Dd)).inv d) = (Scheme.ΓSpecIso (.of Dd)).inv (derivationRestrictOfStable k Dd δ hδ d) := by
  letI := Hironaka.sectionsAlgebra k (specStructureMap k Dd) ⊤
  exact transportDerivation_apply' (globalSectionsSpecEquiv' k Dd).symm (fun c => (sectionsAlgebraMap_specStructureMap_top k Dd c).symm) (derivationRestrictOfStable k Dd δ hδ) d

end Der

section Chain
variable (R : Hironaka.ResolutionRule.{u}) (k : Type u) [Field k] [CharZero k] {L : Type u} [Field L] [Algebra k L]
  (Dd : Subalgebra k L) (hD : Dd.FG)

theorem exists_schemeDerivation_spec_of_derivation (δ : Derivation k L L) (hδ : ∀ a ∈ Dd, δ a ∈ Dd) :
    ∃ θ : SchemeDerivation k (Spec (.of Dd)) (specStructureMap k Dd),
      ∀ d : Dd, θ.der ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of Dd)).inv d) =
        (Scheme.ΓSpecIso (.of Dd)).inv (derivationRestrictOfStable k Dd δ hδ d) := by
  letI := Hironaka.sectionsAlgebra k (specStructureMap k Dd) ⊤
  obtain ⟨θ, hθ, -⟩ := EquivariantResolution.existsUniqueDerExtOfAffine k (Spec (.of Dd)) (specStructureMap k Dd) (⇑(derivationGlobalSectionsSpec k Dd δ hδ)) ⟨derivationGlobalSectionsSpec k Dd δ hδ, rfl⟩
  refine ⟨θ, fun d => ?_⟩
  rw [hθ]
  exact derivationGlobalSectionsSpec_apply k Dd δ hδ d

theorem blowupSeq_structMap_zero {X : Scheme.{u}} (s : Hironaka.BlowupSeq X) : s.structMap 0 = s.isoZero.hom := by
  simp [Hironaka.BlowupSeq.structMap, Hironaka.BlowupSeq.down]

theorem schemeDerivation_isLift_congr {X Y : Scheme.{u}} {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of k)}
    {θ : SchemeDerivation k X p} {θ' : SchemeDerivation k Y q} {π π' : Y ⟶ X} (e : π = π')
    (h : θ'.IsLift π θ) : θ'.IsLift π' θ := by
  subst e; exact h

theorem exists_schemeDerivation_lift_resolutionTop (hR : IsFunctorialEquivariantResolutionRule R) (hIC : IsIntegrallyClosed Dd)
    (θ : SchemeDerivation k (Spec (.of Dd)) (specStructureMap k Dd)) :
    ∃ θt : SchemeDerivation k (ruleResolutionSeq R k Dd hD).top ((ruleResolutionSeq R k Dd hD).topMap ≫ specStructureMap k Dd),
      θt.IsLift (ruleResolutionSeq R k Dd hD).topMap θ := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  obtain ⟨θs, h0, hs⟩ := hR.2.2.2 k (Spec (.of Dd)) (specStructureMap k Dd) (spec_stalks_normal Dd) θ
  have key : ∀ i, i ≤ (ruleResolutionSeq R k Dd hD).length → (θs i).IsLift ((ruleResolutionSeq R k Dd hD).structMap i) θ := by
    intro i
    induction i with
    | zero =>
      intro _
      exact schemeDerivation_isLift_congr k (blowupSeq_structMap_zero (ruleResolutionSeq R k Dd hD)).symm h0
    | succ i ih =>
      intro hi
      have e : (ruleResolutionSeq R k Dd hD).structMap (i + 1) =
          (ruleResolutionSeq R k Dd hD).blowupMap i ≫ (ruleResolutionSeq R k Dd hD).structMap i :=
        ((ruleResolutionSeq R k Dd hD).structMap_down (Nat.le_succ i)).symm
      rw [e]
      exact EquivariantResolution.derivationLiftComp k _ _ _ _ _ _ _ _ θ (θs i) (θs (i + 1)) (ih (Nat.le_of_succ_le hi)) (hs i hi).2
  exact ⟨θs _, key _ le_rfl⟩

end Chain

section Field
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] (hF : HasFractionField k Dd)

noncomputable def sectionsToField (V : (ruleResolutionSeq R k Dd hD).top.Opens) [Nonempty V] : Γ((ruleResolutionSeq R k Dd hD).top, V) →+* L :=
  (functionFieldTopToField R hR k Dd hD hF).comp ((ruleResolutionSeq R k Dd hD).top.germToFunctionField V).hom

theorem sectionsToField_injective (V : (ruleResolutionSeq R k Dd hD).top.Opens) [Nonempty V] : Function.Injective (sectionsToField R hR k Dd hD hF V) :=
  (functionFieldTopToField R hR k Dd hD hF).injective.comp ((ruleResolutionSeq R k Dd hD).top.germToFunctionField_injective V)

theorem sectionsToField_appLE_base (V : (ruleResolutionSeq R k Dd hD).top.Opens) [Nonempty V]
    (h : V ≤ (ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens)) (d : Dd) :
    sectionsToField R hR k Dd hD hF V (((ruleResolutionSeq R k Dd hD).topMap.appLE ⊤ V h).hom ((Scheme.ΓSpecIso (.of Dd)).inv d)) = d := by
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty ((ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  have e1 : ((ruleResolutionSeq R k Dd hD).top.germToFunctionField V).hom
      (((ruleResolutionSeq R k Dd hD).topMap.appLE ⊤ V h).hom ((Scheme.ΓSpecIso (.of Dd)).inv d)) =
      ((ruleResolutionSeq R k Dd hD).top.germToFunctionField ((ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ ⊤)).hom
        (((ruleResolutionSeq R k Dd hD).topMap.app ⊤).hom ((Scheme.ΓSpecIso (.of Dd)).inv d)) := by
    rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  show functionFieldTopToField R hR k Dd hD hF _ = _
  rw [e1]
  exact functionFieldTopToField_germ R hR k Dd hD hF d

theorem sectionsToField_lift_derivation_eq (δ : Derivation k L L) (hδ : ∀ a ∈ Dd, δ a ∈ Dd)
    (θ : SchemeDerivation k (Spec (.of Dd)) (specStructureMap k Dd))
    (hθ : ∀ d : Dd, θ.der ⟨⊤, isAffineOpen_top _⟩ ((Scheme.ΓSpecIso (.of Dd)).inv d) =
        (Scheme.ΓSpecIso (.of Dd)).inv (derivationRestrictOfStable k Dd δ hδ d))
    (θt : SchemeDerivation k (ruleResolutionSeq R k Dd hD).top ((ruleResolutionSeq R k Dd hD).topMap ≫ specStructureMap k Dd))
    (hθt : θt.IsLift (ruleResolutionSeq R k Dd hD).topMap θ) (V : (ruleResolutionSeq R k Dd hD).top.affineOpens) [Nonempty V.1]
    (a : Γ((ruleResolutionSeq R k Dd hD).top, V.1)) :
    δ (sectionsToField R hR k Dd hD hF V.1 a) = sectionsToField R hR k Dd hD hF V.1 (θt.der V a) := by
  have h : V.1 ≤ (ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens) := fun _ _ => trivial
  let ι := sectionsToField R hR k Dd hD hF V.1
  let pull : Dd → Γ((ruleResolutionSeq R k Dd hD).top, V.1) := fun d =>
    ((ruleResolutionSeq R k Dd hD).topMap.appLE ⊤ V.1 h).hom ((Scheme.ΓSpecIso (.of Dd)).inv d)
  have hpull : ∀ d, ι (pull d) = d := fun d => sectionsToField_appLE_base R hR k Dd hD hF V.1 h d
  have hder : ∀ d : Dd, ι (θt.der V (pull d)) = δ d := by
    intro d
    have := hθt ⟨⊤, isAffineOpen_top _⟩ V h ((Scheme.ΓSpecIso (.of Dd)).inv d)
    show ι (θt.der V (pull d)) = δ d
    rw [show pull d = ((ruleResolutionSeq R k Dd hD).topMap.appLE ⊤ V.1 h).hom ((Scheme.ΓSpecIso (.of Dd)).inv d) from rfl,
      this, hθ d, hpull]
    rfl
  obtain ⟨p, hp, q, hq, hq0, hpq⟩ := hF (ι a)
  have hmul : a * pull ⟨q, hq⟩ = pull ⟨p, hp⟩ := by
    apply sectionsToField_injective R hR k Dd hD hF V.1
    show ι (a * pull ⟨q, hq⟩) = ι (pull ⟨p, hp⟩)
    rw [map_mul, hpull, hpull, hpq]
    exact div_mul_cancel₀ _ hq0
  letI := Hironaka.sectionsAlgebra k ((ruleResolutionSeq R k Dd hD).topMap ≫ specStructureMap k Dd) V.1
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

end Field

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem resolutionLocalRingsDerivationStable : ResolutionLocalRingsDerivationStable.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF hI δ hδ O hO z hz
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  obtain ⟨θ, hθ⟩ := exists_schemeDerivation_spec_of_derivation k Dd δ hδ
  obtain ⟨θt, hθt⟩ := exists_schemeDerivation_lift_resolutionTop R k Dd hD hR hI θ
  obtain ⟨y, rfl⟩ := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O).1 hO
  have hz' : z ∈ ((resolutionTopModel R hR.1 k Dd hD hF).stalkSubalgebra y : Set L) := hz
  show δ z ∈ ((resolutionTopModel R hR.1 k Dd hD hF).stalkSubalgebra y : Set L)
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range] at hz' ⊢
  obtain ⟨t, rfl⟩ := hz'
  obtain ⟨W, hyW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (ruleResolutionSeq R k Dd hD).top.presheaf t
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
    (ruleResolutionSeq R k Dd hD).top.isBasis_affineOpens.exists_subset_of_mem_open hyW W.isOpen
  haveI : Nonempty V := ⟨⟨y, hyV⟩⟩
  let s' := ((ruleResolutionSeq R k Dd hD).top.presheaf.map (homOfLE hVW).op).hom s
  have hgerm : (ruleResolutionSeq R k Dd hD).top.presheaf.germ W y hyW s = (ruleResolutionSeq R k Dd hD).top.presheaf.germ V y hyV s' :=
    (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  have hev : ∀ b : Γ((ruleResolutionSeq R k Dd hD).top, V),
      SeparatedModels.stalkToField (resolutionTopModel R hR.1 k Dd hD hF) y ((ruleResolutionSeq R k Dd hD).top.presheaf.germ V y hyV b) =
        sectionsToField R hR.1 k Dd hD hF V b := by
    intro b
    show functionFieldTopToField R hR.1 k Dd hD hF ((stalkToFunctionField y).hom _) = _
    rw [stalkToFunctionField_germ_eq_germToFunctionField]
    rfl
  rw [hgerm, hev]
  refine ⟨(ruleResolutionSeq R k Dd hD).top.presheaf.germ V y hyV (θt.der ⟨V, hV⟩ s'), ?_⟩
  rw [hev]
  exact (sectionsToField_lift_derivation_eq R hR.1 k Dd hD hF δ hδ θ hθ θt hθt ⟨V, hV⟩ s').symm

end Foliation.Curves.GaloisCharts
