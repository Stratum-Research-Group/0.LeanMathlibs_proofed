import Foliation.AllRanks.Global.Assembly.ChartSectionRingStability

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem blowupSeq_down_self {X : Scheme.{u}} (s : Hironaka.BlowupSeq X) {i : ℕ} (h : i ≤ i) : s.down h = 𝟙 _ := by
  unfold Hironaka.BlowupSeq.down
  rw [Subsingleton.elim (homOfLE h) (𝟙 _), op_id, CategoryTheory.Functor.map_id]

theorem blowupSeq_pullback_lift_isIso_of_isLocallyGeneratedByNonZeroDivisor {X : Scheme.{u}} (s : Hironaka.BlowupSeq X) (φ : X ⟶ X) [IsIso φ] (m : ℕ) (hm : m = s.length)
    (E : s.top ≅ pullback φ (s.structMap m)) (hE : E.hom ≫ pullback.fst φ (s.structMap m) = s.topMap)
    (hle : s.length ≤ m) :
    IsIso (E.hom ≫ pullback.snd φ (s.structMap m) ≫ s.down hle) ∧
      (E.hom ≫ pullback.snd φ (s.structMap m) ≫ s.down hle) ≫ s.topMap = s.topMap ≫ φ := by
  subst hm
  rw [blowupSeq_down_self, Category.comp_id]
  refine ⟨inferInstance, ?_⟩
  change (E.hom ≫ pullback.snd φ (s.structMap s.length)) ≫ s.structMap s.length = s.topMap ≫ φ
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, hE]

theorem forall_eq_of_map_eq_self {α : Type*} (g : α → α) : ∀ l : List α, l = l.map g → ∀ a ∈ l, g a = a
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1.symm
    · exact forall_eq_of_map_eq_self g l h.2 a ha

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

theorem exists_blowup_lift_of_automorphism (hSm : Hironaka.IsSmoothOfRelDimFunctorial R) (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (hu : ∃ u ∈ D, σ (f : E) = u * f) :
    ∃ τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top,
      τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ ∧
      ∀ Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors, Dv.comap τ.hom = Dv := by
  obtain ⟨τ1, hτ1⟩ := Curves.GaloisCharts.exists_resolutionTop_lift_of_algEquiv R k D hD hSm σ hσ
  obtain ⟨u, huD, hfu⟩ := hu
  haveI : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).1 hD
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  have hunit : IsUnit (⟨u, huD⟩ : D) :=
    isUnit_of_ringEquiv_apply_eq_mul (Curves.GaloisCharts.restrictAlgEquivOfMapEq D σ hσ) f ⟨u, huD⟩ hf (Subtype.ext hfu)
  have hIeq : ((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap τ1.hom = (principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap := by
    rw [← Scheme.IdealSheafData.comap_comp, hτ1, Scheme.IdealSheafData.comap_comp,
      principalIdealSheaf_comap_specAut k D f σ hσ ⟨u, huD⟩ hfu hunit]
  haveI := Curves.GaloisCharts.locallyOfFiniteType_specStructureMap k D hD
  haveI := specResolutionSeq_smooth R hR k D hD
  haveI := specResolutionSeq_isProper R hR k D hD
  have hp : τ1.hom ≫ ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) = (specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D := by
    rw [← Category.assoc, hτ1, Category.assoc, Curves.GaloisCharts.specRestrictAlgEquiv_comp_specStructureMap]
  have hI' : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (((principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap).comap τ1.hom) :=
    by rw [hIeq]; exact specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf
  have hpb := hP.pullback_etale k (specResolutionSeq R k D hD).top (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D)
    ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) τ1.hom hp _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf) hI'
  have key : ∀ (J : (specResolutionSeq R k D hD).top.IdealSheafData) (hJ : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor J),
      J = (principalIdealSheaf k D f).comap (specResolutionSeq R k D hD).topMap →
      IsPullbackOutput τ1.hom (P k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) J hJ)
        (P k (specResolutionSeq R k D hD).top ((specResolutionSeq R k D hD).topMap ≫ Curves.GaloisCharts.specStructureMap k D) _ (specResolutionSeq_principalIdealSheaf_isEffectiveCartier R hR k D hD f hf)) →
      IsPullbackOutput τ1.hom (principalizationOfResolvedSpec R hR P k D hD f hf) (principalizationOfResolvedSpec R hR P k D hD f hf) := by
    rintro J hJ rfl h
    exact h
  obtain ⟨r, e, hr, -, -, -, hfst, -, -, hdiv⟩ := key _ hI' hIeq hpb
  obtain ⟨hiso, hτ2⟩ := blowupSeq_pullback_lift_isIso_of_isLocallyGeneratedByNonZeroDivisor (principalizationOfResolvedSpec R hR P k D hD f hf).seq τ1.hom _ hr (e _ le_rfl) (hfst _ le_rfl) hr.ge
  set q := (e _ le_rfl).hom ≫ pullback.snd τ1.hom ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.structMap
    (r (principalizationOfResolvedSpec R hR P k D hD f hf).seq.length)) ≫ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.down hr.ge with hq
  haveI := hiso
  refine ⟨asIso q, ?_, ?_⟩
  · show q ≫ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap =
      ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap ≫ (specResolutionSeq R k D hD).topMap) ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ
    rw [← Category.assoc, hτ2, Category.assoc, hτ1, Category.assoc]
  · have hne : ∀ D' ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors, D'.comap q ≠ ⊤ := by
      intro D' hD'
      rw [ne_top_iff_support_nonempty]
      obtain ⟨x, hx⟩ := (ne_top_iff_support_nonempty D').1
        ((principalizationOfResolvedSpec_good R hR P k D hD f hf hP).divisor_ne_top D' hD')
      refine ⟨(inv q) x, ?_⟩
      rw [Scheme.IdealSheafData.support_comap]
      show q ((inv q) x) ∈ D'.support
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      exact hx
    have hdiv' : (principalizationOfResolvedSpec R hR P k D hD f hf).divisors = (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.map fun D' => D'.comap q := by
      refine hdiv.trans (List.filter_eq_self.2 ?_)
      intro a ha
      obtain ⟨D', hD', rfl⟩ := List.mem_map.1 ha
      simpa using hne D' hD'
    intro Dv hDv
    exact forall_eq_of_map_eq_self (fun D' => D'.comap q) _ hdiv' Dv hDv

theorem stalkImage_blowupLift_eq_inv (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) :
    principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage (τ.hom y) =
                                           σ.symm '' (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y) := by
  rw [← image_stalkImage_principalizationOfResolvedSpec_iso R hR P k D hD f hf hP σ hσ τ hτ y, Set.image_image]
  simp

theorem blowupLift_congr (σ ρ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D) (hρ : D.map ρ.toAlgHom = D)
    (τ τ' : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    (hτ' : τ'.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D ρ hρ)
    (heq : ∀ z ∈ D, σ.symm z = ρ.symm z) (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) : τ.hom y = τ'.hom y := by
  apply point_eq_of_stalk_image_eq R hR P k D hD f hf hP
  rw [stalkImage_blowupLift_eq_inv R hR P k D hD f hf hP σ hσ τ hτ, stalkImage_blowupLift_eq_inv R hR P k D hD f hf hP ρ hρ τ' hτ']
  apply Set.image_congr
  rintro _ ⟨w, -, rfl⟩
  obtain ⟨a, ha, b, hb, -, hab⟩ := principalizedSpecFunctionFieldEmbedding_exists_div R hR P k D hD f hf hP w
  rw [hab, map_div₀, map_div₀, heq a ha, heq b hb]

theorem blowupLift_comp (σ ρ π : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D) (hρ : D.map ρ.toAlgHom = D)
    (hπ : D.map π.toAlgHom = D) (hπσρ : ∀ z, π z = ρ (σ z))
    (τσ τρ τπ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτσ : τσ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    (hτρ : τρ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D ρ hρ)
    (hτπ : τπ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D π hπ)
    (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) : τσ.hom (τρ.hom y) = τπ.hom y := by
  apply point_eq_of_stalk_image_eq R hR P k D hD f hf hP
  rw [stalkImage_blowupLift_eq_inv R hR P k D hD f hf hP σ hσ τσ hτσ, stalkImage_blowupLift_eq_inv R hR P k D hD f hf hP ρ hρ τρ hτρ,
    stalkImage_blowupLift_eq_inv R hR P k D hD f hf hP π hπ τπ hτπ, Set.image_image]
  apply Set.image_congr
  intro z _
  apply π.injective
  rw [AlgEquiv.apply_symm_apply, hπσρ, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem blowupLift_id (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D) (hid : ∀ z, σ z = z)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hτ : τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ)
    (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) : τ.hom y = y := by
  apply point_eq_of_stalk_image_eq R hR P k D hD f hf hP
  rw [stalkImage_blowupLift_eq_inv R hR P k D hD f hf hP σ hσ τ hτ]
  conv_rhs => rw [← Set.image_id (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP '' Curves.GaloisCharts.stalkImage y)]
  apply Set.image_congr
  intro z _
  apply σ.injective
  rw [AlgEquiv.apply_symm_apply, hid]
  rfl

theorem exists_stable_affine_of_orbit {G : Type u} [Group G] (τ : G → ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top))
    (hcomp : ∀ σ ρ y, (τ σ).hom ((τ ρ).hom y) = (τ (ρ * σ)).hom y) (hone : ∀ y, (τ 1).hom y = y)
    (hfin : (Set.range fun σ => ((τ σ).hom : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)).Finite)
    (U : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hU : IsAffineOpen U) (y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)
    (hyU : ∀ σ, (τ σ).hom y ∈ U) :
    ∃ V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens, IsAffineOpen V ∧ y ∈ V ∧ V ≤ U ∧ ∀ ρ, (τ ρ).hom ⁻¹ᵁ V = V := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  haveI : IsSeparated (principalizedSpecModel R hR P k D hD f hf hP).s := (principalizedSpecModel R hR P k D hD f hf hP).sep
  set F : G → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens := fun σ => (τ σ).hom ⁻¹ᵁ U with hF
  have hFfin : (Set.range F).Finite := by
    have h1 : (SetLike.coe '' Set.range F) =
        (fun g : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top => g ⁻¹' (U : Set _)) ''
          (Set.range fun σ => ((τ σ).hom : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)) := by
      rw [← Set.range_comp, ← Set.range_comp]
      rfl
    have h2 := hfin.image (fun g : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top =>
      g ⁻¹' (U : Set _))
    rw [← h1] at h2
    exact Set.Finite.of_finite_image h2 (SetLike.coe_injective.injOn)
  haveI : Finite (Set.range F) := hFfin.to_subtype
  haveI : Nonempty (Set.range F) := ⟨⟨F 1, 1, rfl⟩⟩
  have hmem : ∀ z, z ∈ (⨅ i : Set.range F, (i : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens)) ↔
      ∀ σ, (τ σ).hom z ∈ U := by
    intro z
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf, Set.mem_iInter]
    constructor
    · intro h σ
      exact h ⟨F σ, σ, rfl⟩
    · rintro h ⟨_, σ, rfl⟩
      exact h σ
  have hA : ∀ i : Set.range F, IsAffineOpen (i : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) := by
    rintro ⟨_, σ, rfl⟩
    exact hU.preimage (τ σ).hom
  refine ⟨⨅ i : Set.range F, (i : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens),
    Curves.GaloisCharts.isAffineOpen_iInf_of_isSeparated (principalizedSpecModel R hR P k D hD f hf hP).s hA, (hmem y).2 hyU, ?_, ?_⟩
  · intro z hz
    have := (hmem z).1 hz 1
    rwa [hone] at this
  · intro ρ
    ext z
    show (τ ρ).hom z ∈ (⨅ i : Set.range F, (i : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens)) ↔
      z ∈ (⨅ i : Set.range F, (i : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens))
    rw [hmem, hmem]
    constructor
    · intro h σ
      have e := hcomp (ρ⁻¹ * σ) ρ z
      rw [mul_inv_cancel_left] at e
      rw [← e]
      exact h _
    · intro h σ
      rw [hcomp]
      exact h _

end

end Foliation.AllRanks.Global.Assembly
