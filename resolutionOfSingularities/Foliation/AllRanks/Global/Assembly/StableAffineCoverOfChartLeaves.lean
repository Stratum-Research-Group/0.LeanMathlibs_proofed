import Foliation.AllRanks.Global.Assembly.ChartLiftOrbit

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem map_eq_self_of_isAutomorphismStable (k : Type u) [Field k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E)
    (K : IntermediateField k E) (hS : IsAutomorphismStable K D) (σ : E ≃ₐ[K] E) :
    D.map (σ.restrictScalars k).toAlgHom = D := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact hS σ z hz
  · intro z hz
    exact ⟨σ.symm z, hS σ.symm z hz, σ.apply_symm_apply z⟩

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

noncomputable def sectionGenerator (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) {ι : Type*}
    (s : ι → Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)) (l : ι) : openSectionsSubalgebra R hR P k D hD f hf hP V h :=
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  ⟨principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V (s l), (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h _).2 ⟨s l, rfl⟩⟩

end

def PrincipalAffineNeighbourhoodExists : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
    (k : Type u) [Field k] [CharZero k] (E : Type u) [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG)
    (f : D) (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
    [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
    (U : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens), IsAffineOpen U →
    ∀ T : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, T.Finite → T ⊆ U →
    ∃ U' : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens, ∃ hU' : IsAffineOpen U', T ⊆ U' ∧ U' ≤ U ∧
      ∀ Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors,
        ∃ s : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, U'), Dv.ideal ⟨U', hU'⟩ = Ideal.span {s}

def BoundaryPrimeCriterionOnChart : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
    (k : Type u) [Field k] [CharZero k] (E : Type u) [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG)
    (f : D) (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
    [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
    (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V)
    (s : Fin (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.length → Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)),
    (∀ l, ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l).ideal ⟨V, hV⟩ = Ideal.span {s l}) →
    ∀ Q : Ideal (openSectionsSubalgebra R hR P k D hD f hf hP V h), Q.IsPrime →
      ((∃ a ∈ Q, (a : E) = (f : E)) ↔ ∃ l, sectionGenerator R hR P k D hD f hf hP V h s l ∈ Q)

def LiftPreservesBoundaryOnChart : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
    (k : Type u) [Field k] [CharZero k] (E : Type u) [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG)
    (f : D) (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
    [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
    (σ : E ≃ₐ[k] E) (hσ : D.map σ.toAlgHom = D)
    (τ : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ≅ (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top),
    τ.hom ≫ principalizedSpecToSpec R hR P k D hD f hf = principalizedSpecToSpec R hR P k D hD f hf ≫ Curves.GaloisCharts.specRestrictAlgEquiv D σ hσ →
    (∀ Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors, Dv.comap τ.hom = Dv) →
    ∀ (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
      (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V), τ.hom ⁻¹ᵁ V = V →
    ∀ s : Fin (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.length → Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V),
    (∀ l, ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l).ideal ⟨V, hV⟩ = Ideal.span {s l}) →
    ∀ l, ∃ w : openSectionsSubalgebra R hR P k D hD f hf hP V h, IsUnit w ∧
      σ (sectionGenerator R hR P k D hD f hf hP V h s l : E) = w * sectionGenerator R hR P k D hD f hf hP V h s l

def GeneratorsSncOnChart : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
    (k : Type u) [Field k] [CharZero k] (E : Type u) [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG)
    (f : D) (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
    [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
    (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V)
    (s : Fin (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.length → Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V)),
    (∀ l, ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l).ideal ⟨V, hV⟩ = Ideal.span {s l}) →
    ∀ p : Ideal (openSectionsSubalgebra R hR P k D hD f hf hP V h), p.IsMaximal →
      IsSncAt (sectionGenerator R hR P k D hD f hf hP V h s) p

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem resolvedLocalRingsSmoothStableCover_of_chartStatements (h1 : PrincipalAffineNeighbourhoodExists.{u}) (h2 : BoundaryPrimeCriterionOnChart.{u}) (h3 : LiftPreservesBoundaryOnChart.{u})
    (h4 : GeneratorsSncOnChart.{u}) : ResolvedLocalRingsSmoothStableCover.{u} := by
  intro R hG P hP k E _ _ _ _ _ K hK D hD hIC hS f hf hσf
  have hR := hG.1
  haveI := specResolutionSeq_isIntegral R hR k D hD
  haveI := principalizationOfResolvedSpec_isIntegral R hR P k D hD f hf hP
  have hmap : ∀ σ : E ≃ₐ[K] E, D.map (σ.restrictScalars k).toAlgHom = D := fun σ => map_eq_self_of_isAutomorphismStable k D K hS σ
  have hu : ∀ σ : E ≃ₐ[K] E, ∃ u ∈ D, (σ.restrictScalars k) (f : E) = u * f := fun σ => hσf σ
  choose τ hτ hdiv using fun σ : E ≃ₐ[K] E =>
    exists_blowup_lift_of_automorphism R hR P k D hD f hf hP hG.2.1 (σ.restrictScalars k) (hmap σ) (hu σ)
  have hcomp : ∀ (σ ρ : E ≃ₐ[K] E) y, (τ σ).hom ((τ ρ).hom y) = (τ (ρ * σ)).hom y := fun σ ρ y =>
    blowupLift_comp R hR P k D hD f hf hP (σ.restrictScalars k) (ρ.restrictScalars k) ((ρ * σ).restrictScalars k)
      (hmap σ) (hmap ρ) (hmap (ρ * σ)) (fun _ => rfl) (τ σ) (τ ρ) (τ (ρ * σ)) (hτ σ) (hτ ρ) (hτ (ρ * σ)) y
  have hone : ∀ y, (τ 1).hom y = y := fun y =>
    blowupLift_id R hR P k D hD f hf hP ((1 : E ≃ₐ[K] E).restrictScalars k) (hmap 1) (fun _ => rfl) (τ 1) (hτ 1) y
  have hfin : (Set.range fun σ : E ≃ₐ[K] E =>
      ((τ σ).hom : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top)).Finite := by
    obtain ⟨t0, ht0⟩ := id hD
    let ψ : (E ≃ₐ[K] E) → (t0 → E) := fun σ g => σ.symm g
    have hψfin : (Set.range ψ).Finite := by
      refine Set.Finite.subset (Set.Finite.pi (t := fun g : t0 => (minpoly K (g : E)).rootSet E)
        (fun g => Polynomial.rootSet_finite _ _)) ?_
      rintro _ ⟨σ, rfl⟩ g -
      have hint : _root_.IsIntegral K (g : E) := (hK.isAlgebraic (g : E)).isIntegral
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have := Polynomial.aeval_algHom_apply (σ.symm : E →ₐ[K] E) (g : E) (minpoly K (g : E))
      rw [minpoly.aeval, map_zero] at this
      exact this
    have hdet : ∀ σ ρ : E ≃ₐ[K] E, ψ σ = ψ ρ →
        ((τ σ).hom : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top) = (τ ρ).hom := by
      intro σ ρ hσρ
      funext y
      refine blowupLift_congr R hR P k D hD f hf hP _ _ (hmap σ) (hmap ρ) (τ σ) (τ ρ) (hτ σ) (hτ ρ) ?_ y
      intro z hz
      rw [← ht0] at hz
      have hle : Algebra.adjoin k (t0 : Set E) ≤ AlgHom.equalizer ((σ.restrictScalars k).symm : E →ₐ[k] E)
          ((ρ.restrictScalars k).symm : E →ₐ[k] E) := by
        rw [Algebra.adjoin_le_iff]
        intro g hg
        exact congrFun hσρ ⟨g, hg⟩
      exact hle hz
    refine (hψfin.image (fun w => ((τ (Function.invFun ψ w)).hom :
      (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top))).subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨ψ σ, ⟨σ, rfl⟩, hdet _ _ (Function.invFun_eq ⟨σ, rfl⟩)⟩
  haveI : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).1 hD
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  have hFA1 := Curves.GaloisCharts.blowupSeq_finiteSetsInAffineOpen_top (Curves.GaloisCharts.ruleResolutionSeq R k D hD)
  have hV : ∀ y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, ∃ (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens)
      (hVa : IsAffineOpen V), y ∈ V ∧ (∀ ρ, (τ ρ).hom ⁻¹ᵁ V = V) ∧
      ∀ Dv ∈ (principalizationOfResolvedSpec R hR P k D hD f hf).divisors,
        ∃ s : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V), Dv.ideal ⟨V, hVa⟩ = Ideal.span {s} := by
    intro y
    classical
    have hTfin : (Set.range fun σ : E ≃ₐ[K] E => (τ σ).hom y).Finite := by
      have := hfin.image (fun g => g y)
      rw [← Set.range_comp] at this
      exact this
    obtain ⟨U1, hU1, hsU1⟩ := hFA1 (hTfin.toFinset.image fun z => (principalizationOfResolvedSpec R hR P k D hD f hf).seq.topMap z)
    obtain ⟨U, hTU⟩ := (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).finiteSubsetsInAffines ⟨U1, hU1⟩ _ hTfin (by
      rintro _ ⟨σ, rfl⟩
      exact hsU1 _ (Finset.mem_image_of_mem _ (by simp)))
    obtain ⟨U', hU', hTU', hU'U, hprinc⟩ := h1 R hR P k E D hD f hf hP U.1 U.2 _ hTfin hTU
    obtain ⟨V, hVa, hyV, hVU', hVτ⟩ := exists_stable_affine_of_orbit R hR P k D hD f hf hP τ hcomp hone hfin U' hU' y
      (fun σ => hTU' ⟨σ, rfl⟩)
    refine ⟨V, hVa, hyV, hVτ, fun Dv hDv => ?_⟩
    obtain ⟨s, hs⟩ := hprinc Dv hDv
    refine ⟨((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.presheaf.map (homOfLE hVU').op).hom s, ?_⟩
    rw [← Scheme.IdealSheafData.map_ideal Dv (U := ⟨V, hVa⟩) (V := ⟨U', hU'⟩) hVU', hs, Ideal.map_span,
      Set.image_singleton]
    rfl
  choose V hVa hyV hVτ hgen using hV
  have hgen' : ∀ y, genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V y := fun y => AffineCharts.genericPoint_mem (hyV y)
  haveI : CompactSpace (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top := by
    letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
    haveI := (principalizedSpecModel R hR P k D hD f hf hP).qc
    exact QuasiCompact.compactSpace_of_compactSpace (principalizedSpecModel R hR P k D hD f hf hP).s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y => ((V y : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) : Set (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top))
    (fun y => (V y).isOpen) (fun y _ => Set.mem_iUnion.2 ⟨y, hyV y⟩)
  let pts : Fin t.card → (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top := fun q => (t.equivFin.symm q : _)
  let sx : ∀ y, Fin (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.length → Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V y) :=
    fun y l => (hgen y ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l) (List.mem_iff_get.2 ⟨l, rfl⟩)).choose
  have hsx : ∀ y l, ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l).ideal ⟨V y, hVa y⟩ = Ideal.span {sx y l} :=
    fun y l => (hgen y ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l) (List.mem_iff_get.2 ⟨l, rfl⟩)).choose_spec
  refine ⟨t.card, fun q => openSectionsSubalgebra R hR P k D hD f hf hP (V (pts q)) (hgen' _),
    fun _ => (principalizationOfResolvedSpec R hR P k D hD f hf).divisors.length,
    fun q => sectionGenerator R hR P k D hD f hf hP (V (pts q)) (hgen' _) (sx (pts q)),
    fun q => ⟨le_openSectionsSubalgebra R hR P k D hD f hf hP _ _, openSectionsSubalgebra_fg R hR P k D hD f hf hP _ (hVa _) _,
      openSectionsSubalgebra_smooth R hR P k D hD f hf hP _ (hVa _) _, ?_, ?_⟩, ?_, fun q => ⟨?_, ?_, ?_⟩⟩
  · intro σ z hz
    exact openSectionsSubalgebra_map_le_of_lift R hR P k D hD f hf hP _ _ (σ.restrictScalars k) (hmap σ) (τ σ) (hτ σ) (hVτ _ σ) z hz
  · intro δ hδ hu'
    refine ⟨fun a ha => derivation_mem_openSectionsSubalgebra R hR P k D hD f hf hP hG hIC δ hδ hu' _ (hVa _) _ a ha, fun l => ?_⟩
    exact localGenerator_logarithmic R hR P k D hD f hf hP hG hIC δ hδ hu' _ (hVa _) _ ((principalizationOfResolvedSpec R hR P k D hD f hf).divisors.get l)
      (List.mem_iff_get.2 ⟨l, rfl⟩) (sx (pts q) l) (hsx _ l)
  · intro O
    simp only [Curves.GaloisCharts.IsLocalRingOfPiece]
    rw [mem_principalizedResolutionLocalRings_iff_stalkImage R hR P k D hD f hf hP O]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      have hpt : pts (t.equivFin ⟨i, hi⟩) = i := by simp [pts]
      have hyi' : y ∈ V (pts (t.equivFin ⟨i, hi⟩)) := by rw [hpt]; exact hyi
      obtain ⟨Pr, hPr, hPe⟩ := exists_prime_localization_eq_stalk R hR P k D hD f hf hP (V (pts (t.equivFin ⟨i, hi⟩))) (hVa _)
        (hgen' _) y hyi'
      exact ⟨t.equivFin ⟨i, hi⟩, Pr, hPr, hy.trans hPe⟩
    · rintro ⟨q, Pr, hPr, hO⟩
      obtain ⟨y, -, hy⟩ := exists_point_stalk_eq_localization R hR P k D hD f hf hP _ (hVa _) (hgen' _) Pr hPr
      exact ⟨y, hO.trans hy⟩
  · exact h2 R hR P k E D hD f hf hP _ (hVa _) (hgen' _) (sx (pts q)) (hsx _)
  · exact h4 R hR P k E D hD f hf hP _ (hVa _) (hgen' _) (sx (pts q)) (hsx _)
  · intro σ l
    exact h3 R hR P k E D hD f hf hP (σ.restrictScalars k) (hmap σ) (τ σ) (hτ σ) (hdiv σ) _ (hVa _) (hgen' _)
      (hVτ _ σ) (sx (pts q)) (hsx _) l

end Foliation.AllRanks.Global.Assembly
