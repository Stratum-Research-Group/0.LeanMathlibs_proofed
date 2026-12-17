import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ChartAlgebraEquivSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LaurentAdjoin
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace ChartPairDictionary

theorem span_subset_span_of_le_of_subset {k K : Type*} [CommRing k] [Field K] [Algebra k K] {R S : Subalgebra k K} (hRS : R ≤ S)
    {G H : Set K} (hGH : G ⊆ H) : (Submodule.span R G : Set K) ⊆ Submodule.span S H := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hGH hy)
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have : r • y = (⟨(r : K), hRS r.2⟩ : S) • y := rfl
    rw [this]
    exact Submodule.smul_mem _ _ hy

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem pullback_subset_span_prod_pow (S : Subalgebra kb TD.Kb) :
    (pullback TD.T.Fb.X TD.T.Fb.π S) ⊆ (Submodule.span S {∏ i, TD.tiltCoord i ^ TD.α i} : Set TD.Kb) := by
  have hcl := TD.clauses.2.2.2.2.2.2.2.1
  intro x hx
  have hx' : x ∈ Submodule.span S {f | ∃ R ∈ TD.T.Fb.X, Dominates S R ∧ f ∈ TD.T.Fb.π R} := hx
  refine (Submodule.span_le.2 ?_ : _ ≤ Submodule.span S {∏ i, TD.tiltCoord i ^ TD.α i}) hx'
  rintro g ⟨R₂, hR₂, hdom, hg⟩
  have h1 : g ∈ pullback TD.T.Fb.X TD.T.Fb.π R₂ := Submodule.subset_span ⟨R₂, hR₂, ⟨le_rfl, fun _ h => h⟩, hg⟩
  rw [hcl R₂ hR₂] at h1
  exact span_subset_span_of_le_of_subset hdom.1 subset_rfl h1

theorem prod_pow_mem_pullback_of_dominates {S R₁ : Subalgebra kb TD.Kb} (hR₁ : R₁ ∈ TD.T.Fb.X) (hdom : Dominates S R₁) :
    ∏ i, TD.tiltCoord i ^ TD.α i ∈ pullback TD.T.Fb.X TD.T.Fb.π S := by
  have hcl := TD.clauses.2.2.2.2.2.2.2.1
  have h1 : ∏ i, TD.tiltCoord i ^ TD.α i ∈ pullback TD.T.Fb.X TD.T.Fb.π R₁ := by
    rw [hcl R₁ hR₁]; exact Submodule.subset_span rfl
  refine span_subset_span_of_le_of_subset hdom.1 ?_ h1
  rintro g ⟨R₂, hR₂, hd2, hg⟩
  exact ⟨R₂, hR₂, ⟨hd2.1.trans hdom.1, hd2.2.trans hdom.2⟩, hg⟩

section
variable {K₀ : Type u} [Field K₀] [Algebra Λ K₀] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety j KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]
  (Y : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartProductData TD ek F₀ N X' V r₀ KY)

def embeddingToChart (a : Fin Y.m) : (Y.L a).doubleChart.D.Rb →+* Y.A a where
  toFun x := ⟨Y.ib (x : TD.Kb), Y.hRb a x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

theorem coe_restrictedEmbedding_apply (a : Fin Y.m) (x : (Y.L a).doubleChart.D.Rb) : ((embeddingToChart Y a x : Y.A a) : KY) = Y.ib (x : TD.Kb) := rfl

theorem exists_dominated_point_of_isPrime (a : Fin Y.m) (P : Ideal (Y.A a)) (hP : P.IsPrime) :
    ∃ R₁ ∈ TD.T.Fb.X, Dominates ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P).comap Y.ib) R₁ := by
  set Q := P.comap (embeddingToChart Y a)
  have hQ : Q.IsPrime := Ideal.comap_isPrime (embeddingToChart Y a) P
  refine ⟨localizationAt (Y.L a).doubleChart.D.Rb Q, (TD.T.chRb _ (Y.L a).doubleChart.mem).2.1 ⟨Q, hQ, rfl⟩, ?_⟩
  have hA : ∀ x ∈ Y.A a, x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hRbS : ∀ x : (Y.L a).doubleChart.D.Rb, Y.ib (x : TD.Kb) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P := fun x => hA _ (Y.hRb a x)
  have hinv : ∀ b : (Y.L a).doubleChart.D.Rb, b ∉ Q → (Y.ib (b : TD.Kb))⁻¹ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P := fun b hb =>
    Algebra.subset_adjoin (Or.inr ⟨embeddingToChart Y a b, hb, rfl⟩)
  have hle : localizationAt (Y.L a).doubleChart.D.Rb Q ≤ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P).comap Y.ib := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hRbS ⟨x, hx⟩
    · rw [SetLike.mem_coe, Subalgebra.mem_comap, map_inv₀]; exact hinv b hb
  refine ⟨hle, ?_⟩
  rintro x ⟨hxR, hnu⟩
  refine ⟨hle hxR, fun hu => hnu ⟨hxR, hu.2.1, ?_⟩⟩
  obtain ⟨a', b, hb, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin.mem_localizationAt_iff hQ).1 hxR
  have hb0 : (b : TD.Kb) ≠ 0 := fun h => hb (by
    have : b = 0 := Subtype.ext h
    rw [this]; exact Q.zero_mem)
  have ha0 : (a' : TD.Kb) ≠ 0 := fun h => hu.2.1 (by rw [h, zero_div])
  have ha' : a' ∉ Q := by
    intro ha'
    apply Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin.not_isUnitIn_localizationAt_of_mem hP (y := embeddingToChart Y a a') ha'
    refine ⟨hA _ (Y.hRb a a'), ?_, ?_⟩
    · rw [coe_restrictedEmbedding_apply]; exact (map_ne_zero Y.ib).2 ha0
    · have e : ((embeddingToChart Y a a' : Y.A a) : KY)⁻¹ = (Y.ib ((a' : TD.Kb) / b))⁻¹ * (Y.ib (b : TD.Kb))⁻¹ := by
        rw [coe_restrictedEmbedding_apply, ← mul_inv, ← map_mul, div_mul_cancel₀ _ hb0]
      rw [e]
      refine mul_mem ?_ (hinv b hb)
      have h2 := hu.2.2
      rw [Subalgebra.mem_comap, map_inv₀] at h2
      exact h2
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin.mem_localizationAt_iff hQ).2 ⟨b, a', ha', by rw [inv_div]⟩

theorem boundaryIdeal_eq_spanIn_image_pullback : ∀ R' ∈ Y.FY.X, Y.FY.π R' =
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (Y.ib '' pullback TD.T.Fb.X TD.T.Fb.π (R'.comap Y.ib)) := by
  intro R' hR'
  rw [Y.FY_π R' hR']
  have hR'2 := hR'
  rw [Y.FY_X] at hR'2
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hR'2
  obtain ⟨P, hP, rfl⟩ := ha
  obtain ⟨R₁, hR₁, hdom⟩ := exists_dominated_point_of_isPrime Y a P hP
  have h1 := prod_pow_mem_pullback_of_dominates hR₁ hdom
  have h2 := pullback_subset_span_prod_pow (TD := TD) ((Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P).comap Y.ib)
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨_, h1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (h2 hf)
    rw [← hs]
    have hs' : Y.ib (s : TD.Kb) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P := s.2
    have e : Y.ib ((s • ∏ i, TD.tiltCoord i ^ TD.α i : TD.Kb)) =
        (⟨Y.ib s, hs'⟩ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (Y.A a) P) • Y.ib (∏ i, TD.tiltCoord i ^ TD.α i) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]; rfl
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem not_isUnit_uniformizer (CD : TiltChart TD ek) : ¬ IsUnit CD.D.πRb := by
  rintro ⟨u, hu⟩
  apply ChartCoordinates.span_p_monomial_ne_top CD
  rw [Ideal.eq_top_iff_one]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (CD.D.ιb ((u⁻¹ : CD.D.Rbˣ) : CD.D.Rb))
  have h1 : CD.D.ιb 1 = CD.D.ιb CD.D.πRb * CD.D.ιb ((u⁻¹ : CD.D.Rbˣ) : CD.D.Rb) := by
    rw [← map_mul, ← hu, Units.mul_inv]
  rw [map_one, CD.D.hπb, ← hs, ← map_mul, ← map_one (Ideal.Quotient.mk _)] at h1
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
  have e : (1 : CD.D.S) = (p : CD.D.S) * t + (∏ i, CD.D.C.coord i ^ CD.D.C.α i) * s := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial] at ht
    linear_combination ht
  rw [e]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem denominator_ne_zero (a : Fin Y.m) : chartPolynomial Y a ≠ 0 := by
  intro h0
  let ψ : (Y.L a).doubleChart.D.Rb →+* Y.ib.fieldRange :=
    (Y.ib.toRingHom.comp (Y.L a).doubleChart.D.Rb.val.toRingHom).codRestrict Y.ib.fieldRange
      (fun x => ⟨(x : TD.Kb), rfl⟩)
  have e1 : MvPolynomial.aeval (enumBaseCoord Y) (MvPolynomial.map ψ (Y.H a)) = chartPolynomial Y a := by
    rw [chartPolynomial, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_map]
    rfl
  have h1 : MvPolynomial.map ψ (Y.H a) = 0 := Y.indep (show MvPolynomial.aeval (enumBaseCoord Y) (MvPolynomial.map ψ (Y.H a)) =
    MvPolynomial.aeval (enumBaseCoord Y) 0 by rw [e1, h0, map_zero])
  have h2 := congrArg MvPolynomial.constantCoeff h1
  rw [MvPolynomial.constantCoeff_map, map_zero] at h2
  obtain ⟨c, hc⟩ := Y.H0 a
  have h3 : MvPolynomial.constantCoeff (Y.H a) = 0 := by
    have h4 : Y.ib ((MvPolynomial.constantCoeff (Y.H a) : (Y.L a).doubleChart.D.Rb) : TD.Kb) = 0 := congrArg Subtype.val h2
    rw [map_eq_zero_iff Y.ib Y.ib.toRingHom.injective] at h4
    exact Subtype.ext h4
  rw [h3] at hc
  have h5 : (Y.L a).doubleChart.D.πRb * (-c) = 1 := by linear_combination hc
  exact not_isUnit_uniformizer (Y.L a).doubleChart ⟨⟨_, -c, h5, by rw [mul_comm]; exact h5⟩, rfl⟩

variable (At : TranslatedCoordinateAtlas Y.FY) (lk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AtlasAgreement Y At)

noncomputable def productExtension (i : At.ι) : ProductExtension (Y.L (lk.e i)).doubleChart KY where
  ib := Y.ib
  N1 := Y.N1
  β := enumBaseCoord Y
  indep := Y.indep
  h := chartPolynomial Y (lk.e i)
  h_ne := denominator_ne_zero Y _
  h_pol := exists_mvPolynomial_aeval_eq_denominator Y _
  A := (atlasChartPairData At).A i
  A_eq := (lk.hA i).trans (Y.A_eq _)
  πA := uniformizerOnChart (atlasChartPairData At) i
  hπA := by rw [coe_chartUniformizer Y At lk, (Y.hπA _).1]
  sπ := firstSectionModUniformizer Y At lk i
  hsπ e x hx h := by
    rw [firstSectionModUniformizer, RingHom.comp_apply, Y.hsE _ e x h.symm, quotientMap_mk]
    rfl

theorem pointExtension_subalgebra (i : At.ι) : (productExtension Y At lk i).A = (atlasChartPairData At).A i := rfl
theorem pointExtension_uniformizer (i : At.ι) : (productExtension Y At lk i).πA = uniformizerOnChart (atlasChartPairData At) i := rfl
theorem pointExtension_sMap (i : At.ι) : (productExtension Y At lk i).sπ = firstSectionModUniformizer Y At lk i := rfl
theorem pointExtension_embedding (i : At.ι) : (productExtension Y At lk i).ib = Y.ib := rfl

end

end ChartPairDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
