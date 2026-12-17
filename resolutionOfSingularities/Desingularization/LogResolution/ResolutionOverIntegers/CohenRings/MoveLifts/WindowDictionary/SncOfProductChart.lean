import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOnModel
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

def IsSncProdChartOfIsSnc (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop :=
  ∀ (Kb K : Type u) [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ} (ι : Kb →ₐ[k] K) (β : Fin N → K),
    AlgebraicIndependent ι.fieldRange β → IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤ →
    ∀ (A : Subalgebra k Kb) (h : K) (R' : Subalgebra k K) (g : Kb), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A →
    h ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β) → h ≠ 0 → R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ι β A h) →
    g ∈ A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) (R'.comap ι) →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (fun R => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {ι g}) R'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {omD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem exists_productChart_mem_spec (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) {R : Subalgebra kb yy.A.K} (hR : R ∈ yy.A.F.X) :
    ∃ i, ∃ h : yy.A.K, h ∈ Algebra.adjoin kb ((yy.ib '' ((yy.prod.tiltChart i).Rb : Set yy.tiltData.Kb)) ∪ Set.range yy.prod.β) ∧
      h ≠ 0 ∧ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb h) := by
  obtain ⟨i, hi⟩ := yy.D.cover R hR
  rw [yy.prod.A_eq i] at hi
  obtain ⟨P0, hP0c, hP0, -⟩ := yy.prod.hh_pol i
  by_cases h0 : yy.prod.hh i = 0
  · rw [h0, productChart_zero_eq_one] at hi
    exact ⟨i, 1, one_mem _, one_ne_zero, hi⟩
  · exact ⟨i, _, hP0 ▸ aeval_map_mem_adjoinVars _ _ _ P0 hP0c, h0, hi⟩

theorem exists_productChart_boundaryIdeal_eq_span_monomial (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) {R : Subalgebra kb yy.A.K} (hR : R ∈ yy.A.F.X) :
    ∃ i, ∃ h : yy.A.K, h ∈ Algebra.adjoin kb ((yy.ib '' ((yy.prod.tiltChart i).Rb : Set yy.tiltData.Kb)) ∪ Set.range yy.prod.β) ∧
      h ≠ 0 ∧ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β (yy.prod.tiltChart i).Rb h) ∧
      R.comap yy.ib ∈ yy.tiltData.T.Fb.X ∧ (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ (yy.prod.tiltChart i).Rb ∧
      yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ R ∧
      yy.A.F.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (yy.ib '' Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R.comap yy.ib) {∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a}) := by
  obtain ⟨i, h, hh, h0, hi⟩ := exists_productChart_mem_spec yy hR
  have hDC := yy.prod.tiltChart_mem i
  have hcomap : R.comap yy.ib ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (yy.prod.tiltChart i).Rb :=
    WeightedProductChart.comap_mem_spec_of_mem_spec_productChart yy.ib yy.prod.β yy.prod.indep _ hh h0 hi
  have hRb : R.comap yy.ib ∈ yy.tiltData.T.Fb.X := (yy.tiltData.T.chRb _ hDC).2.1 hcomap
  obtain ⟨-, ⟨e, -, hxX⟩, -⟩ := yy.tiltData.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hDC
  have hgb : (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ (yy.prod.tiltChart i).Rb :=
    prod_mem fun a _ => pow_mem (by rw [show yy.tiltData.tiltCoord a = _ from (hxX a).2.1.symm]; exact ((yy.prod.tiltChart i).XRb (e a)).2) _
  refine ⟨i, h, hh, h0, hi, hRb, hgb, ?_, ?_⟩
  · exact le_of_mem_spec hi (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hgb, rfl⟩)))
  · rw [yy.prod.π_eq R hR, yy.tiltData.clauses.2.2.2.2.2.2.2.1 _ hRb]

theorem mem_span_monomial_of_mem_boundaryIdeal (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) {R₀ : Subalgebra kb yy.A.K} (hR₀ : R₀ ∈ yy.A.F.X) :
    ∀ f ∈ yy.A.F.π R₀, f ∈ Submodule.span R₀ {yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)} := by
  obtain ⟨-, -, -, -, -, -, -, -, hπ⟩ := exists_productChart_boundaryIdeal_eq_span_monomial yy hR₀
  intro f hf
  rw [hπ] at hf
  refine Submodule.span_le.2 ?_ hf
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  refine Submodule.mem_span_singleton.2 ⟨⟨yy.ib r, r.2⟩, ?_⟩
  simp [Subalgebra.smul_def, map_mul]

theorem pullback_eq_span_monomial (yy : TiltFrame Vp Λ kb red F V Tv r₀ omD) {R : Subalgebra kb yy.A.K} (hR : R ∈ yy.A.F.X) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a)} := by
  obtain ⟨-, -, -, -, -, -, -, -, hπ⟩ := exists_productChart_boundaryIdeal_eq_span_monomial yy hR
  have hg : yy.ib (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ yy.A.F.π R := by
    rw [hπ]; exact Submodule.subset_span ⟨_, Submodule.subset_span rfl, rfl⟩
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    rintro f ⟨R₀, hR₀, hd, hf⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (mem_span_monomial_of_mem_boundaryIdeal yy hR₀ f hf)
    refine Submodule.mem_span_singleton.2 ⟨⟨r, hd.1 r.2⟩, ?_⟩
    rw [Subalgebra.smul_def, Subalgebra.smul_def]
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hg⟩))
end

theorem modelIsSncOnBoundary_of_productIsSnc (hS : ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], IsSncProdChartOfIsSnc k) : ModelIsSncOnBoundary.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy R hR h1
  obtain ⟨i, h, hh, h0, hi, hRb, hgb, -, -⟩ := exists_productChart_boundaryIdeal_eq_span_monomial yy hR
  have hs' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a}) (R.comap yy.ib) := by
    have hsb := yy.tiltData.T.sncb _ hRb
    unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt at hsb ⊢
    rw [yy.tiltData.clauses.2.2.2.2.2.2.2.1 _ hRb] at hsb
    exact hsb
  have hch : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (yy.prod.tiltChart i).Rb := (yy.tiltData.T.chRb _ (yy.prod.tiltChart_mem i)).1
  have hsnc := hS kb _ _ yy.ib yy.prod.β yy.prod.indep yy.prod.gen _ h R _ hch hh h0 hi hgb hs'
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π) R
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt at hsnc ⊢
  rw [pullback_eq_span_monomial yy hR]
  exact hsnc

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
