import Foliation.Curves.GaloisCharts.StalksAndFunctionFields

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

theorem foliationByCurvesReductionOfSmooth_of (h1 : ExistsCompleteModelOfProperScheme.{u}) (h2 : LogCanonicalAtImpliesInLcLocus.{u}) (h3 : ExistsLogCanonicalOrbifoldChartModel.{u})
    (h4 : ExistsSchemeOfCompleteModel.{u}) (hRa : ExistsLogCanonicalModification.{u}) (hEQ : EquivariantResolutionExists.{u}) :
    FoliationByCurvesReductionOfSmooth.{u} := by
  intro k _ _ X f _ _ hsm
  letI := functionFieldAlgebra f
  intro D hD
  obtain ⟨sX, AX, hXc, hXiff, hXsm⟩ := h1 k X f
  have hXs := hXsm hsm
  obtain ⟨sW, AW, hRaC⟩ := hRa k X.functionField D hD sX AX hXc hXs.1
  obtain ⟨s2, A2, h2c, h2dom, h2iso, ι, hι, j, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4, ψ, hψet, hψk, hcov,
    hch⟩ := h3 hEQ k X.functionField D hD sX AX hXc hXs.1 hXs.2 sW AW hRaC
  have h2X : ModelDominates k A2 AX := modelDominates_trans h2dom hRaC.2.2.1
  obtain ⟨W, π, ιW, V, hπ, hιo, hιcov, hsame, hstr, hε, hVne, hViso, hVd, hVmem⟩ :=
    h4 k X f sX AX hXiff s2 A2 h2c h2X
  refine ⟨W, π, V, hπ, hVne, hViso, hVd, ?_, ?_⟩
  ·
    intro x _ hlc
    have hR := coe_stalkSubalgebra f x
    have hlcR := h2 k X f D hD x (stalkSubalgebra f x) hR hlc
    have hRX : IsLocalRingOfModel k AX (stalkSubalgebra f x) := (hXiff _).2 ⟨x, hR⟩
    refine hVmem x ⟨stalkSubalgebra f x, h2iso.1 _ hRX hlcR, hR⟩ ?_
    intro R' hR' hdom
    rw [← hR] at hdom ⊢
    rw [h2iso.2 R' _ hR' hRX hlcR hdom]
  ·
    refine ⟨ι, hι, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4,
      fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i), ?_, ?_, ?_⟩
    · intro i
      haveI := hιo (j i)
      haveI : Etale (Spec.map (CommRingCat.ofHom (ψ i))) :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).2 (hψet i)
      infer_instance
    · intro w
      obtain ⟨j0, y, rfl⟩ := hιcov w
      obtain ⟨i, Q, hQ, hRQ⟩ := hcov (localizationAtPrimeSubalgebra' (A2 j0) y.asIdeal y.isPrime)
        (isLocalRingOfModel_localizationAtPrimeSubalgebra A2 j0 _ _)
      haveI := hQ
      refine ⟨i, ⟨Q, hQ⟩, ?_⟩
      exact (hsame j0 (j i) y ⟨Q.comap (ψ i), Ideal.comap_isPrime _ _⟩ hRQ).symm
    · intro i
      obtain ⟨hsmB, hftB, κ, Dt, θ, hκ, hDt, hgenB, hlcB⟩ := hch i
      refine ⟨hsmB, hftB, ?_⟩
      intro φ
      have hφ : φ = Spec.map (CommRingCat.ofHom
          ((FixedPoints.subring (B i) (G i)).subtype.comp (ψ i))) ≫ ιW (j i) ≫ π := by
        simp only [φ, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      refine ⟨?_, κ, Dt, θ, ?_, hDt, hgenB, hlcB⟩
      · rw [hφ, Category.assoc, Category.assoc, hstr (j i), ← Spec.map_comp]
        congr 1
        ext c
        exact hψk i c
      · obtain ⟨ε, hε1, hε2⟩ := hε (j i)
        exact germ_compat_of_spec_map_comp (algebraMap (A2 (j i)) X.functionField) Subtype.val_injective
          (fun x => by
            obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (h2c.1.2 (j i)).2 x
            exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩)
          ((FixedPoints.subring (B i) (G i)).subtype.comp (ψ i)) (ιW (j i) ≫ π) ε hε1 hε2 κ hκ φ hφ

theorem foliationByCurvesReduction_of_bridges (h0 : ReductionToSmoothSuffices.{u}) (h1 : ExistsCompleteModelOfProperScheme.{u}) (h2 : LogCanonicalAtImpliesInLcLocus.{u}) (h3 : ExistsLogCanonicalOrbifoldChartModel.{u})
    (h4 : ExistsSchemeOfCompleteModel.{u}) :
    ExistsLogCanonicalModification.{u} → EquivariantResolutionExists.{u} → FoliationByCurvesReduction.{u} :=
  fun hRa hEQ => h0 (foliationByCurvesReductionOfSmooth_of h1 h2 h3 h4 hRa hEQ)

end Foliation.Curves.GaloisCharts
