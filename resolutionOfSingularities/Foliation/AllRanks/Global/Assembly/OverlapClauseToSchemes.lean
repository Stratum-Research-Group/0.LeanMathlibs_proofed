import Foliation.Statement.AnyRankReductionOverlaps
import Foliation.AllRanks.Global.Assembly.ZariskiChartsToSchemes
import Foliation.AllRanks.Global.Assembly.OverlapConclusionTransport
import Foliation.AllRanks.Global.Assembly.OverlapClauseSchemeLevel

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

namespace Foliation.AllRanks.Global.Assembly

private theorem isOpenImmersion_spec_of_bijective {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
    (hg : Function.Bijective g) : IsOpenImmersion (Spec.map (CommRingCat.ofHom g)) := by
  haveI : IsIso (CommRingCat.ofHom g) :=
    (RingEquiv.toCommRingCatIso (RingEquiv.ofBijective g hg)).isIso_hom
  infer_instance

theorem foliationReductionAnyRankEtaleOverlaps_of_radical_assembly (hGG : FreeStronglyGoodTransferFromStalk.{u}) (hZ : SmoothClosedSetIsRadicalVanishingLocus.{u}) (hCh : ZariskiOrbifoldChartsExistRadicalWithEtaleOverlaps.{u}) :
    FoliationReductionAnyRankEtaleOverlaps.{u} := by
  intro k _ _ _ X f _ _ hsm
  letI := functionFieldAlgebra f
  intro F hF Z hZc hZne hgood
  obtain ⟨sX, AX, hXc, hXiff, hXsm⟩ := Curves.GaloisCharts.exists_isCompleteModel_localRings_eq_stalks_of_isProper k X f
  obtain ⟨hXs, hXsj⟩ := hXsm hsm
  obtain ⟨pZ, hpZ, hpZr, hZiff⟩ := hZ k X f sX AX hXc hXs hXiff Z hZc hZne
  have hstalk : ∀ R : Subalgebra k X.functionField, R ∈ spaceOfAffineCharts AX → ∃ x : X, R = Curves.GaloisCharts.stalkSubalgebra f x := by
    intro R hR
    obtain ⟨x, hx⟩ := (hXiff R).1 hR
    exact ⟨x, SetLike.coe_injective (hx.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x).symm)⟩
  have hGGK : ∀ R ∈ spaceOfAffineCharts AX, (1 : X.functionField) ∈ pZ R → IsFreeStronglyGoodAtSubring F R := by
    intro R hR h1
    obtain ⟨x, rfl⟩ := hstalk R hR
    exact hGG k X f F x (hgood x (fun hx => (hZiff x).1 hx h1))
  obtain ⟨s2, A2, h2c, h2dom, h2iso, ι, hι, j, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4, ψ, hψet, hψbij, hψk,
    hcov, hOV, hch⟩ := hCh k X.functionField F hF sX AX hXc hXs hXsj pZ hpZ hpZr hGGK
  obtain ⟨hmd, hsep, hcpl⟩ := h2c
  obtain ⟨W, hWi, ιW, pW, φ, hgl⟩ := Curves.GaloisCharts.modelGluesToScheme k X.functionField s2 A2 hmd hsep
  haveI := hWi
  have hOVW := schemeOverlapClause_family k A2 W ιW pW φ hgl j B G ψ hOV
  obtain ⟨π, hπf, hπc, hπd, hπu⟩ := Curves.GaloisCharts.exists_hom_of_isGluedSchemeOfModel_of_modelDominates k X f sX AX hXiff s2 A2 hmd h2dom W ιW pW φ hgl
  have hUC : UniversallyClosed pW :=
    Curves.GaloisCharts.gluedCompleteModelUniversallyClosed k X.functionField s2 A2 ⟨hmd, hsep, hcpl⟩ W ιW pW φ hgl
  obtain ⟨hoi, hcovW, hsame, hk, hlft, hqc, hsepW, hpt, hε⟩ := hgl
  have hprW : IsProper (π ≫ f) := by
    rw [hπf]
    exact { toIsSeparated := hsepW, toUniversallyClosed := hUC, toLocallyOfFiniteType := hlft }
  have hprπ : IsProper π := IsProper.of_comp π f
  obtain ⟨V, hVi, hVmem⟩ := Curves.GaloisCharts.properBirationalIsoNearEqualStalks X W π φ hπc

  have hpre : ∀ x : X, x ∉ Z → ∃ w : W, π w = x ∧ π w ∈ V := by
    intro x hx
    have hR : IsLocalRingOfModel k AX (Curves.GaloisCharts.stalkSubalgebra f x) := (hXiff _).2 ⟨x, Curves.GaloisCharts.coe_stalkSubalgebra f x⟩
    have h1 : (1 : X.functionField) ∈ pZ (Curves.GaloisCharts.stalkSubalgebra f x) := by
      by_contra h
      exact hx ((hZiff x).2 h)
    obtain ⟨j0, P, hP, hRP⟩ := h2iso.1 _ hR h1
    let y : Spec (.of (A2 j0)) := (⟨P, hP⟩ : PrimeSpectrum (A2 j0))
    have hy : Curves.GaloisCharts.stalkImageVia φ (ιW j0 y) = Curves.GaloisCharts.stalkImage x :=
      (hpt j0 y).trans (hRP.symm.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x))
    have hπx : π (ιW j0 y) = x := hπu _ x (by rw [hy]; exact Curves.GaloisCharts.ringDominates_refl _)
    exact ⟨ιW j0 y, hπx, hVmem (ιW j0 y) (by rw [hπx]; exact hy)⟩
  let U : X.Opens := ⟨Zᶜ, hZc.isOpen_compl⟩
  have hUV : U ≤ V := by
    intro x hx
    obtain ⟨w, hw, hwV⟩ := hpre x hx
    rwa [hw] at hwV
  obtain ⟨x0, hx0⟩ : ∃ x : X, x ∉ Z := by
    by_contra h
    push Not at h
    exact hZne (Set.eq_univ_of_forall h)
  obtain ⟨w0, hw0, -⟩ := hpre x0 hx0
  have hεX : ∀ j0, letI := specFunctionFieldAlgebra (A2 j0)
      ∃ ε : X.functionField →+* (Spec (.of (A2 j0))).functionField,
        (∀ a : A2 j0, ε (a : X.functionField) = algebraMap (A2 j0) (Spec (.of (A2 j0))).functionField a) ∧
        ∀ (U : X.Opens) [Nonempty U] [Nonempty ((ιW j0 ≫ π) ⁻¹ᵁ U)] (s : Γ(X, U)),
          ε (X.germToFunctionField U s) =
            (Spec (.of (A2 j0))).germToFunctionField ((ιW j0 ≫ π) ⁻¹ᵁ U) ((ιW j0 ≫ π).app U s) := by
    intro j0
    obtain ⟨ε, hε1, hε2⟩ := hε j0
    refine ⟨ε, hε1, ?_⟩
    intro U _ hne t
    have : Nonempty (π ⁻¹ᵁ U) := by
      obtain ⟨y⟩ := hne
      exact ⟨⟨ιW j0 y.1, y.2⟩⟩
    rw [← hπc U t]
    exact @hε2 (π ⁻¹ᵁ U) _ hne (π.app U t)
  refine ⟨W, π, hprπ, isIso_restrict_of_le π hUV hVi, (π ⁻¹ᵁ U).2.dense ⟨w0, by
      show π w0 ∈ Zᶜ
      rw [hw0]
      exact hx0⟩, ι, hι, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4,
    fun i => Spec.map (CommRingCat.ofHom (ψ i)) ≫ ιW (j i), ?_, ?_, ?_, hOVW, ?_⟩
  ·
    intro i
    haveI := hoi (j i)
    haveI : Etale (Spec.map (CommRingCat.ofHom (ψ i))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).2 (hψet i)
    infer_instance
  ·
    intro i
    haveI := hoi (j i)
    haveI := isOpenImmersion_spec_of_bijective (ψ i) (hψbij i)
    infer_instance
  ·
    intro w
    obtain ⟨j0, y, rfl⟩ := hcovW w
    obtain ⟨i, Q, hQ, hRQ⟩ := hcov (Curves.GaloisCharts.localizationAtPrimeSubalgebra' (A2 j0) y.asIdeal y.isPrime)
      (Curves.GaloisCharts.isLocalRingOfModel_localizationAtPrimeSubalgebra A2 j0 _ _)
    haveI := hQ
    refine ⟨i, ⟨Q, hQ⟩, ?_⟩
    exact (hsame j0 (j i) y ⟨Q.comap (ψ i), Ideal.comap_isPrime _ _⟩ hRQ).symm
  ·
    intro i
    obtain ⟨hsmB, hftB, κ, r, x, hκ, hT1, hT2, ha17, hT3, hT5, hfa, hT4a, hT4b⟩ := hch i
    refine ⟨hsmB, hftB, ?_⟩
    intro φ'
    have hφ : φ' = Spec.map (CommRingCat.ofHom
        ((FixedPoints.subring (B i) (G i)).subtype.comp (ψ i))) ≫ ιW (j i) ≫ π := by
      simp only [φ', CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    refine ⟨?_, κ, r, x, ?_, ?_, hT2, ha17, hT3, hT5, hfa, hT4a, hT4b⟩
    · rw [hφ, Category.assoc, Category.assoc, hπf, hk (j i), ← Spec.map_comp]
      congr 1
      ext c
      exact hψk i c
    · obtain ⟨ε, hε1, hε2⟩ := hεX (j i)
      exact Curves.GaloisCharts.germ_compat_of_spec_map_comp (algebraMap (A2 (j i)) X.functionField) Subtype.val_injective
        (fun z => by
          obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hmd.2 (j i)).2 z
          exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩)
        ((FixedPoints.subring (B i) (G i)).subtype.comp (ψ i)) (ιW (j i) ≫ π) ε hε1 hε2 κ hκ φ' hφ
    · intro q
      let yq : Ideal (A2 (j i)) := (q.asIdeal.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ i)
      haveI := q.isPrime
      have hyq : yq.IsPrime := Ideal.comap_isPrime _ _
      let w : W := ιW (j i) (⟨yq, hyq⟩ : PrimeSpectrum (A2 (j i)))
      have hφq : φ' q = π w := rfl
      have hptw : Curves.GaloisCharts.stalkImageVia φ w = localizationSet k (A2 (j i)) yq := hpt (j i) _
      rw [hφq, ← hT1 q.asIdeal q.isPrime]
      constructor
      · intro hz
        refine ⟨Curves.GaloisCharts.stalkSubalgebra f (π w), (hXiff _).2 ⟨π w, Curves.GaloisCharts.coe_stalkSubalgebra f _⟩, (hZiff _).1 hz, ?_⟩
        rw [Curves.GaloisCharts.coe_stalkSubalgebra, ← hptw]
        exact hπd w
      · rintro ⟨R₀, hR₀, h1, hd⟩
        obtain ⟨x1, hx1⟩ := (hXiff R₀).1 hR₀
        have hπx : π w = x1 := hπu w x1 (by rw [hptw, ← hx1]; exact hd)
        have hR₀e : R₀ = Curves.GaloisCharts.stalkSubalgebra f x1 :=
          SetLike.coe_injective (hx1.trans (Curves.GaloisCharts.coe_stalkSubalgebra f x1).symm)
        rw [hπx]
        rw [hR₀e] at h1
        exact (hZiff x1).2 h1

theorem foliationReductionAnyRankEtaleOverlaps_of_zariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps (h : ZariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps.{u}) :
    FoliationReductionAnyRankEtaleOverlaps.{u} :=
  foliationReductionAnyRankEtaleOverlaps_of_radical_assembly freeStronglyGoodTransferFromStalk smoothClosedSetIsRadicalVanishingLocus (zariskiOrbifoldChartsExistRadicalWithEtaleOverlaps_of_inE h)

end Foliation.AllRanks.Global.Assembly
