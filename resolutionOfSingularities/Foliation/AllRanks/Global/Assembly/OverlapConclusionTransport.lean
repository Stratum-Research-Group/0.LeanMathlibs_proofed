import Foliation.AllRanks.Global.Assembly.ZariskiChartsTransport
import Foliation.AllRanks.Global.Assembly.OverlapClauseStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts CompleteModels Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.AllRanks.Local.GoodLocus

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')

private theorem locSet_mapS_symm_eq_image (A' : Subalgebra k K') (P : Ideal A') :
    localizationSet k (subalgebraTransport e.symm A') (P.comap ((subalgebraTransportEquiv e.symm A').symm : subalgebraTransport e.symm A' →+* A')) =
      e.symm '' localizationSet k A' P := by
  rw [← algEquiv_image_locSet_comap e.symm A' (subalgebraTransport e.symm A') (subalgebraTransportEquiv e.symm A') (subalgebraTransportEquiv_apply_coe e.symm A')
    (P.comap ((subalgebraTransportEquiv e.symm A').symm : subalgebraTransport e.symm A' →+* A'))]
  congr 2
  ext x
  simp [Ideal.mem_comap]

theorem hasZariskiOrbifoldChartModelWithEtaleOverlaps_pullback (F : Submodule K (Derivation k K K)) {sX : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (h : HasZariskiOrbifoldChartModelWithEtaleOverlaps k K' (foliationTransport e F) (fun j => subalgebraTransport e (AX j)) (idealSheafTransport e π)) : HasZariskiOrbifoldChartModelWithEtaleOverlaps k K F AX π := by
  obtain ⟨s2, A2', hC, hD, hI, ι, hι, j, B, iR, iD, iA, G, iG, iGf, iGa, iGc, ψ', hEt, hBij, hk, hLoc, hOV, hCh⟩ := h
  have hAX : (fun l => subalgebraTransport e.symm (subalgebraTransport e (AX l))) = AX := funext fun l => subalgebraTransport_symm_subalgebraTransport e (AX l)
  refine ⟨s2, fun l => subalgebraTransport e.symm (A2' l), ?_, ?_, ?_, ι, hι, j, B, iR, iD, iA, G, iG, iGf, iGa, iGc,
    fun i => (ψ' i).comp ((subalgebraTransportEquiv e.symm (A2' (j i))).symm : subalgebraTransport e.symm (A2' (j i)) →+* A2' (j i)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompleteModel_subalgebraTransport e.symm A2' hC
  · have h2 := modelDominates_subalgebraTransport e.symm A2' _ hD
    rwa [hAX] at h2
  · have h2 := isIsoOffVanishingLocus_subalgebraTransport e.symm (idealSheafTransport e π) A2' _ hI
    rwa [hAX, idealSheafTransport_symm_idealSheafTransport] at h2
  · intro i
    exact RingHom.Etale.stableUnderComposition _ _
      (RingHom.Etale.of_bijective (subalgebraTransportEquiv e.symm (A2' (j i))).symm.bijective) (hEt i)
  · intro i
    exact (hBij i).comp (subalgebraTransportEquiv e.symm (A2' (j i))).symm.bijective
  · intro i c
    simpa using hk i c
  · intro R hR
    have hR' : IsLocalRingOfModel k A2' (subalgebraTransport e R) := by
      rw [← isLocalRingOfModel_subalgebraTransport_iff e.symm A2' (subalgebraTransport e R), subalgebraTransport_symm_subalgebraTransport]
      exact hR
    obtain ⟨i, Q, hQ, hRQ⟩ := hLoc _ hR'
    refine ⟨i, Q, hQ, ?_⟩
    rw [← Ideal.comap_comap, locSet_mapS_symm_eq_image e, ← hRQ, coe_subalgebraTransport, algEquiv_symm_image_image]
  · intro i i' p p' hp hp' hpp
    have hpp' : localizationSet k (A2' (j i)) ((p.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ' i)) =
        localizationSet k (A2' (j i')) ((p'.comap (FixedPoints.subring (B i') (G i')).subtype).comap (ψ' i')) := by
      rw [← Ideal.comap_comap, ← Ideal.comap_comap, locSet_mapS_symm_eq_image e, locSet_mapS_symm_eq_image e] at hpp
      exact (Set.image_injective.2 e.symm.injective) hpp
    obtain ⟨C, iC, iCk, a, a', m, hFT, ha, ha', hm, hma, hma', Om, iOm, ρ, γ, hγ, hz, hz'⟩ :=
      hOV i i' p p' hp hp' hpp'
    refine ⟨C, iC, iCk, a, a', m, hFT, ha, ha', hm, hma, hma', Om, iOm, ρ.comp (e : K →+* K'), γ, hγ, ?_, ?_⟩
    · intro z
      simpa [subalgebraTransportEquiv_symm_apply_coe] using hz ((subalgebraTransportEquiv e.symm (A2' (j i))).symm z)
    · intro z
      simpa [subalgebraTransportEquiv_symm_apply_coe] using hz' ((subalgebraTransportEquiv e.symm (A2' (j i'))).symm z)
  · intro i
    obtain ⟨hSm, hFT, κ', r, x, hκ, hT1, hT2, hA17, hT3, hT5, hFf, hT4, hSG⟩ := hCh i
    refine ⟨hSm, hFT, κ'.comp (e : K →+* K'), r, x, ?_, ?_, hT2, hA17, hT3, hT5, hFf, ?_, ?_⟩
    · intro z
      simpa [subalgebraTransportEquiv_symm_apply_coe] using hκ ((subalgebraTransportEquiv e.symm (A2' (j i))).symm z)
    · intro q hq
      refine Iff.trans ?_ (hT1 q hq)
      rw [← Ideal.comap_comap, locSet_mapS_symm_eq_image e]
      constructor
      · rintro ⟨R₀, hR₀, h1, hdom⟩
        refine ⟨subalgebraTransport e R₀, (isLocalRingOfModel_subalgebraTransport_iff e AX R₀).2 hR₀, fun h1' => h1 ((one_mem_idealSheafTransport_iff e π R₀).1 h1'), ?_⟩
        have h2 := (ringDominates_algEquiv_image_iff e _ _).2 hdom
        rwa [algEquiv_image_symm_image, ← coe_subalgebraTransport] at h2
      · rintro ⟨R₀', hR₀', h1, hdom⟩
        refine ⟨subalgebraTransport e.symm R₀', (isLocalRingOfModel_subalgebraTransport_iff_symm e AX R₀').1 hR₀', fun h1' => h1 ?_, ?_⟩
        · rw [← subalgebraTransport_subalgebraTransport_symm e R₀']
          exact (one_mem_idealSheafTransport_iff e π _).2 h1'
        · rw [coe_subalgebraTransport]
          exact (ringDominates_algEquiv_image_iff e.symm _ _).2 hdom
    · rw [logFoliationOnChart_comp_algEquiv, ← finrank_foliationTransport e F]
      exact hT4
    · intro p hp
      rw [logFoliationOnChart_comp_algEquiv]
      exact hSG p

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem zariskiOrbifoldChartsExistRadicalWithEtaleOverlaps_of_inE (hE : ZariskiOrbifoldChartsExistRadicalInAlgClosedWithEtaleOverlaps.{u}) : ZariskiOrbifoldChartsExistRadicalWithEtaleOverlaps.{u} := by
  intro k K _ _ _ _ _ F hF sX AX hC hS hSm π hπ hrad hgg
  let f : K →ₐ[k] AlgebraicClosure K := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let e : K ≃ₐ[k] f.fieldRange := AlgEquiv.ofInjectiveField f
  have he : ∀ z : K, ((e z : f.fieldRange) : AlgebraicClosure K) = algebraMap K (AlgebraicClosure K) z :=
    fun _ => rfl
  have halg : Algebra.IsAlgebraic f.fieldRange (AlgebraicClosure K) := by
    refine Algebra.IsAlgebraic.of_ringHom_of_comp_eq (e.symm : f.fieldRange →+* K)
      (RingHom.id (AlgebraicClosure K)) e.symm.surjective (fun _ _ h => h) ?_
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    simp [he]
  apply hasZariskiOrbifoldChartModelWithEtaleOverlaps_pullback e F AX π
  exact hE k (AlgebraicClosure K) f.fieldRange halg (foliationTransport e F) (foliationTransport_lie_mem e F hF) sX (fun j => subalgebraTransport e (AX j))
    (isCompleteModel_subalgebraTransport e AX hC) (isSmoothModel_subalgebraTransport e AX hS)
    (fun j => haveI := hSm j; Algebra.Smooth.of_equiv (subalgebraTransportEquiv e (AX j))) (idealSheafTransport e π) (isCoherentIdeal_idealSheafTransport e AX π hπ)
    (rad_hyp_mapS e AX π hrad) (ggAtK_foliationTransport_of_one_mem_idealSheafTransport e AX π F hgg)

end Foliation.AllRanks.Global.Assembly
