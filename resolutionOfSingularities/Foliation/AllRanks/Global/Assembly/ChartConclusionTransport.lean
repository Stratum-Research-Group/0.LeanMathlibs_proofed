import Foliation.AllRanks.Global.Assembly.FieldEquivTransport
import Foliation.AllRanks.Global.Assembly.ReductionFromCharts

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts CompleteModels Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.AllRanks.Local.GoodLocus

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')

theorem hasAbelianOrbifoldChartModel_of_transport (F : Submodule K (Derivation k K K)) {sX : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (h : HasAbelianOrbifoldChartModel k K' (foliationTransport e F) (fun j => subalgebraTransport e (AX j)) (idealSheafTransport e π)) : HasAbelianOrbifoldChartModel k K F AX π := by
  obtain ⟨s2, A2', hc, hdom, hiso, ι, hι, j, B, iB1, iB2, iB3, G, iG1, iG2, iG3, iG4, ψ', het, hk, hcov,
    hch⟩ := h
  have hAX : (fun j => subalgebraTransport e.symm (subalgebraTransport e (AX j))) = AX := funext fun j => subalgebraTransport_symm_subalgebraTransport e _
  have hπ : idealSheafTransport e.symm (idealSheafTransport e π) = π := idealSheafTransport_symm_idealSheafTransport e π
  let ρ : ∀ j, subalgebraTransport e.symm (A2' j) ≃ₐ[k] A2' j := fun j => (subalgebraTransportEquiv e.symm (A2' j)).symm
  have hρ : ∀ j (a : subalgebraTransport e.symm (A2' j)), ((ρ j a : A2' j) : K') = e a := by
    intro j a
    have := subalgebraTransportEquiv_symm_apply_coe e.symm (A2' j) a
    rw [AlgEquiv.symm_symm] at this
    exact this
  refine ⟨s2, fun j => subalgebraTransport e.symm (A2' j), isCompleteModel_subalgebraTransport e.symm A2' hc, ?_, ?_, ι, hι, j, B, iB1,
    iB2, iB3, G, iG1, iG2, iG3, iG4, fun i => (ψ' i).comp ((ρ (j i)).toRingEquiv.toRingHom), ?_, ?_, ?_, ?_⟩
  · have := modelDominates_subalgebraTransport e.symm A2' _ hdom
    rwa [hAX] at this
  · have := isIsoOffVanishingLocus_subalgebraTransport e.symm _ A2' _ hiso
    rwa [hAX, hπ] at this
  · intro i
    exact RingHom.Etale.respectsIso.2 (ψ' i) (ρ (j i)).toRingEquiv (het i)
  · intro i c
    show ((ψ' i (ρ (j i) (algebraMap k _ c)) : FixedPoints.subring (B i) (G i)) : B i) = _
    rw [AlgEquiv.commutes]
    exact hk i c
  · intro R hR
    have hR' : IsLocalRingOfModel k A2' (subalgebraTransport e R) := by
      refine (isLocalRingOfModel_subalgebraTransport_iff e.symm A2' (subalgebraTransport e R)).1 ?_
      rw [subalgebraTransport_symm_subalgebraTransport]
      exact hR
    obtain ⟨i, Q, hQ, hRQ⟩ := hcov _ hR'
    refine ⟨i, Q, hQ, ?_⟩
    rw [← Ideal.comap_comap]
    have h1 := algEquiv_image_locSet_comap e (subalgebraTransport e.symm (A2' (j i))) (A2' (j i)) (ρ (j i)) (hρ (j i)) (Q.comap (ψ' i))
    calc (R : Set K) = e.symm '' (subalgebraTransport e R : Set K') := by rw [coe_subalgebraTransport, algEquiv_symm_image_image]
      _ = e.symm '' localizationSet k (A2' (j i)) (Q.comap (ψ' i)) := by rw [hRQ]
      _ = _ := by rw [← h1, algEquiv_symm_image_image]; rfl
  · intro i
    obtain ⟨hsm, hft, κ', r, x, hκ', hT1, hT2, ha17, hT4a, hT4b⟩ := hch i
    refine ⟨hsm, hft, κ'.comp (e : K →+* K'), r, x, ?_, ?_, hT2, ha17, ?_, ?_⟩
    · intro a
      show κ' (e a) = _
      rw [← hρ (j i) a]
      exact hκ' _
    · intro q hq
      rw [← hT1 q hq, ← Ideal.comap_comap]
      have h1 : e '' localizationSet k (subalgebraTransport e.symm (A2' (j i)))
          (((q.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ' i)).comap
            (ρ (j i)).toRingEquiv.toRingHom) =
          localizationSet k (A2' (j i)) ((q.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ' i)) :=
        algEquiv_image_locSet_comap e (subalgebraTransport e.symm (A2' (j i))) (A2' (j i)) (ρ (j i)) (hρ (j i))
          ((q.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ' i))
      constructor
      · rintro ⟨R₀, hR₀, h1R, hd⟩
        refine ⟨subalgebraTransport e R₀, (isLocalRingOfModel_subalgebraTransport_iff e AX R₀).2 hR₀, by rwa [one_mem_idealSheafTransport_iff], ?_⟩
        rw [← h1, coe_subalgebraTransport, ringDominates_algEquiv_image_iff]
        exact hd
      · rintro ⟨R₀', hR₀', h1R, hd⟩
        refine ⟨subalgebraTransport e.symm R₀', (isLocalRingOfModel_subalgebraTransport_iff_symm e AX R₀').1 hR₀', ?_, ?_⟩
        · rwa [← one_mem_idealSheafTransport_iff e π, subalgebraTransport_subalgebraTransport_symm]
        · rw [← ringDominates_algEquiv_image_iff e, ← coe_subalgebraTransport, subalgebraTransport_subalgebraTransport_symm]
          show RingDominates (R₀' : Set K') (e '' localizationSet k (subalgebraTransport e.symm (A2' (j i)))
            (((q.comap (FixedPoints.subring (B i) (G i)).subtype).comap (ψ' i)).comap
              (ρ (j i)).toRingEquiv.toRingHom))
          rw [h1]
          exact hd
    · rw [logFoliationOnChart_comp_algEquiv, ← finrank_foliationTransport e F]
      exact hT4a
    · intro p hp
      rw [logFoliationOnChart_comp_algEquiv]
      exact hT4b p

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem abelianOrbifoldChartsTransport : AbelianOrbifoldChartsTransport.{u} := by
  intro hE k K _ _ _ _ _ F hF sX AX hXc hXs hXsm π hπ hGG
  let E := AlgebraicClosure K
  let g : K →ₐ[k] E := IsScalarTower.toAlgHom k K E
  let K' : IntermediateField k E := g.fieldRange
  let h : K →ₐ[k] K' :=
    { toFun := fun a => ⟨g a, g.mem_fieldRange.2 ⟨a, rfl⟩⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g a b)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g a b)
      commutes' := fun c => Subtype.ext (g.commutes c) }
  have hbij : Function.Bijective h := by
    refine ⟨fun a b hab => g.toRingHom.injective (congrArg Subtype.val hab), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := g.mem_fieldRange.1 hy
    exact ⟨a, rfl⟩
  let e : K ≃ₐ[k] K' := AlgEquiv.ofBijective h hbij
  have halg : Algebra.IsAlgebraic K' E := by
    refine ⟨fun z => ?_⟩
    obtain ⟨p, hp0, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) z
    refine ⟨p.map (h : K →+* K'), (Polynomial.map_ne_zero_iff h.toRingHom.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hc : (algebraMap K' E).comp (h : K →+* K') = algebraMap K E := by
      ext a
      rfl
    rw [hc, ← Polynomial.aeval_def]
    exact hpz
  apply hasAbelianOrbifoldChartModel_of_transport e F AX π
  exact hE k E K' halg (foliationTransport e F) (foliationTransport_lie_mem e F hF) sX (fun j => subalgebraTransport e (AX j))
    (isCompleteModel_subalgebraTransport e AX hXc) (isSmoothModel_subalgebraTransport e AX hXs)
    (fun j => by haveI := hXsm j; exact Algebra.Smooth.of_equiv (subalgebraTransportEquiv e (AX j)))
    (idealSheafTransport e π) (isCoherentIdeal_idealSheafTransport e AX π hπ) (ggAtK_foliationTransport_of_one_mem_idealSheafTransport e AX π F hGG)

theorem foliationReductionAnyRank_of_abelianOrbifoldChartsExistInAlgClosed (h : AbelianOrbifoldChartsExistInAlgClosed.{u}) : FoliationReductionAnyRank.{u} :=
  foliationReductionAnyRank_of_smoothClosedSetIsVanishingLocus_abelianOrbifoldChartsExist freeStronglyGoodTransferFromStalk smoothClosedSetIsVanishingLocus (abelianOrbifoldChartsTransport h)

end Foliation.AllRanks.Global.Assembly
