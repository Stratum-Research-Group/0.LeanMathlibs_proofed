import Foliation.AllRanks.Global.Assembly.RadicalVanishingIdeal
import Foliation.AllRanks.Global.Assembly.StrengthenedChartStatements

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts CompleteModels Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep Foliation.AllRanks.Local.GoodLocus

universe u

namespace Foliation.AllRanks.Global.Assembly

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K')

theorem hasFaithfulAbelianOrbifoldChartModel_of_mapField (F : Submodule K (Derivation k K K)) {sX : ℕ} (AX : Fin sX → Subalgebra k K) (π : IdealSheaf k K)
    (h : HasFaithfulAbelianOrbifoldChartModel k K' (foliationTransport e F) (fun j => subalgebraTransport e (AX j)) (idealSheafTransport e π)) : HasFaithfulAbelianOrbifoldChartModel k K F AX π := by
  obtain ⟨s2, A2', hcomp, hdom, hiso, ι, hfin, j, B, instR, instD, instA, G, instG, instGf, instAct, instComm, ψ',
    hetale, halg, hcover, hchart⟩ := h

  set A2 : Fin s2 → Subalgebra k K := fun l => subalgebraTransport e.symm (A2' l) with hA2
  let ρ : ∀ l, A2 l ≃ₐ[k] A2' l := fun l => (subalgebraTransportEquiv e.symm (A2' l)).symm
  have hρ : ∀ l (a : A2 l), ((ρ l a : A2' l) : K') = e a := fun l a => by
    simpa only [AlgEquiv.symm_symm] using subalgebraTransportEquiv_symm_apply_coe e.symm (A2' l) a
  have hAX : (fun l => subalgebraTransport e.symm (subalgebraTransport e (AX l))) = AX := funext fun l => subalgebraTransport_symm_subalgebraTransport e _
  have hπ : idealSheafTransport e.symm (idealSheafTransport e π) = π := idealSheafTransport_symm_idealSheafTransport e π
  let ψ : ∀ i, A2 (j i) →+* FixedPoints.subring (B i) (G i) :=
    fun i => (ψ' i).comp (ρ (j i)).toRingEquiv.toRingHom

  have hloc : ∀ i (P : Ideal (FixedPoints.subring (B i) (G i))),
      e '' localizationSet k (A2 (j i)) (P.comap (ψ i)) = localizationSet k (A2' (j i)) (P.comap (ψ' i)) := by
    intro i P
    rw [← Ideal.comap_comap]
    exact algEquiv_image_locSet_comap e (A2 (j i)) (A2' (j i)) (ρ (j i)) (hρ (j i)) (P.comap (ψ' i))
  refine ⟨s2, A2, isCompleteModel_subalgebraTransport e.symm A2' hcomp, ?_, ?_, ι, hfin, j, B, instR, instD, instA, G, instG,
    instGf, instAct, instComm, ψ, ?_, ?_, ?_, ?_⟩
  · simpa only [hAX] using modelDominates_subalgebraTransport e.symm A2' _ hdom
  · simpa only [hAX, hπ] using isIsoOffVanishingLocus_subalgebraTransport e.symm _ A2' _ hiso
  · exact fun i => RingHom.Etale.respectsIso.2 (ψ' i) (ρ (j i)).toRingEquiv (hetale i)
  · intro i c
    show ((ψ' i (ρ (j i) (algebraMap k _ c)) : FixedPoints.subring (B i) (G i)) : B i) = _
    rw [AlgEquiv.commutes]
    exact halg i c
  · intro R hR
    have hR' : IsLocalRingOfModel k A2' (subalgebraTransport e R) := by
      refine (isLocalRingOfModel_subalgebraTransport_iff e.symm A2' (subalgebraTransport e R)).1 ?_
      rwa [subalgebraTransport_symm_subalgebraTransport]
    obtain ⟨i, Q, hQ, hRQ⟩ := hcover _ hR'
    refine ⟨i, Q, hQ, ?_⟩
    calc (R : Set K) = e.symm '' (subalgebraTransport e R : Set K') := by rw [coe_subalgebraTransport, algEquiv_symm_image_image]
      _ = e.symm '' localizationSet k (A2' (j i)) (Q.comap (ψ' i)) := by rw [hRQ]
      _ = _ := by rw [← hloc i Q, algEquiv_symm_image_image]
  · intro i
    obtain ⟨hsm, hft, κ', r, x, hκ', hT1, hT2, hshadow, hT3, hT5, hfaith, hbasis, hSG⟩ := hchart i
    refine ⟨hsm, hft, κ'.comp (e : K →+* K'), r, x, ?_, ?_, hT2, hshadow, hT3, hT5, hfaith, ?_, ?_⟩
    · intro a
      show κ' (e a) = _
      rw [← hρ (j i) a]
      exact hκ' _
    · intro q hq
      rw [← hT1 q hq]
      have hl := hloc i (q.comap (FixedPoints.subring (B i) (G i)).subtype)
      constructor
      · rintro ⟨R₀, hR₀, h1, hd⟩
        refine ⟨subalgebraTransport e R₀, (isLocalRingOfModel_subalgebraTransport_iff e AX R₀).2 hR₀, by rwa [one_mem_idealSheafTransport_iff], ?_⟩
        rw [← hl, coe_subalgebraTransport, ringDominates_algEquiv_image_iff]
        exact hd
      · rintro ⟨R₀', hR₀', h1, hd⟩
        refine ⟨subalgebraTransport e.symm R₀', (isLocalRingOfModel_subalgebraTransport_iff_symm e AX R₀').1 hR₀', ?_, ?_⟩
        · rwa [← one_mem_idealSheafTransport_iff e π, subalgebraTransport_subalgebraTransport_symm]
        · rw [← ringDominates_algEquiv_image_iff e, ← coe_subalgebraTransport, subalgebraTransport_subalgebraTransport_symm, hl]
          exact hd
    · rw [logFoliationOnChart_comp_algEquiv, ← finrank_foliationTransport e F]
      exact hbasis
    · intro p hp
      rw [logFoliationOnChart_comp_algEquiv]
      exact hSG p

end Foliation.AllRanks.Global.Assembly

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem faithfulAbelianOrbifoldChartsExistRadical_of_faithfulAbelianOrbifoldChartsExistRadicalInAlgClosed (hE : FaithfulAbelianOrbifoldChartsExistRadicalInAlgClosed.{u}) : FaithfulAbelianOrbifoldChartsExistRadical.{u} := by
  intro k K _ _ _ _ _ F hF sX AX hXc hXs hXsm π hπ hπr hGG

  let E := AlgebraicClosure K
  let g : K →ₐ[k] E := IsScalarTower.toAlgHom k K E
  let K' : IntermediateField k E := g.fieldRange
  have hmem : ∀ a : K, g a ∈ K' := fun a => g.mem_fieldRange.2 ⟨a, rfl⟩
  let h : K →ₐ[k] K' := (g.codRestrict K'.toSubalgebra fun a => hmem a)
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
  refine hasFaithfulAbelianOrbifoldChartModel_of_mapField e F AX π ?_
  exact hE k E K' halg (foliationTransport e F) (foliationTransport_lie_mem e F hF) sX (fun j => subalgebraTransport e (AX j))
    (isCompleteModel_subalgebraTransport e AX hXc) (isSmoothModel_subalgebraTransport e AX hXs)
    (fun j => by haveI := hXsm j; exact Algebra.Smooth.of_equiv (subalgebraTransportEquiv e (AX j)))
    (idealSheafTransport e π) (isCoherentIdeal_idealSheafTransport e AX π hπ) (rad_hyp_mapS e AX π hπr) (ggAtK_foliationTransport_of_one_mem_idealSheafTransport e AX π F hGG)

end Foliation.AllRanks.Global.Assembly
