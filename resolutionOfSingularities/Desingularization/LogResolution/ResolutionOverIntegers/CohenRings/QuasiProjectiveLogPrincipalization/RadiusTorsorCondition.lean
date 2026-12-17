import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LiftToRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

theorem torsorCondition_of_passesToRadiusTorsor (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hN2 : NormalizedBlowupCalculus Λ) (hP : ValuativePointProperties Λ)
    (hM : ModelProperties Λ) (hTR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricResolutionOfPrincipalBoundary Λ t) (hQP : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToRadiusTorsor Λ) (hD : RadiusTorsorOverSncDomain Λ p κ red s t φ)
    (hL : ExistsLiftToRadiusTorsor Λ p κ red s t φ) : InitialTorsorConditionOnTorusFrames Λ p κ red s t φ := by
  intro hWB K K₂ _ _ _ _ _ _ _ _ j F F₂ O _ _ _ Vp hsc hOP _hAC V r₀ T hVd hQ hπ hr hRadiusTorsor htr
  obtain ⟨⟨W₂, hW₂, hoW₂⟩, hne, hinv, hpt⟩ := hD hWB K K₂ j F F₂ T r₀ V hsc hr hRadiusTorsor hπ hVd
  have hT0 : T ≠ 0 := fun h => hRadiusTorsor.1 (h ▸ isAlgebraic_zero)
  have hW₂v : IsNormalVariety W₂ := (hM.var hW₂).1
  have hUv : IsNormalVariety (radiusTorsor F V r₀ T) := hV.openVar K₂ _ W₂ hW₂v hoW₂ hne
  have hgood : ∀ R ∈ radiusTorsor F V r₀ T, IsLogRegular (pullback F₂.X F₂.π) R := fun R hR => (hpt R hR).1
  have hmonoπ : ∀ R ∈ radiusTorsor F V r₀ T, IsMonomialIdealAt (pullback F₂.X F₂.π) (pullback F₂.X F₂.π) R := fun R hR =>
    MonomialIdealPow.isMonomialIdealAt_of_eq_spanIn_pow hr (hpt R hR).2.1 hT0 (hpt R hR).2.2
  obtain ⟨m, hmI, hmM, hsnc, -, hmInv⟩ := hTR K₂ (j + 1) F₂ hOP.2.1 W₂ _ hW₂ hoW₂
    (fun R hR => ⟨hgood R hR, ⟨T ^ r₀, (hpt R hR).2.2⟩⟩)
  have hmInv := hmInv hinv
  have hmcos : IsCosupportedIn (radiusTorsor F V r₀ T) m (pullback F₂.X F₂.π) := StableBlowupLevel.isCosupportedIn_of_isMonomialIdealAt hV hUv hmI hmM
  obtain ⟨hcq, hceq⟩ := hM.closeUp K₂ (j + 1) F₂ W₂ _ m hW₂ hoW₂ hne hinv ⟨hmI, hmInv, hmcos⟩
  have hres := hN.res hW₂v hcq.1 hoW₂
  have hcong : normalizedBlowup (radiusTorsor F V r₀ T) (extendByClosure (radiusTorsor F V r₀ T) m) = normalizedBlowup (radiusTorsor F V r₀ T) m :=
    hN.congr hceq
  have hnv := hN.var hUv hmI
  have hV0inv : F₂.G.IsCoveredByHomogeneousCharts (normalizedBlowup (radiusTorsor F V r₀ T) m) := hnv.2.2.2 F₂.G hinv hmInv
  have hV0open : IsOpenSubspace (normalizedBlowup (radiusTorsor F V r₀ T) m) (normalizedBlowup W₂ (extendByClosure (radiusTorsor F V r₀ T) m)) := by
    rw [← hcong]; exact hres.2
  have hmod : ∃ W, F₂.IsBlowupModel W ∧ IsOpenSubspace (normalizedBlowup (radiusTorsor F V r₀ T) m) W :=
    ⟨_, hM.isModel_blowup hW₂ hcq, hV0open⟩
  have hloc : ∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m, IsLocalSubalgebra R := fun R hR => TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hV0open hR
  have hV0ne : (normalizedBlowup (radiusTorsor F V r₀ T) m).Nonempty := by
    obtain ⟨R, hR⟩ := hne
    obtain ⟨R', hR', -⟩ := hN2.surj hUv hnv.2.1 hloc hR
    exact ⟨R', hR'⟩
  have hptV0 : ∀ R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m, T ∈ R ∧ pullback F₂.X F₂.π R = spanIn R {T ^ r₀} := by
    intro R hR
    obtain ⟨R', hR', hd⟩ := TowerBlowupStep.exists_dominates_of_mem_normalizedBlowup hR
    obtain ⟨-, hT', e'⟩ := hpt R' hR'
    refine ⟨hd.1 hT', ?_⟩
    have hR'loc : IsLocalSubalgebra R' := TowerBlowupStep.isLocalSubalgebra_of_isOpenSubspace hoW₂ hR'
    obtain ⟨R₀, hR₀, hd0⟩ : ∃ R₀ ∈ F₂.X, Dominates R' R₀ := by
      by_contra hc
      have hT'r : T ^ r₀ ∈ pullback F₂.X F₂.π R' := by
        show T ^ r₀ ∈ frameBoundaryIdeal F₂ R'
        rw [e']; exact CoherentIdeal.subset_spanIn R' _ rfl
      have hempty : {f | ∃ R₀ ∈ F₂.X, Dominates R' R₀ ∧ f ∈ F₂.π R₀} = (∅ : Set K₂) := by
        ext f
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨R₀, hR₀, hd0, -⟩
        exact hc ⟨R₀, hR₀, hd0⟩
      unfold pullback at hT'r
      rw [hempty] at hT'r
      simp [spanIn] at hT'r
      exact hT0 hT'r.1
    have e1 := hI.pull_at (J := F₂.π) F₂.var hR₀ (hloc R hR) (StableBlowupLevel.dominates_trans hd hd0)
    have e2 := hI.pull_at (J := F₂.π) F₂.var hR₀ hR'loc hd0
    have e2' : pullback F₂.X F₂.π R' = spanIn R' {T ^ r₀} := e'
    rw [e1, ← CoherentIdeal.spanIn_spanIn hd.1, ← e2, e2', CoherentIdeal.spanIn_spanIn hd.1]
  have hQ₂ : Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F₂) := by
    obtain ⟨J, hJ, hXJ⟩ := (hM.self F).1
    have hop : IsOpenSubspace F.X (normalizedBlowup F.X J) := by
      rw [← hXJ]; exact ⟨subset_rfl, fun R hR => hV.pt F.var hR⟩
    exact hQP K j F J F.X F.π unitIdeal r₀ K₂ T F₂ hQ hJ hop ⟨⊤, hV.top F.var⟩ F.inv hr F.idl
      (hI.ops F.idl F.idl).2.2.2.2 F.πinv (hI.ops_inv F.idl F.πinv F.πinv).2.2.2.2 hRadiusTorsor.1 hRadiusTorsor.2.1 hRadiusTorsor.2.2.1
      hRadiusTorsor.2.2.2.2.2.1 hRadiusTorsor.2.2.2.2.2.2.1
  have hinvm : IsInvertibleMonomialIdeal F₂ (normalizedBlowup (radiusTorsor F V r₀ T) m) (principalIdeal T) := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA hAV
      have hTA : T ∈ A := hB.mem_local.2 (fun R hR => (hptV0 R (hAV hR)).1)
      exact ⟨{T}, Set.finite_singleton T, Set.singleton_subset_iff.2 hTA, ⟨T, rfl, hT0⟩, fun R _ => rfl⟩
    · intro A hA hGA hAV
      have hTA : T ∈ A := hB.mem_local.2 (fun R hR => (hptV0 R (hAV hR)).1)
      refine ⟨{T}, Set.singleton_subset_iff.2 hTA, ?_, fun R _ => rfl⟩
      intro f hf
      rw [Set.mem_singleton_iff] at hf
      exact ⟨_, hf ▸ hRadiusTorsor.2.2.2.2.2.2.1⟩
    · intro R hR
      exact ⟨T, (MonomialIdealPow.mem_boundaryMonoid_of_eq_spanIn_pow hr (hptV0 R hR).1 hT0 (hptV0 R hR).2).1, rfl⟩
  refine ⟨normalizedBlowup (radiusTorsor F V r₀ T) m, m, hmI, hmInv, hmM, rfl, ⟨hmod, hV0ne, hsnc, hV0inv, trivial⟩,
    ⟨hmod, hsnc, hV0inv, trivial, hQ₂, hinvm, ?_,
      fun R hR => htr _ (hM.isModel_blowup hW₂ hcq) R (hV0open.1 hR)⟩, ?_⟩
  · intro R hR t ht
    rw [(hptV0 R hR).2]
    exact MonomialIdealPow.spanIn_pow_eq_of_spanIn_eq ht r₀
  · intro w hw
    obtain ⟨w₂, ⟨⟨hX, h1, R', hR', hc'⟩, hw₂L⟩, hres₂⟩ := hL hWB K K₂ j F F₂ T r₀ V hsc hr hRadiusTorsor hπ hVd w hw
    have htube : w₂ ∈ F₂.tube F₂.X := by
      rw [← (hM.var hW₂).2.2.2.2.1]
      exact ⟨hX, h1, R', hoW₂.1 hR', hc'⟩
    obtain ⟨R, ⟨hR, hcR⟩, -⟩ := hM.centre (hM.isModel_blowup hW₂ hcq) htube
    obtain ⟨R'', hR'', hd⟩ := TowerBlowupStep.exists_dominates_of_mem_normalizedBlowup hR
    have e : R'' = R' := hP.cen_uniq hW₂v hR'' (hoW₂.1 hR') (MonomialIdealPow.isCentredAt_of_dominates hcR hd) hc'
    have hRV0 : R ∈ normalizedBlowup (radiusTorsor F V r₀ T) m := by
      rw [← hcong, hres.1]
      exact ⟨hR, R', hR', e ▸ hd⟩
    exact ⟨w₂, ⟨⟨hX, h1, R, hRV0, hcR⟩, hw₂L⟩, hres₂⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
