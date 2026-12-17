import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.IntegralClosureMonomialIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
universe u

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem toroidalCaseOfWeightIdealHypotheses (hIdealSheafProperties : IdealSheafProperties k) (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hNormalizedBlowupCalculus : NormalizedBlowupCalculus k) (hIcl : IntegralClosureProperties k)
    (hIclInv : IntegralClosureInvariant k) (hBB : IteratedBlowupIsBlowup k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.ToroidalCaseOfWeightIdealHypotheses k := by
  intro hIM hIQ hM5 hD1 p _ κ _ _ red ee mt sb t ph hW0 hpu K K' _ _ _ _ _ _ _ _ j F W Vt Nn Dd r T F' Vp mp hW hVt hne hinv hgood hr htors hisT hmpI hmpInv hmpM
    hVp hVpne hVpinv
  have hS : IsTorsorBlowupOverLogRegular F.toEquivariantBoundaryVariety W Vt Nn Dd r T F' mp := ⟨hW, hVt, hne, hinv, hgood, hr, htors, hisT, hmpI, hmpInv, hmpM⟩
  have hYvar : IsNormalVariety (normalizedBlowup F'.X mp) := (hNormalizedBlowupProperties.var F'.var hmpI).1
  have hYover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup F'.X mp) F'.X := (hNormalizedBlowupProperties.var F'.var hmpI).2.1.1
  have hYopen : IsOpenSubspace (normalizedBlowup F'.X mp) (normalizedBlowup F'.X mp) := ⟨subset_rfl, fun R hR => hVar.pt hYvar hR⟩
  have hπY : ∀ R ∈ normalizedBlowup F'.X mp, pullback F'.X F'.π R ⊆ R := by
    intro R hR
    have hpi := (hIdealSheafProperties.pull_idl F'.var hYopen hYover F'.idl).1
    exact (hIdealSheafProperties.at_pt hYopen hpi hR).1
  have hmonoY : ∀ l : ℤ, ∀ R ∈ normalizedBlowup F'.X mp, IsMonomialIdealAt (pullback F'.X F'.π) (weightIdeal F'.G l) R :=
    hIM p κ red ee mt sb t ph hW0 hpu K K' j F W Vt Nn Dd r T F' mp hS
  have hISmono : ∀ R ∈ normalizedBlowup F'.X mp, IsMonomialIdealAt (pullback F'.X F'.π) (weightIdealProduct F'.G r) R := by
    intro R hR
    exact MonomialIdealLocalization.weightIdealProduct_induction F'.G r (fun J => IsMonomialIdealAt (pullback F'.X F'.π) J R) (MonomialIdealLocalization.isMonomialIdealAt_spanIn_one (hπY R hR))
      (fun l J hJ => MonomialIdealLocalization.isMonomialIdealAt_idealMul (hmonoY l R hR) hJ)
  have hISQ' : IsCoherentIdeal (normalizedBlowup F'.X mp) (weightIdealProduct F'.G r) ∧ F'.G.IsHomogeneousIdeal (normalizedBlowup F'.X mp) (weightIdealProduct F'.G r) := by
    refine MonomialIdealLocalization.weightIdealProduct_induction F'.G r (fun J => IsCoherentIdeal (normalizedBlowup F'.X mp) J ∧ F'.G.IsHomogeneousIdeal (normalizedBlowup F'.X mp) J) ⟨?_, ?_⟩ ?_
    · intro A _ _
      exact ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A), ⟨1, rfl, one_ne_zero⟩,
        fun R _ => rfl⟩
    · intro A _ _ _
      exact ⟨{1}, Set.singleton_subset_iff.2 (one_mem A), fun f hf => ⟨0, by rw [hf]; exact F'.G.one⟩,
        fun R _ => rfl⟩
    · rintro l J ⟨hJ1, hJ2⟩
      obtain ⟨hI1, hI2⟩ := hIQ K K' j F.toEquivariantBoundaryVariety W Vt Nn Dd r T F' mp hS l
      exact ⟨(hIdealSheafProperties.ops hI1 hJ1).1, (hIdealSheafProperties.ops_inv hI1 hI2 hJ2).1⟩
  have hcosY : IsCosupportedIn (normalizedBlowup F'.X mp) (weightIdealProduct F'.G r) (pullback F'.X F'.π) := by
    intro R hR
    obtain ⟨_, _, T0, _, ⟨f, hfT, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt hYopen hISQ'.1 hR
    have hf : f ∈ weightIdealProduct F'.G r R := by rw [hT]; exact Submodule.subset_span hfT
    exact MonomialIdealLocalization.subset_radicalIn_of_isMonomialIdealAt (hISmono R hR) hf hf0
  have hISQ : F'.IsAdmissibleIdeal (normalizedBlowup F'.X mp) (weightIdealProduct F'.G r) := ⟨hISQ'.1, hISQ'.2, hcosY⟩
  have hXopen : IsOpenSubspace F'.X F'.X := ⟨subset_rfl, fun R hR => hVar.pt F'.var hR⟩
  have hmpQ : F'.IsAdmissibleIdeal F'.X mp := by
    refine ⟨hmpI, hmpInv, fun R hR => ?_⟩
    rw [hIdealSheafProperties.pull_self F'.var F'.idl hR]
    obtain ⟨_, _, T0, _, ⟨f, hfT, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt hXopen hmpI hR
    have hf : f ∈ mp R := by rw [hT]; exact Submodule.subset_span hfT
    exact MonomialIdealLocalization.subset_radicalIn_of_isMonomialIdealAt (hmpM R hR) hf hf0
  have hVpY : Vp ⊆ normalizedBlowup F'.X mp := hVp.1
  have hVpvar : IsNormalVariety Vp := hVar.openVar K' Vp (normalizedBlowup F'.X mp) hYvar hVp hVpne
  have hISVp : IsCoherentIdeal Vp (weightIdealProduct F'.G r) := fun A hA hAV => hISQ'.1 A hA (hAV.trans hVpY)
  have hISVpInv : F'.G.IsHomogeneousIdeal Vp (weightIdealProduct F'.G r) := fun A hA hAi hAV => hISQ'.2 A hA hAi (hAV.trans hVpY)
  refine ⟨fun l R hR => hmonoY l R (hVpY hR), ⟨weightIdealProduct F'.G r, hISVp, fun R hR => hISmono R (hVpY hR), rfl⟩, ?_⟩
  obtain ⟨J'', d, hJ''Q, hJ''eq, hJ''n⟩ := hBB K' (j + 1) F' mp (weightIdealProduct F'.G r) hmpQ hISQ
  obtain ⟨_, ⟨Jbar, hJbarQ, hquot, hnorm⟩, hopen, _⟩ :=
    hD1 K K' j F.toEquivariantBoundaryVariety W Vt Nn Dd r T F' J'' hW hVt hne hinv hr htors hisT hJ''Q
  have hm5 := hM5 p κ red ee mt sb t ph hW0 hpu K K' j F.toEquivariantBoundaryVariety F.algebraMap_mem_boundaryIdeal W Vt Nn Dd r T F' mp hS (weightIdealProduct F'.G r) Jbar d hISQ hISmono hJbarQ
    (fun w' hw' w hww => by rw [hnorm w' hw' w hww, hJ''n w' hw'])
  obtain ⟨J0, hJ0, hWeq⟩ := hW
  have hWvar : IsNormalVariety W := by rw [hWeq]; exact (hNormalizedBlowupProperties.var F.var hJ0.1).1
  have hVtvar : IsNormalVariety Vt := hVar.openVar K Vt W hWvar hVt hne
  have hnblm : normalizedBlowup Vt (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal Jbar) = normalizedBlowup Vt Jbar :=
    hNormalizedBlowupCalculus.icl hVtvar (hIcl.idl hJbarQ.1) hJbarQ.1 (fun R _ => hIcl.span.2.2.2)
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal Jbar, torusQuotient (K := K) (normalizedBlowup Vp (weightIdealProduct F'.G r)), hIcl.idl hJbarQ.1,
    hIclInv hJbarQ.1 hJbarQ.2.1, hm5, ?_, rfl⟩
  rw [hnblm, ← hquot]
  have hres := hNormalizedBlowupProperties.res hYvar hISQ'.1 hVp
  have hinvBl : F'.G.IsCoveredByHomogeneousCharts (normalizedBlowup Vp (weightIdealProduct F'.G r)) := (hNormalizedBlowupProperties.var hVpvar hISVp).2.2.2 F'.G hVpinv hISVpInv
  refine (hopen (normalizedBlowup Vp (weightIdealProduct F'.G r)) ?_ hinvBl).1
  rw [hJ''eq]; exact hres.2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
