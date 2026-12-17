import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.NormSphereCenteredIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNormBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBoundedProduct
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalMonomialGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToroidalWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.WittVectorInstances
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
universe u

theorem existsMonomialHull_of_existsChartWithMonomialHullGenerators (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k) (hM : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k) (hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsToricChartOfPrincipal k)
    (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hTG : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartGaussNormSupermultiplicative k) (hChartWithMonomialHullGens : EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => EquivariantSlice.ExistsChartWithMonomialHullGenerators k t) :
    EquivariantSlice.ForallFrobeniusLiftBase k fun _ t => EquivariantSlice.ExistsMonomialHull k t := by
  intro p _ κ _ _ red ee mt sb tΛ ph hW0 hpu K _ _ _ j F hsc W V Jb hW hVW hgood hJ hcos
  have := hW0.isDomain; have := hW0.isNoetherianRing_of_frobeniusLiftBase; have := hW0.charZero
  have hFp : F.p = p := by
    by_contra hne
    exact F.p_nonunit (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.isUnit_natCast_of_prime_ne hW0 F.p F.p_prime hne)
  have hC := hChartWithMonomialHullGens p κ red ee mt sb tΛ ph hW0 hpu K j F hsc W V Jb hW hVW hgood hJ hcos
  set π := pullback F.X F.π with hπdef
  set m : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ M ⊆ boundaryMonoid π R, Jb R ⊆ spanIn R M → f ∈ spanIn R M} with hmdef
  have hloc : ∀ (A : Subalgebra k K) (T : Set K), T ⊆ A → ∀ R'' ∈ spec A, (T ⊆ boundaryMonoid π R'' ∧ Jb R'' ⊆ spanIn R'' T ∧
      ∀ M ⊆ boundaryMonoid π R'', Jb R'' ⊆ spanIn R'' M → T ⊆ spanIn R'' M) → m R'' = spanIn R'' T := by
    intro A T hTA R'' hR'' ⟨hTm, hJT, hmin⟩
    ext f; constructor
    · rintro ⟨-, hf⟩; exact hf T hTm hJT
    · intro hf
      refine ⟨MonomialHull.spanIn_subset_of_subset (fun t ht => le_of_mem_spec hR'' (hTA ht)) hf, fun M hM hJM => ?_⟩
      exact Submodule.span_le.2 (hmin M hM hJM) hf
  have hmR : ∀ R ∈ V, ∃ T : Set K, T ⊆ boundaryMonoid π R ∧ T.Finite ∧ m R = spanIn R T := by
    intro R hR
    obtain ⟨A, T, -, hRA, -, hTf, hTA, hT⟩ := hC R hR
    exact ⟨T, (hT R hRA).1, hTf, hloc A T hTA R hRA (hT R hRA)⟩
  have hJne : ∀ R ∈ V, ∃ f ∈ Jb R, f ≠ 0 := by
    intro R hR
    obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
    obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hS⟩ := hJ A hA hAV
    exact ⟨f, by rw [hS R hRA]; exact subset_spanIn R S hfS, hf0⟩
  have hJsub : ∀ R ∈ V, Jb R ⊆ R := by
    intro R hR
    obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
    obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
    rw [hS R hRA]; exact MonomialHull.spanIn_subset_of_subset (fun s hs => le_of_mem_spec hRA (hSA hs))
  have hJm : ∀ R ∈ V, Jb R ⊆ m R := fun R hR f hf => ⟨hJsub R hR hf, fun M _ hJM => hJM hf⟩
  have hmIdl : IsCoherentIdeal V m := by
    refine hI.loc fun R hR => ?_
    obtain ⟨A, T, hA, hRA, hAV, -, hTA, hT⟩ := hC R hR
    refine ⟨A, T, hA, hRA, ⟨hTA, fun R'' hR'' => hloc A T hTA R'' hR'' (hT R'' hR'')⟩, ?_⟩
    obtain ⟨f, hf, hf0⟩ := hJne R hR
    by_contra hno
    push Not at hno
    have h1 := (hT R hRA).2.1 hf
    have hT0 : T ⊆ ({0} : Set K) := fun t ht => hno t ht
    exact hf0 (by simpa [spanIn] using spanIn_mono hT0 h1)
  refine ⟨m, hmIdl, fun R hR => ⟨?_, hJm R hR⟩, ?_⟩
  · obtain ⟨T, hTm, -, e⟩ := hmR R hR
    have hTmR : T ⊆ m R ∩ boundaryMonoid π R := fun t ht => ⟨by rw [e]; exact subset_spanIn R T ht, hTm ht⟩
    apply Set.Subset.antisymm
    · intro f hf; rw [e] at hf; exact spanIn_mono hTmR hf
    · rw [e]; exact Submodule.span_le.2 (fun x hx => hx.1)
  rintro w ⟨hwL, hwt⟩
  obtain ⟨-, -, R, hRV, hwR⟩ := hwt
  obtain ⟨hgd, hpr⟩ := hgood R hRV
  have hWvar : IsNormalVariety W := (hM.var hW).1
  have huniq : ∀ R₀ ∈ V, w.IsCentredAt R₀ → R₀ = R := fun R₀ h c => hP.cen_uniq hWvar (hVW.1 h) (hVW.1 hRV) c hwR
  obtain ⟨u, huL, hut, ⟨R', hR'V, huR', hRR'⟩, hag, hle, T, hTm, hJT, hTv⟩ :=
    exists_mem_normSphere_centered_idealNorm_le_of_isModel hB hV hM hP hE hTM hTG hW0 hpu K j F hFp hsc W V R w hW hVW hRV hgd hpr hwL hwR Jb hJ
  refine ⟨u, ⟨huL, hut⟩, fun R₀ hR₀ hc₀ => ?_, fun R₀ hR₀ hc₀ => ?_, ?_⟩
  · rw [huniq R₀ hR₀ hc₀]; exact ⟨R', hR'V, huR', hRR'⟩
  · rw [huniq R₀ hR₀ hc₀]; exact hag
  have hmw : idealNorm V m w = sSup (w.v '' m R) := idealNorm_eq_sSup huniq hRV hwR
  have hmRR : m R ⊆ R := fun f hf => hf.1
  have hbdd : BddAbove (w.v '' m R) := ⟨1, by rintro _ ⟨f, hf, rfl⟩; exact (hwR.2 f (hmRR hf)).1⟩
  have hm0 : 0 ≤ idealNorm V m w := by
    rw [hmw]; exact Real.sSup_nonneg (by rintro _ ⟨f, -, rfl⟩; exact w.nonneg f)
  have hu0 : 0 ≤ idealNorm V Jb u := by
    unfold idealNorm; exact Real.sSup_nonneg (by rintro _ ⟨_, _, _, f, _, rfl⟩; exact u.nonneg f)
  apply le_antisymm
  · refine hle (m R ∩ boundaryMonoid π R) (idealNorm V m w) hm0 Set.inter_subset_right ?_ ?_
    · obtain ⟨T', hT'm, -, e⟩ := hmR R hRV
      intro f hf
      have hfm := hJm R hRV hf
      rw [e] at hfm
      have hsub : T' ⊆ m R ∩ boundaryMonoid π R := fun t ht => ⟨by rw [e]; exact subset_spanIn R T' ht, hT'm ht⟩
      exact spanIn_mono hsub hfm
    · intro x hx; rw [hmw]; exact le_csSup hbdd ⟨x, hx.1, rfl⟩
  · rw [hmw]
    refine csSup_le ⟨_, ⟨0, (show (0 : K) ∈ m R from ⟨R.zero_mem, fun M _ _ => zero_mem_spanIn _ _⟩), rfl⟩⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact toFun_le_of_mem_spanIn hwR (fun t ht => (hTm ht).1) hu0 (fun t ht => hTv t ht) f (hf.2 ↑T hTm hJT)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorsorMonomialFactorization
