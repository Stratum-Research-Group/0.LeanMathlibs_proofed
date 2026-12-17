import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundaryMonoidIdealPower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfPrincipalLocus
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NonSimplicialStratumRemoval
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarSubdivisionMultiplicity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogResolutionOfToricResolution
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryMonoidPushforward Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ : Type u} [CommRing Λ] {n : ℕ} (t : Fin n → Λ)

theorem minimalExpansionPersists_of_contractMonomialSpanOfBlowup (hc : ContractMonomialSpanOfBlowup Λ t) : MinimalExpansionPersists Λ t := by
  intro K _ _ _ X π₀ V J p hp hpu hpX htX hG hJ hJm R hR hPS f hf T _ _ _ hmin R' hR' hRR' M hM hfM
  have hI := hc K X π₀ V J p hp hpu hpX htX hG hJ hJm R hR hPS R' hR' hRR' M hM
  intro s hs
  have hf' : f ∈ spanIn R ({g | g ∈ R ∧ g ∈ spanIn R' M} ∩ boundaryMonoid (pullback X π₀) R) := by
    rw [← hI]; exact ⟨hf, hfM⟩
  have h := hmin _ Set.inter_subset_right hf' hs
  rw [← hI] at h
  exact h.2

theorem existsPersistentMinimalExpansion_of_minimalExpansionPersists (hmin : ExistsMinimalMonomialExpansion Λ t) (hper : MinimalExpansionPersists Λ t) : ExistsPersistentMinimalExpansion Λ t := by
  intro K _ _ _ X π₀ V J p hp hpu hpX htX hG hJ hJm R hR hPS f hf
  obtain ⟨T, hTf, hTM, hfT, hmin'⟩ := hmin K X π₀ V p hp hpu hpX htX hG R hR hPS f hf
  exact ⟨T, hTf, hTM, hfT, hper K X π₀ V J p hp hpu hpX htX hG hJ hJm R hR hPS f hf T hTf hTM hfT hmin'⟩

theorem isMonomialIdealAt_extendByClosure_pow_mul (hB : ChartAxioms Λ) (hVar : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hE : ExistsPersistentMinimalExpansion Λ t) {K : Type u} [Field K] [Algebra Λ K]
    [FaithfulSMul Λ K] {X : PointSpace Λ K} {π₀ : IdealSheaf Λ K} {V : PointSpace Λ K} {J J' : IdealSheaf Λ K} (d p : ℕ) (hp : p.Prime)
    (hpu : ¬ IsUnit (p : Λ)) (hpX : ∀ R ∈ X, (p : K) ∈ π₀ R) (htX : ∀ R ∈ X, ∀ i, algebraMap Λ K (t i) ∈ π₀ R)
    (hGS : IsGoodOverBase X π₀ V) (hPS : ∀ R ∈ V, IsPrincipalAt (pullback X π₀) R ∨ IsSncAt (pullback X π₀) R) (hJ : IsCoherentIdeal V J)
    (hJm : ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) (hJ'm : ∀ R ∈ normalizedBlowup V J, IsMonomialIdealAt (pullback X π₀) J' R) :
    ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) (extendByClosure (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d) J')) R := by
  intro R hR
  unfold IsMonomialIdealAt
  apply le_antisymm (α := Set K)
  · intro f hf
    obtain ⟨hfR, hfI⟩ := hf
    obtain ⟨T, -, hTM, hfT, hTc⟩ := hE K X π₀ V J p hp hpu hpX htX hGS hJ hJm R hR (hPS R hR) f hfR
    refine Submodule.span_mono ?_ hfT
    intro s hs
    refine ⟨⟨(hTM hs).1, fun R' hR' hRR' => ?_⟩, hTM hs⟩
    obtain ⟨M', hM', hIM⟩ := exists_idealMul_idealPow_eq_spanIn_boundaryMonoid hB hVar hI d hGS hJm hJ'm hR'
    have hf' : f ∈ spanIn R' M' := by rw [← hIM]; exact hfI R' hR' hRR'
    rw [hIM]
    exact hTc R' hR' hRR' M' hM' hf' hs
  · intro f hf
    rw [mem_spanIn_iff] at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hx.1
    | zero => exact ⟨R.zero_mem, fun R' _ _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      exact ⟨R.add_mem hx.1 hy.1, fun R' h1 h2 => Submodule.add_mem _ (hx.2 R' h1 h2) (hy.2 R' h1 h2)⟩
    | smul r x _ hx =>
      refine ⟨R.mul_mem r.2 hx.1, fun R' h1 h2 => ?_⟩
      have : r • x = (⟨(r : K), h2 r.2⟩ : R') • x := rfl
      rw [this]
      exact Submodule.smul_mem _ _ (hx.2 R' h1 h2)

theorem isLogBlowupTransOfGoodOverBase_of_existsPersistentMinimalExpansion (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hCG : ExtensionByClosure Λ) (hBC : BlowupBlowupEqBlowupMul Λ)
    (hE : ExistsPersistentMinimalExpansion Λ t) : IsLogBlowupTransOfGoodOverBase Λ t := by
  intro K _ _ _ Xs π₀ V V₁ V₂ p hp hpu hpX htX hGS hPS h1 h2
  obtain ⟨J, hJ, hJm, rfl⟩ := h1
  obtain ⟨J', hJ', hJ'm, rfl⟩ := h2
  have hVv : IsNormalVariety V := hGS.2.2.1
  obtain ⟨hV1, hV1mod, -, -⟩ := hN.var hVv hJ
  obtain ⟨d₀, hd⟩ := hBC hVv hJ hJ'
  have hnbl := (hd d₀ le_rfl).2
  have hpJ : IsCoherentIdeal (normalizedBlowup V J) (pullback V J) := (hI.pull_idl hVv ⟨subset_rfl, fun _ hR => hV.pt hV1 hR⟩ hV1mod.1 hJ).1
  have hI₁ : IsCoherentIdeal (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d₀) J') :=
    (hI.ops ((hI.ops hpJ hpJ).2.2.1 d₀) hJ').1
  exact ⟨extendByClosure (normalizedBlowup V J) (idealMul (idealPow (pullback V J) d₀) J'), (hCG hVv hV1 hI₁).1,
    isMonomialIdealAt_extendByClosure_pow_mul t hB hV hI hE d₀ p hp hpu hpX htX hGS hPS hJ hJm hJ'm, hnbl.symm⟩

theorem existsNormalizedBlowupCompEq_of_isLogBlowupTransOfGoodOverBase (hV : VarietyProperties Λ) (hM : ModelProperties Λ) (hLC : IsLogBlowupTransOfGoodOverBase Λ t) (hMI : MonomialIdealInvariant Λ) : ExistsNormalizedBlowupCompEq Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W V m m' hW hVW hsnc hm hmm hm' hm'm
  have hgood : ∀ R ∈ V, IsLogRegular (pullback F.X F.π) R := fun R hR => let ⟨C, _⟩ := hsnc R hR; ⟨C⟩
  rcases V.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨m, hm, hmm, by rw [LogBlowupResolution.normalizedBlowup_empty, LogBlowupResolution.normalizedBlowup_empty],
      fun hIS _ _ => hMI K j F W ∅ m hW hVW hIS hgood hm hmm⟩
  obtain ⟨hWv, -, hmod, -, -, -⟩ := hM.var hW
  have hVv : IsNormalVariety V := hV.openVar K V W hWv hVW h
  have hG : IsGoodOverBase F.X F.π V := ⟨F.var, F.idl, hVv, fun R hR => hmod.1 R (hVW.1 hR), hgood⟩
  obtain ⟨m'', h1, h2, h3⟩ := hLC K F.X F.π V (normalizedBlowup V m) (normalizedBlowup (normalizedBlowup V m) m') F.p F.p_prime F.p_nonunit F.pπ hBoundaryContainsParameters hG
    (fun R hR => Or.inr (hsnc R hR)) ⟨m, hm, hmm, rfl⟩ ⟨m', hm', hm'm, rfl⟩
  exact ⟨m'', h1, h2, h3.symm, fun hIS _ _ => hMI K j F W V m'' hW hVW hIS hgood h1 h2⟩

theorem existsSncLogResolution_of_toricPrincipalizationOfGoodOverBase (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hTP : ToricPrincipalizationOfGoodOverBase Λ t) (hMI : MonomialIdealInvariant Λ) :
    ExistsSncLogResolution Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W V m hW hVW hsnc hm hmm
  have hgood : ∀ R ∈ V, IsLogRegular (pullback F.X F.π) R := fun R hR => let ⟨C, _⟩ := hsnc R hR; ⟨C⟩
  rcases V.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨m, hm, hmm, ?_, ?_, ?_, fun _ h => h⟩
    · intro R' hR'; rw [LogBlowupResolution.normalizedBlowup_empty] at hR'; exact absurd hR' (Set.notMem_empty _)
    · intro _ R' hR'; rw [LogBlowupResolution.normalizedBlowup_empty] at hR'; exact absurd hR' (Set.notMem_empty _)
    · intro R hR; exact absurd hR (Set.notMem_empty _)
  obtain ⟨hWv, -, hmod, hQ, -, -⟩ := hM.var hW
  have hVv : IsNormalVariety V := hV.openVar K V W hWv hVW h
  have hOver : LiesOver V F.X := fun R hR => hmod.1 R (hVW.1 hR)
  have hG : IsGoodOverBase F.X F.π V := ⟨F.var, F.idl, hVv, hOver, hgood⟩
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := fun A hA hAV => hQ.1 A hA (hAV.trans hVW.1)
  by_cases hπ : ∀ R ∈ V, IsMonomialIdealAt (pullback F.X F.π) (pullback F.X F.π) R
  · obtain ⟨V', ⟨m', hm', hm'm, rfl⟩, hres, htriv⟩ := hTP K F.X F.π V [m, pullback F.X F.π] F.p F.p_prime F.p_nonunit F.pπ hBoundaryContainsParameters
      hG (fun R hR => Or.inr (hsnc R hR))
      (by
        intro J hJ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        rcases hJ with rfl | rfl
        · exact ⟨hm, hmm⟩
        · exact ⟨hπV, hπ⟩)
    refine ⟨m', hm', hm'm, fun R' hR' => ⟨(hres R' hR').1, (hres R' hR').2 m (by simp)⟩, ?_, ?_,
      fun hIS _ => hMI K j F W V m' hW hVW hIS hgood hm' hm'm⟩
    · intro _ R' hR'
      obtain ⟨g, hg⟩ := (hres R' hR').2 (pullback F.X F.π) (by simp)
      obtain ⟨R, hR, hD, A, hA⟩ := LogBlowupResolution.exists_dominated_of_mem_normalizedBlowup hR'
      have heq := hI.pull_pull (J := F.π) F.var hVv hOver (hB.spec_iff.1 hA).1 ⟨R, hR, hD⟩
      exact ⟨g, heq.symm.trans hg⟩
    · intro R hR h1 h2
      refine htriv R hR (hsnc R hR) ?_
      intro J hJ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
      rcases hJ with rfl | rfl
      · exact h1
      · exact h2
  · obtain ⟨V', ⟨m', hm', hm'm, rfl⟩, hres, htriv⟩ := hTP K F.X F.π V [m] F.p F.p_prime F.p_nonunit F.pπ hBoundaryContainsParameters hG
      (fun R hR => Or.inr (hsnc R hR))
      (by
        intro J hJ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
        subst hJ
        exact ⟨hm, hmm⟩)
    refine ⟨m', hm', hm'm, fun R' hR' => ⟨(hres R' hR').1, (hres R' hR').2 m (by simp)⟩,
      fun h' => absurd h' hπ, ?_, fun hIS _ => hMI K j F W V m' hW hVW hIS hgood hm' hm'm⟩
    intro R hR h1 _
    refine htriv R hR (hsnc R hR) ?_
    intro J hJ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hJ
    subst hJ
    exact h1

theorem toricResolutionOfPrincipalBoundary_of_toricPrincipalization (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hTP : ToricPrincipalizationOfGoodOverBase Λ t)
    (hMI : MonomialIdealInvariant Λ) : ToricResolutionOfPrincipalBoundary Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W V hW hVW hgp
  have hgood : ∀ R ∈ V, IsLogRegular (pullback F.X F.π) R := fun R hR => (hgp R hR).1
  rcases V.eq_empty_or_nonempty with h | h
  · subst h
    refine ⟨unitIdeal, SimplicialReduction.isCoherentIdeal_unitIdeal ∅, fun R hR => absurd hR (Set.notMem_empty _), ?_, fun R hR => absurd hR (Set.notMem_empty _),
      fun hIS => hMI K j F W ∅ unitIdeal hW hVW hIS hgood (SimplicialReduction.isCoherentIdeal_unitIdeal ∅) (fun R hR => absurd hR (Set.notMem_empty _))⟩
    intro R' hR'; rw [NormalizedBlowupLogResolution.normalizedBlowup_empty] at hR'; exact absurd hR' (Set.notMem_empty _)
  obtain ⟨hWv, -, hmod, -, -, -⟩ := hM.var hW
  have hVv : IsNormalVariety V := hV.openVar K V W hWv hVW h
  have hOver : LiesOver V F.X := fun R hR => hmod.1 R (hVW.1 hR)
  obtain ⟨V', ⟨m, hm, hmm, rfl⟩, hres, htriv⟩ := hTP K F.X F.π V [] F.p F.p_prime F.p_nonunit F.pπ hBoundaryContainsParameters
    ⟨F.var, F.idl, hVv, hOver, hgood⟩ (fun R hR => Or.inl (hgp R hR).2) (fun J hJ => by simp at hJ)
  refine ⟨m, hm, hmm, fun R' hR' => ⟨(hres R' hR').1, ?_⟩, fun R hR hs => htriv R hR hs.1 (fun J hJ => by simp at hJ),
    fun hIS => hMI K j F W V m hW hVW hIS hgood hm hmm⟩
  obtain ⟨R, hR, hD, A, hA⟩ := NormalizedBlowupLogResolution.exists_dominated_of_mem_normalizedBlowup hR'
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hA).1
  obtain ⟨g, hg⟩ := (hgp R hR).2
  refine ⟨g, ?_⟩
  rw [← hI.pull_pull (J := F.π) F.var hVv hOver hloc ⟨R, hR, hD⟩, hI.pull_at hVv hR hloc hD, hg,
    SimplicialReduction.spanIn_spanIn_of_le hD.1]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
