import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorsorBlowupHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.WeightIdealCoherence
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToroidalWeightIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LastWeightHomogeneity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.TorsorBlowupLifting
universe u

namespace IntegralClosureMonomialIdeal
variable (k : Type u) [CommRing k]

open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IntegralClosureMonomial in
theorem integralClosureMonomialIdealIsMonomial_of_expansion {mt : ℕ} (t : Fin mt → k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k)
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ExistsPersistentMinimalExpansion k t) : IntegralClosureMonomialIdealIsMonomial k t := by
  classical
  intro K _ _ _ X π₀ V p hp hpu hpπ htπ hG R hR hPr M hM
  obtain ⟨hXv, hπI, hVv, hVX, hgood⟩ := hG
  obtain ⟨A, hA, hRA, hAV⟩ := hV.pt hVv hR
  obtain ⟨hRloc, hRn, -, hRnoeth, -⟩ := hB.pt ⟨A, hA, hRA⟩
  apply Set.Subset.antisymm
  swap
  · have h1 : spanIn R (idealIntegralClosure R (spanIn R M) ∩ boundaryMonoid (pullback X π₀) R) ⊆ spanIn R (idealIntegralClosure R (spanIn R M)) :=
      spanIn_subset_spanIn le_rfl (fun x hx => subset_spanIn hx.1)
    rwa [hIc.span.1] at h1
  intro f hf
  obtain ⟨T₀, hT₀M, hT₀fin, hT₀eq⟩ := hB.fin_span (S := M) hRnoeth (fun m hm => (hM hm).1)
  have hicl : idealIntegralClosure R (spanIn R M) = idealIntegralClosure R T₀ := by rw [← hT₀eq, hIc.span.2.1]
  have hf' : f ∈ idealIntegralClosure R T₀ := hicl ▸ hf
  rcases T₀.eq_empty_or_nonempty with h0 | hne
  · obtain ⟨O, hO, hOR⟩ := hB.val_ex hRloc
    have h1 := hIc.val.1 hf' O hO hOR.1
    rw [h0] at h1
    have h2 : f = 0 := by simpa [spanIn] using h1
    rw [h2]; exact Submodule.zero_mem _
  have hT₀Mono : ∀ m ∈ T₀, m ∈ boundaryMonoid (pullback X π₀) R := fun m hm => hM (hT₀M hm)
  have hVopen : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => hV.pt hVv hR⟩
  have hπV : IsCoherentIdeal V (pullback X π₀) := (hI.pull_idl hXv hVopen hVX hπI).1
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hπV A hA hAV
  have hpow : ∀ x : K × K, ∃ n : ℕ, x.1 ∈ T₀ → x.2 ∈ S → x.2 ^ n / x.1 ∈ R := by
    intro x
    by_cases h : x.1 ∈ T₀ ∧ x.2 ∈ S
    · have hs : x.2 ∈ pullback X π₀ R := by rw [hSgen R hRA]; exact subset_spanIn h.2
      obtain ⟨-, n, hn⟩ := (hT₀Mono _ h.1).2.2 hs
      exact ⟨n, fun _ _ => div_mem_of_mem_spanIn_singleton (hT₀Mono _ h.1).2.1 hn⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose nn hnn using hpow
  obtain ⟨g, hgA, hgU, hUB⟩ := hB.spread (T := T₀ ∪ (fun x : K × K => x.2 ^ nn x / x.1) '' (T₀ ×ˢ S)) hRA
    (hT₀fin.union ((hT₀fin.prod hSfin).image _)) (by
      rintro y (hy | ⟨x, hx, rfl⟩)
      · exact (hT₀Mono y hy).1
      · exact hnn x hx.1 hx.2)
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA hgA hgU.2.1
  have hRB : R ∈ spec (away A g) := by rw [hBspec]; exact ⟨hRA, hgU⟩
  have hBA : spec (away A g) ⊆ spec A := fun R' h => by rw [hBspec] at h; exact h.1
  have hV'v : IsNormalVariety (spec (away A g)) := hV.spec_var hBc
  have hG' : IsGoodOverBase X π₀ (spec (away A g)) :=
    ⟨hXv, hπI, hV'v, fun R' h => hVX R' (hAV (hBA h)), fun R' h => hgood R' (hAV (hBA h))⟩
  have hT₀B : T₀ ⊆ away A g := fun y hy => hUB (Or.inl hy)
  obtain ⟨m₀, hm₀⟩ := hne
  have hJI : IsCoherentIdeal (spec (away A g)) (fun R' => spanIn R' T₀) :=
    hI.loc (fun R' hR' => ⟨away A g, T₀, hBc, hR', ⟨hT₀B, fun _ _ => rfl⟩, m₀, hm₀, (hT₀Mono _ hm₀).2.1⟩)
  have hmonoB : ∀ R' ∈ spec (away A g), ∀ m ∈ T₀, m ∈ boundaryMonoid (pullback X π₀) R' := by
    intro R' hR' m hm
    have hle : away A g ≤ R' := (hB.spec_iff.1 hR').2.1
    have hAle : A ≤ R' := (hB.spec_iff.1 (hBA hR')).2.1
    refine ⟨hle (hT₀B hm), (hT₀Mono m hm).2.1, ?_⟩
    rw [hSgen R' (hBA hR')]
    refine EquivariantDescent.spanIn_subset_radicalIn (hle (hT₀B hm)) (fun s hs => ⟨hAle (hSA hs), nn (m, s), ?_⟩)
    exact mem_spanIn_singleton_of_div_mem (hT₀Mono m hm).2.1 (hle (hUB (Or.inr ⟨(m, s), ⟨hm, hs⟩, rfl⟩)))
  have hJM : ∀ R' ∈ spec (away A g), IsMonomialIdealAt (pullback X π₀) (fun R' => spanIn R' T₀) R' := by
    intro R' hR'
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn le_rfl (fun m hm => subset_spanIn ⟨subset_spanIn hm, hmonoB R' hR' m hm⟩)
    · exact spanIn_subset_spanIn le_rfl (fun x hx => hx.1)
  have hfR : f ∈ R := (hIc.sub hRn (fun m hm => (hT₀Mono m hm).1) hf').1
  obtain ⟨T, -, hTM, hfT, hP⟩ :=
    hE K X π₀ (spec (away A g)) (fun R' => spanIn R' T₀) p hp hpu hpπ htπ hG' hJI hJM R hRB hPr f hfR
  have hTicl : ∀ t' ∈ T, t' ∈ idealIntegralClosure R T₀ := by
    intro t' ht
    rw [hIc.val_dom hRloc]
    intro O hO hOR
    obtain ⟨hOloc, hOn, hOg⟩ := hB.val hO
    obtain ⟨g₀, -, hg₀⟩ := hOg T₀ hT₀fin ⟨m₀, hm₀⟩
    have hsp : spanIn O (spanIn R T₀) = spanIn O {g₀} := by
      rw [← hg₀]
      exact Set.Subset.antisymm (spanIn_subset_spanIn le_rfl (spanIn_subset_spanIn hOR.1 subset_spanIn))
        (spanIn_subset_spanIn le_rfl (fun x hx => subset_spanIn (subset_spanIn hx)))
    obtain ⟨R', hR', hOR'⟩ := hN.up hV'v hJI hRB hOloc hOn hOR ⟨g₀, hsp⟩
    have hR'' := hR'
    obtain ⟨R₀, hR₀, j, hjJ, hj0, A', hA', hR'A', hd⟩ := hR''
    have hOR₀ : Dominates O R₀ := ⟨le_trans hd.1 hOR'.1, fun x hx => hOR'.2 (hd.2 hx)⟩
    have he : R₀ = R := hV.dom_eq hV'v hR₀ hRB hOloc hOR₀ hOR
    subst he
    have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.1 hR'A').1
    have hA'R' : A' ≤ R' := (hB.spec_iff.1 hR'A').2.1
    have hdiv : ∀ m ∈ T₀, m / j ∈ R' := by
      intro m hm
      apply hA'R'
      rw [hA']
      apply Algebra.subset_adjoin
      have hmem : m / j ∈ Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' spanIn R₀ T₀) :=
        Algebra.subset_adjoin (Or.inr ⟨m, subset_spanIn hm, rfl⟩)
      exact isIntegral_algebraMap (x := (⟨m / j, hmem⟩ :
        Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / j) '' spanIn R₀ T₀)))
    have hspj : spanIn R' T₀ = spanIn R' {j} := by
      apply Set.Subset.antisymm
      · exact spanIn_subset_spanIn le_rfl (fun m hm => mem_spanIn_singleton_of_div_mem hj0 (hdiv m hm))
      · refine spanIn_subset_spanIn le_rfl ?_
        rintro x rfl
        exact spanIn_subset_spanIn hd.1 subset_spanIn hjJ
    obtain ⟨m, hm, hm0, hmeq⟩ := hB.gen_of_princ hR'loc hj0 hspj
    have hNv : IsNormalVariety (normalizedBlowup (spec (away A g)) (fun R' => spanIn R' T₀)) := (hN.var hV'v hJI).1
    obtain ⟨C, hC, hR'C, -⟩ := hV.pt hNv hR'
    have hR'n : IsNormal R' := (hB.pt ⟨C, hC, hR'C⟩).2.1
    have hfm : f ∈ spanIn R' {m} := by
      rw [← hIc.princ hR'n]
      refine hIc.mono hd.1 (fun x hx => ?_) hf'
      apply hIc.span.2.2.1
      rw [← hmeq]; exact subset_spanIn hx
    have hmMono : m ∈ boundaryMonoid (pullback X π₀) R' := by
      obtain ⟨RX, hRX, hdX⟩ := hVX R₀ hR
      have hd' : Dominates R' RX := ⟨le_trans hdX.1 hd.1, fun x hx => hd.2 (hdX.2 hx)⟩
      refine ⟨hd.1 (hT₀Mono m hm).1, hm0, ?_⟩
      rw [hI.pull_at hXv hRX hR'loc hd']
      refine EquivariantDescent.spanIn_subset_radicalIn (hd.1 (hT₀Mono m hm).1) (fun s hs => ?_)
      have hs' : s ∈ pullback X π₀ R₀ := by rw [hI.pull_at hXv hRX hRloc hdX]; exact subset_spanIn hs
      obtain ⟨hsR, n, hn⟩ := (hT₀Mono m hm).2.2 hs'
      exact ⟨hd.1 hsR, n, spanIn_subset_spanIn hd.1 subset_spanIn hn⟩
    have hTm := hP R' hR' hd.1 {m} (by rintro x rfl; exact hmMono) hfm ht
    exact spanIn_subset_spanIn hOR'.1 (by rintro x rfl; exact subset_spanIn hm) hTm
  refine spanIn_subset_spanIn le_rfl (fun t' ht => subset_spanIn ?_) hfT
  exact ⟨by rw [hicl]; exact hTicl t' ht, hTM ht⟩

theorem integralClosureMonomialOfTorsorNormRelation_of_descent {mt : ℕ} (t : Fin mt → k) (hVar : VarietyProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) (hEqIntegralClosureOfEqIdealNorm : EqIntegralClosureOfEqIdealNorm k) (hIM : IntegralClosureMonomialIdealIsMonomial k t)
    (hTL : TubeLiftsToTorsor k) (hDM : MonomialNormDescendsFromSliceTorsor k t) : IntegralClosureMonomialOfTorsorNormRelation k t := by
  intro K K' _ _ _ _ _ _ _ _ j F hsc W Vt Nn Dd r T F' mp hS J' Jbar d hJ'Q hJ'M hJbarQ hnorm R hR
  have hlift := hTL K K' j F W Vt Nn Dd r T F' mp hS
  obtain ⟨A, m, hAVt, hRA, hmI, hmM, hfun⟩ :=
    hDM K K' j F hsc W Vt Nn Dd r T F' mp hS J' Jbar d hJ'Q hJ'M hJbarQ hlift hnorm R hR
  obtain ⟨hW, hVt, -, -, hgoodP, -⟩ := hS
  have hAW : IsOpenSubspace A W := ⟨hAVt.1.trans hVt.1, hAVt.2⟩
  have hJbarA : IsCoherentIdeal A Jbar := fun B hB hBA => hJbarQ.1 B hB (hBA.trans hAVt.1)
  have hloc : idealIntegralClosure R (Jbar R) = idealIntegralClosure R (m R) := (hEqIntegralClosureOfEqIdealNorm K j F W A Jbar m hW hAW hJbarA hmI hfun).1 R hRA
  have hmR : m R = spanIn R (m R ∩ boundaryMonoid (pullback F.X F.π) R) := hmM R hRA
  obtain ⟨B, hBc, hRB, hBA⟩ := hAVt.2 R hRA
  obtain ⟨J, hJQ, rfl⟩ := hW
  have hgood : IsGoodOverBase F.X F.π (spec B) := by
    refine ⟨F.var, F.idl, hVar.spec_var hBc, fun R' hR' => ?_, fun R' hR' => ?_⟩
    · exact (hNormalizedBlowupProperties.var F.var hJQ.1).2.1.1 R' (hVt.1 (hAVt.1 (hBA hR')))
    · exact (hgoodP R' (hAVt.1 (hBA hR'))).1
  show idealIntegralClosure R (Jbar R) = spanIn R (idealIntegralClosure R (Jbar R) ∩ boundaryMonoid (pullback F.X F.π) R)
  rw [hloc, hmR]
  exact hIM K F.X F.π (spec B) F.p F.p_prime F.p_nonunit F.pπ hsc hgood R hRB
    (Or.inl (hgoodP R hR).2) _ Set.inter_subset_right

end IntegralClosureMonomialIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
