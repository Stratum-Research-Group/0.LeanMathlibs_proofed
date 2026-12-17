import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricAdicChartNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueCharNonUnit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem pullback_boundaryIdeal_subset_of_le {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
    {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
    {V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hG : IsGoodChartSpace p F D V) (hJ : IsCoherentIdeal V J)
    {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ V) (hR' : R' ∈ normalizedBlowup V J) (hle : R ≤ R') :
    pullback F.X F.π R ⊆ pullback F.X F.π R' := by
  obtain ⟨-, -, hV, hOv, -⟩ := hG
  rw [pullback_eq_spanIn_pullback_of_le (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.idealSheafProperties p)
    (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.normalizedBlowupProperties p) F.var F.idl hV hOv hJ hR hR' hle]
  intro x hx
  exact Submodule.subset_span hx

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialContraction Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialExpansion
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem monomialExpansionPersists_of_existsCentredChart (hC : ExistsCentredChart.{u} p) (hU : ClassSumNotMemNonunitMonomialIdeal.{u} p) : MonomialExpansionPersists.{u} p := by
  intro K _ _ _ F nD D V J hG hJ hJm hcs R hR f hf
  classical
  have hπR : pullback F.X F.π R ⊆ R := MinimalExponents.pullback_subset F.var F.idl R
  have hBR : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R ⊆ R := boundaryIdealWithDivisors_subset_of_subset hπR
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R
  · refine ⟨{1}, Set.finite_singleton _, ?_, mem_spanIn_one_of_mem hf, ?_⟩
    · rintro _ rfl
      exact ⟨R.one_mem, one_ne_zero, fun x hx => ⟨hBR hx, 1, by rw [pow_one]; exact mem_spanIn_one_of_mem (hBR hx)⟩⟩
    · rintro R' hR' hRR' M - ⟨n, hn⟩ - _ rfl
      have h1' := hn 1 (pullback_boundaryIdeal_subset_of_le p hG hJ hR hR' hRR' h1)
      rwa [one_pow] at h1'
  obtain ⟨A, r, Q, e, α, β, hA, hRA, ⟨T⟩, hbd, hαR, hcen⟩ := hC K F D V hG R hR h1
  have hp : Nat.Prime p.p := Fact.out
  have hpu : ¬ IsUnit ((p : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := by
    have h := F.p_nonunit
    rwa [hG.1.1] at h
  have hTM := chartMonomialExpansionProperties_powerSeriesBaseRing.{u} p
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hmA : ∀ q ∈ Q, unitMonomial e q ∈ A := fun q hq => unitMonomial_mem_of_mem T hq
  have hβR : unitMonomial e β ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R) := by
    rw [(hbd R hRA).2]
    exact ⟨hAR (hmA β T.βint.1), 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  by_cases hf0 : f = 0
  · refine ⟨∅, Set.finite_empty, Set.empty_subset _, ?_, fun _ _ _ _ _ _ _ => Set.empty_subset _⟩
    rw [hf0]
    exact Submodule.zero_mem _
  obtain ⟨ha, -⟩ := hTM K A p Q e α β hp hpu T R hRA hαR
  obtain ⟨s, h, hexp, hfs⟩ := ha f hf hf0
  have hsQ : ∀ q ∈ s, q ∈ Q := fun q hq => hexp.1 hq
  refine ⟨(unitMonomial e) '' (s : Set (Fin r → ℤ)), s.finite_toSet.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨hAR (hmA q (hsQ q hq)), unitMonomial_ne_zero e q, fun x hx => ?_⟩
    have hx1 : x ∈ radicalIn R {unitMonomial e β} := by
      rw [← (hbd R hRA).2]
      exact SncPrincipalization.subset_radicalIn hBR hx
    obtain ⟨n, hn⟩ := T.βint.2 q (hsQ q hq)
    refine mem_radicalIn_singleton_trans hx1 ⟨hAR (hmA β T.βint.1), n, ?_⟩
    rw [← unitMonomial_nsmul, show n • β = (n • β - q) + q by abel, unitMonomial_add]
    exact mul_mem_spanIn (hAR (hmA _ hn)) (Submodule.subset_span rfl)
  · rw [hfs]
    apply sum_mem_spanIn
    intro q hq
    rw [mul_comm]
    exact mul_mem_spanIn (hexp.2.2 q hq).1 (Submodule.subset_span ⟨q, hq, rfl⟩)
  rintro R' hR' hRR' M hM ⟨n, hn⟩ hfM
  have hπup := pullback_boundaryIdeal_subset_of_le p hG hJ hR hR' hRR'
  by_cases h1' : (1 : K) ∈ pullback F.X F.π R'
  · have h1M : (1 : K) ∈ spanIn R' M := by
      have := hn 1 h1'
      rwa [one_pow] at this
    rintro _ ⟨q, hq, rfl⟩
    rw [show unitMonomial e q = unitMonomial e q * 1 from (mul_one _).symm]
    exact mul_mem_spanIn (hRR' (hAR (hmA q (hsQ q hq)))) h1M
  obtain ⟨A₄, A', Q', hRA₄, hR'A', ⟨T₄⟩, ⟨T'⟩, hQQ', hA'⟩ :=
    exists_toricAdicChart_normalizedBlowup_of_le p hG hJ hJm hcs hR hA hRA T hbd hαR hcen.2.1 hR' hRR'
  have hαR' : unitMonomial e α ∈ nonUnitsIn R' := by
    refine ⟨hRR' hαR.1, fun hu => h1' ?_⟩
    have hα' : unitMonomial e α ∈ pullback F.X F.π R' :=
      hπup (by rw [(hbd R hRA).1]; exact Submodule.subset_span rfl)
    have e1 : (1 : K) = (unitMonomial e α)⁻¹ * unitMonomial e α := (inv_mul_cancel₀ hu.2.1).symm
    rw [e1]
    unfold pullback at hα' ⊢
    exact mul_mem_spanIn hu.2.2 hα'
  obtain ⟨-, -, hc', -, -, -, -⟩ := hTM K A' p Q' e α β hp hpu T' R' hR'A' hαR'
  have hA'R' : A' ≤ R' := le_of_mem_spec hR'A'
  have hmA' : ∀ q ∈ Q', unitMonomial e q ∈ R' := fun q hq => hA'R' (unitMonomial_mem_of_mem T' hq)
  have hβR' : unitMonomial e β ∈ radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D R') := by
    obtain ⟨hβ, nb, hnb⟩ := hβR
    exact ⟨hRR' hβ, nb, Submodule.span_mono (boundaryIdealWithDivisors_subset_of_le hRR' hπup) (spanIn_mono_subalgebra hRR' hnb)⟩
  have hMform : ∀ m ∈ M, ∃ q ∈ Q', ∃ u, IsUnitIn R' u ∧ m = u * unitMonomial e q := by
    intro m hm
    obtain ⟨hmR', hm0, hmrad⟩ := hM hm
    obtain ⟨N, hN⟩ := exists_pow_div_mem_of_mem_radicalIn hm0 hmrad hβR'
    exact hc' m hmR' hm0 ⟨N, by rw [unitMonomial_nsmul]; exact hN⟩
  let E' : Set (Fin r → ℤ) := {q | q ∈ Q' ∧ unitMonomial e q ∈ spanIn R' M}
  have hE' : IsMonoidIdeal Q' E' := ⟨fun q hq => hq.1, fun a ha b hb =>
    ⟨Q'.add_mem ha.1 hb, by rw [unitMonomial_add, mul_comm]; exact mul_mem_spanIn (hmA' b hb) ha.2⟩⟩
  have hME : spanIn R' M = monomialSpanOfSet R' e E' := by
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset
      intro m hm
      obtain ⟨q, hq, u, hu, hmq⟩ := hMform m hm
      rw [hmq]
      refine mul_mem_spanIn hu.1 (Submodule.subset_span ⟨q, ⟨hq, ?_⟩, rfl⟩)
      have : unitMonomial e q = u⁻¹ * m := by
        rw [eq_inv_mul_iff_mul_eq₀ hu.2.1]
        exact hmq.symm
      rw [this]
      exact mul_mem_spanIn hu.2.2 (Submodule.subset_span hm)
    · apply spanIn_subset_spanIn_of_subset
      rintro _ ⟨q, hq, rfl⟩
      exact hq.2
  have hall := monomialExpansionMemIffMonomialsMem_of_classSumNotMem p hU hTM hpu K A₄ A' Q Q' e α β T₄ T' hQQ' hA' R hRA₄ R' hR'A' hRR' hαR'
    s h hexp E' hE' (by rw [← hfs, ← hME]; exact hfM)
  rintro _ ⟨q, hq, rfl⟩
  rw [hME]
  exact hall q hq

theorem monomialExpansionPersists_of_classSumNotMemNonunitMonomialIdeal (hU : ClassSumNotMemNonunitMonomialIdeal.{u} p) : MonomialExpansionPersists.{u} p :=
  monomialExpansionPersists_of_existsCentredChart p (exists_centered_chart p) hU

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
