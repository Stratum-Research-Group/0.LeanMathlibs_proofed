import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelConductorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isTubeNeighborhood_mono {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V V' : PointSpace k K} {C C' : Set (LocalSeminorm k K)}
    (h : IsTubeNeighborhood F V C) (hC : C' ⊆ C) (hV : V ⊆ V') : IsTubeNeighborhood F V' C' := by
  obtain ⟨hCL, U, hU, hCU, hUt⟩ := h
  refine ⟨hC.trans hCL, U, hU, hC.trans hCU, fun w hw => ?_⟩
  obtain ⟨hX, h1, R, hR, hc⟩ := hUt hw
  exact ⟨hX, h1, R, hV hR, hc⟩

theorem mem_idealIntegralClosure_of_mem_span {R : Subalgebra k K} {I : Set K} {f : K}
    (hf : f ∈ (Submodule.span R I : Set K)) : f ∈ idealIntegralClosure R I := by
  refine ⟨1, fun i => if i = 1 then -f else 0, one_pos, fun i => ?_, ?_⟩
  · show (if i = 1 then -f else 0) ∈ _
    split_ifs with h
    · subst h; rw [pow_one]; exact Submodule.neg_mem _ hf
    · exact Submodule.zero_mem _
  · simp

theorem isCosupportedIn_idealIntegralClosure_pow {X : PointSpace k K} {j0 π : IdealSheaf k K} (d : ℕ)
    (h : ∀ S ∈ X, π S ⊆ radicalIn S (j0 S)) :
    IsCosupportedIn X (fun S => idealIntegralClosure S (spanIn S ((Submodule.span S (j0 S) ^ d : Submodule S K) : Set K))) π := by
  intro S hS f hf
  obtain ⟨hfS, n, hn⟩ := h S hS hf
  refine ⟨hfS, n * d, Submodule.subset_span (mem_idealIntegralClosure_of_mem_span (Submodule.subset_span ?_))⟩
  rw [pow_mul]
  exact Submodule.subset_span (Submodule.pow_mem_pow _ hn d)

theorem isPrincipalAt_pullback_conductor_of_one_mem {X : PointSpace k K} {S : Subalgebra k K}
    (h1 : (1 : K) ∈ pullback X conductor S) : IsPrincipalAt (pullback X conductor) S := by
  refine ⟨1, ?_⟩
  simp only [pullback, spanIn]
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro f ⟨T, -, hST, hfT, -⟩
    exact Submodule.mem_span_singleton.2 ⟨⟨f, hST.1 hfT⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 h1)

theorem isPrincipalAt_congr {I J : IdealSheaf k K} {S : Subalgebra k K} (e : I S = J S) : IsPrincipalAt I S ↔ IsPrincipalAt J S := by
  unfold IsPrincipalAt; rw [e]

theorem isSncWithDivisors_congr {m : ℕ} {π π' : IdealSheaf k K} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K}
    (h : π R = π' R) (hs : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π' D R := by
  refine ⟨?_, hs.2⟩
  have hs1 := hs.1
  have e : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π' D R := by
    first
      | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul; rw [h])
      | (unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.mulI; rw [h])
  first
    | (rw [← e]; exact hs1)
    | (unfold IsSncAt at *; rw [← e]; exact hs1)
    | (unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.Snc at *; rw [← e]; exact hs1)
    | exact e ▸ hs1

theorem isCoherentIdeal_of_subset {V N : PointSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal V J) (hN : N ⊆ V) : IsCoherentIdeal N J :=
  fun A hA hAN => h A hA (hAN.trans hN)

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

section
variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem pullback_eq_self_of_mem {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
    (hJ : IsCoherentIdeal F.X J) (hS : S ∈ F.X) : pullback F.X J S = J S :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.pullback_self (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.torusGradingAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p)
    F.var hJ hS

theorem isPrincipalAt_pullback_of_mem_normalizedBlowup {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {J Ja : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hJ : ∀ R ∈ F.X, IsPrincipalAt J R)
    {R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ normalizedBlowup F.X Ja) : IsPrincipalAt (pullback F.X J) R := by
  obtain ⟨R0, hR0, j, -, -, A, -, hRA, hdom⟩ := hR
  obtain ⟨g, hg⟩ := hJ R0 hR0
  refine ⟨g, ?_⟩
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.pullback_eq_spanIn_of_dominates (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.torusGradingAxioms p) (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p)
    F.var hR0 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.isLocalSubalgebra_of_mem_spec (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) hRA) hdom, hg]
  simp only [spanIn]
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨⟨a, hdom.1 a.2⟩, rfl⟩
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2
      (Submodule.subset_span (Submodule.mem_span_singleton_self g)))

theorem mem_normalizedBlowup_iff_of_subset {X V N : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hX : IsNormalVariety X) (hV : V ⊆ X) (hN : N ⊆ V)
    {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {S T : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hT : T ∈ N) (hST : Dominates S T) :
    S ∈ normalizedBlowup V J ↔ S ∈ normalizedBlowup N J := by
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hSA, hSR⟩
    have hDomEq : R = T := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p).dom_eq hX (hV hR) (hV (hN hT))
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CoherentIdealSheaf.isLocalSubalgebra_of_mem_spec (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p) hSA) hSR hST
    exact ⟨R, hDomEq ▸ hT, j, hj, hj0, A, hA, hSA, hSR⟩
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hSA, hSR⟩
    exact ⟨R, hN hR, j, hj, hj0, A, hA, hSA, hSR⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart
