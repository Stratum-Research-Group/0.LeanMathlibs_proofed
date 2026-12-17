import Foliation.AllRanks.Global.Stages.FinalStageUnderLift
import Foliation.AllRanks.Global.Stages.FinalChartsGoodFromFreeTangent
import Foliation.AllRanks.Global.Stages.BasicOpenPieces
import Foliation.AllRanks.Global.LocalGoodness.GoodStarCongruence
import Foliation.AllRanks.Global.LocalGoodness.LogTangentBasicOpens
import Foliation.AllRanks.Global.FieldCriterion.KummerChartGoodnessBridge

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsAdmissibleAt (K : IntermediateField k E) (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K)) (X : Model k K)
    (π : IdealSheaf k K) (S : ResolutionSequence k E K) (x : Subalgebra k K) : Prop :=
  ∃ Bx : Subalgebra k E, ∃ Sx : Subgroup (E ≃ₐ[K] E),
    IsEtaleChart K (S.charts S.length) Bx ∧ (∀ σ ∈ Sx, autImage K σ Bx = Bx) ∧
    (∃! Q : Ideal Bx, Q.IsPrime ∧ LiesOverPoint K Bx Q x) ∧
    (∀ P : Ideal (fixedSubalgebra K Bx Sx), P.IsPrime → EtaleOverCoarseAt K (S.coarseSpace S.length) (fixedSubalgebra K Bx Sx) (idealSet P)) ∧
    IsAdmissibleCoverE K X π (fixedSubalgebra K Bx Sx) Bx ∧ Good K F X π Bx

theorem lastStageAdmissible_iff_forall_isAdmissibleAt (K : IntermediateField k E) (Good : CoverGoodness k E) (F : Submodule K (Derivation k K K))
    (X : Model k K) (π : IdealSheaf k K) (S : ResolutionSequence k E K) :
    LastStageGoodPointCharts K Good F X π S ↔ ∀ x ∈ S.coarseSpace S.length, IsAdmissibleAt K Good F X π S x := Iff.rfl

def LastStageAdmissibleOffZ (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      (∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧ Good K F X π (awayE ((sys S.length).chart K a) g)) →
      ∀ x ∈ S.coarseSpace S.length, PointOffZ K X π x → IsAdmissibleAt K Good F X π S x

def LastStageAdmissibleOnZ (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS → ∀ {ρ n : ℕ} (P : PresentationSystem K CS ρ n), P.IsPresentation K F X π →
    ∀ (S : ResolutionSequence k E K) (sys : ℕ → StageSystem K CS n), IsStageChain K P F X π Y S sys →
      (∀ a (Q : Ideal ((sys S.length).chart K a)), Q.IsPrime →
        ∃ g ∈ (sys S.length).chart K a, g ∉ idealSet Q ∧ Good K F X π (awayE ((sys S.length).chart K a) g)) →
      ∀ x ∈ S.coarseSpace S.length, ¬ PointOffZ K X π x → IsAdmissibleAt K Good F X π S x

theorem finalPointsHaveGoodEtaleCharts_of_lastStageAdmissibleOffZ_of_onZ (Good : CoverGoodness k E) (hOff : LastStageAdmissibleOffZ Good) (hZ : LastStageAdmissibleOnZ Good) :
    FinalPointsHaveGoodEtaleCharts Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch hgood x hx
  by_cases hoff : PointOffZ K X π x
  · exact hOff hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hgood x hx hoff
  · exact hZ hk hk0 hE K hKE F X π V Y CS hcov P hP S sys hch hgood x hx hoff

section Loc

theorem liesOver_awayE_iff (K : IntermediateField k E) {C : Subalgebra k E} {h : E} (hh : h ∈ C) (hh0 : h ≠ 0)
    (Q2 : Ideal (awayE C h)) (hQ2 : Q2.IsPrime) (R : Subalgebra k K) :
    LiesOverPoint K (awayE C h) Q2 R ↔ LiesOverPoint K C (Q2.comap (Subalgebra.inclusion (subalgebra_le_awayE C h))) R := by
  unfold LiesOverPoint
  rw [locE_awayE hh hh0 Q2 hQ2]

theorem settingMatches_liesOver_awayE_eq (K : IntermediateField k E) (W : Model k K) (J : IdealSheaf k K) {C : Subalgebra k E} {h : E}
    (hh : h ∈ C) (hh0 : h ≠ 0) (Q2 : Ideal (awayE C h)) (hQ2 : Q2.IsPrime) :
    {f | ∃ R ∈ W, LiesOverPoint K (awayE C h) Q2 R ∧ f ∈ J R} =
      {f | ∃ R ∈ W, LiesOverPoint K C (Q2.comap (Subalgebra.inclusion (subalgebra_le_awayE C h))) R ∧ f ∈ J R} := by
  ext f
  simp only [Set.mem_setOf_eq, liesOver_awayE_iff K hh hh0 Q2 hQ2]

theorem spanIn_awayE_idealOnChart_eq [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) (X : Model k K) (π : IdealSheaf k K)
    (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (C : Subalgebra k E)
    (hCX : ∀ Q : Ideal C, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K C Q R) {h : E} (hh : h ∈ C) (hh0 : h ≠ 0) :
    spanIn (awayE C h) (idealOnChart K X π C) = spanIn (awayE C h) (idealOnChart K X π (awayE C h)) := by
  apply Set.Subset.antisymm
  · show ((Submodule.span (awayE C h) (idealOnChart K X π C) : Submodule (awayE C h) E) : Set E) ⊆ _
    refine Submodule.span_le.2 (fun b hb => Submodule.subset_span ?_)
    obtain ⟨hbC, hbQ⟩ := hb
    refine ⟨subalgebra_le_awayE C h hbC, fun Q2 hQ2 => ?_⟩
    have h1 := hbQ _ (Ideal.IsPrime.comap (Subalgebra.inclusion (subalgebra_le_awayE C h)) (hK := hQ2))
    rw [locE_awayE hh hh0 Q2 hQ2, settingMatches_liesOver_awayE_eq K X π hh hh0 Q2 hQ2]
    exact h1
  · show ((Submodule.span (awayE C h) (idealOnChart K X π (awayE C h)) : Submodule (awayE C h) E) : Set E) ⊆ _
    refine Submodule.span_le.2 (fun b hb => ?_)
    obtain ⟨hbB, hbQ⟩ := hb
    have hT : idealOnChart K X π C ⊆ (awayE C h : Set E) := fun y hy => subalgebra_le_awayE C h hy.1
    refine FieldCriterion.mem_spanIn_of_mem_ideal_span (FieldCriterion.mem_ideal_span_of_forall_maximal_mem_span_locAt hT hbB (fun Q2 hQ2m => ?_))
    have hQ2 := hQ2m.isPrime
    have h1 := hbQ Q2 hQ2
    rw [locE_awayE hh hh0 Q2 hQ2, settingMatches_liesOver_awayE_eq K X π hh hh0 Q2 hQ2] at h1
    show b ∈ spanIn (locE (awayE C h) Q2) (idealOnChart K X π C)
    rw [locE_awayE hh hh0 Q2 hQ2]
    have hQ1 := Ideal.IsPrime.comap (Subalgebra.inclusion (subalgebra_le_awayE C h)) (hK := hQ2)
    have hqc := idealStalkE_subset_spanIn_locE_idealOnChart K X X hXv subset_rfl (exists_chart_spec_subset_of_isVariety K hXv) π hπ C hCX _ hQ1
    refine (Submodule.span_le.2 ?_) h1
    rintro _ ⟨f, ⟨R, hR, hlo, hf⟩, rfl⟩
    exact hqc R hR hlo ⟨f, hf, rfl⟩

theorem goodPP1_awayE [CharZero k] [IsAlgClosed k] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)
    (hXv : IsNormalVariety X) (hπ : IsCoherentIdeal X π) (C : Subalgebra k E) (hfg : C.FG) (hKC : K ≤ InvariantIdeals.fractionFieldIn C)
    (hCX : ∀ Q : Ideal C, Q.IsPrime → ∃ R ∈ X, LiesOverPoint K C Q R) {h : E} (hh : h ∈ C) (hh0 : h ≠ 0)
    (hG : goodFnOfIsGood K F X π C) : goodFnOfIsGood K F X π (awayE C h) := by
  have hPC : idealOnChart K X π C ⊆ C := fun x hx => hx.1
  have hspan := spanIn_awayE_idealOnChart_eq K X π hXv hπ C hCX hh hh0
  have hT := LocalGoodness.tsharp_congr (K := K) (F := F) hspan
  obtain ⟨⟨hfree, hfin, hrk⟩, hpg2⟩ := hG
  obtain ⟨hfree', hrk'⟩ := LocalGoodness.tsharp_away_free K hK F C hfg hKC hh hh0 hPC hfree
  have hfin' := LocalGoodness.tsharp_away_finite K hK F C hfg hKC hh hh0 hPC hfin
  have hpg2' := LocalGoodness.latticesInValuationSpans_away K F C hh hh0 hPC hpg2
  refine ⟨?_, ?_⟩
  · show Module.Free (awayE C h) (InvariantIdeals.foliationLogDerivations K F (awayE C h) (idealOnChart K X π (awayE C h))) ∧
      Module.Finite (awayE C h) (InvariantIdeals.foliationLogDerivations K F (awayE C h) (idealOnChart K X π (awayE C h))) ∧
      Module.finrank (awayE C h) (InvariantIdeals.foliationLogDerivations K F (awayE C h) (idealOnChart K X π (awayE C h))) = Module.finrank K F
    rw [← hT]; exact ⟨hfree', hfin', hrk'.trans hrk⟩
  · intro μ hμ
    have hPsub : idealOnChart K X π C ⊆ spanIn (awayE C h) (idealOnChart K X π (awayE C h)) := by
      rw [← hspan]; exact fun x hx => Submodule.subset_span hx
    have := hpg2' μ (LocalGoodness.isDivisorialCenteredOver_of_span hPsub hμ)
    show InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn (awayE C h)) μ ⊆
      InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn (awayE C h)) μ)
        (InvariantIdeals.derivationExtensions K F (awayE C h) (InvariantIdeals.foliationLogDerivations K F (awayE C h) (idealOnChart K X π (awayE C h))))
    rw [← hT]; exact this

end Loc

end Foliation.AllRanks.Global.Stages
