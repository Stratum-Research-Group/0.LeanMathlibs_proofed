import Foliation.AllRanks.Global.Stages.QuotientChartAtClosedPointStatement
import Foliation.AllRanks.Global.Stages.QuotientChartOfClosedPoints
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.EtaleOffZLocal
import Foliation.AllRanks.Global.Stages.OneStepAssembly
namespace Foliation.AllRanks.Global.Stages.QuotientChartReduction end Foliation.AllRanks.Global.Stages.QuotientChartReduction

noncomputable section

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem _root_.Foliation.AllRanks.Global.Stages.QuotientChartReduction.offZ_comap_of_offZ [IsAlgClosed k] [Desingularization.PerfectBaseField k] (K : IntermediateField k E) {X Yl : Model k K} {π : IdealSheaf k K}
    (hX : IsNormalVariety X) (hYX : ∀ R1 ∈ Yl, ∃ R2 ∈ X, Dominates R1 R2) {B : Subalgebra k E}
    (hB1 : ∀ q : Ideal B, q.IsPrime → ∃ R ∈ Yl, LiesOverPoint K B q R)
    (C : Subalgebra k E) (hC : B ≤ C) (Q' : Ideal C) (hQ' : Q'.IsPrime) (hoff : PrimeOffZ K X π C Q') :
    PrimeOffZ K X π B (Q'.comap (Subalgebra.inclusion hC)) := by
  have hp : (Q'.comap (Subalgebra.inclusion hC)).IsPrime := Ideal.comap_isPrime _ Q'
  have hdomCB := locE_dominates_locE_comap hC Q' hQ'
  have hCloc : IsLocalSubalgebra (locE C Q') := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 ⟨Q', hQ', rfl⟩).1
  have hS'loc : IsLocalSubalgebra (restrictK K (locE C Q')) := isLocalSubalgebra_restrictK K hCloc
  obtain ⟨R, hRX, hlo, hπ⟩ := hoff
  have hSR : Dominates (restrictK K (locE C Q')) R := dominates_restrictK K hlo
  have hsep : ∀ R1 ∈ Yl, Dominates (restrictK K (locE C Q')) R1 → Dominates R1 R := by
    intro R1 hR1 hd
    obtain ⟨R2, hR2, hd2⟩ := hYX R1 hR1
    have := (ChartProperties.normalVarietyProperties k).dom_eq hX hRX hR2 hS'loc hSR (dominates_trans_field hd hd2)
    rw [this]; exact hd2
  obtain ⟨R1, hR1, hlo1⟩ := hB1 _ hp
  have hR1R : Dominates R1 R := hsep R1 hR1 (dominates_restrictK K (dominates_trans_subalgebraE hdomCB hlo1))
  exact ⟨R, hRX, dominates_trans_subalgebraE hlo1 (dominates_toE_of_dominates K hR1R), hπ⟩

end Foliation.AllRanks.Global.Stages.QuotientChart

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Stages

universe u

theorem quotientChartAtClosedPoints_of_quotientChartAtClosedPointOfChart {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E)
    (hC : QuotientChart.QuotientChartAtClosedPointOfChart k E) : QuotientChartAtClosedPoints Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov ρ n P hP S sys hch x hx hxc
  haveI := hk
  haveI := hk0
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  obtain ⟨W, hWm, hYW⟩ := exists_isNormalizedBlowupModel_isOpenIn_of_isStageChain hcov hch S.length le_rfl
  have hv : IsNormalVariety (S.coarseSpace S.length) := FieldCriterion.isNormalVariety_of_openIn_model hcov.2.1 hWm hYW ⟨x, hx⟩
  have hsys := hch.2.2.2.1 S.length le_rfl
  have hYX : ∀ R1 ∈ S.coarseSpace S.length, ∃ R2 ∈ X, Dominates R1 R2 := by
    intro R1 hR1
    obtain ⟨J, -, -, hWJ, -⟩ := hWm
    have hR1W : R1 ∈ W := hYW.1 hR1
    rw [hWJ] at hR1W
    obtain ⟨R, hRX, -, -, -, -, -, -, hdom⟩ := hR1W
    exact ⟨R, hRX, hdom⟩
  obtain ⟨a, Q, hQ, hlo⟩ := hsys.2.1.2 x hx
  obtain ⟨A0, hA0, hxA, hA0Y⟩ := (ChartProperties.normalVarietyProperties k).pt hv hx
  obtain ⟨M, hM, hloc⟩ := hsys.2.2.2.2.2.1 a Q hQ x hx hlo
  have hEtc := CoarseIdeal.isEtaleChart_constructedChart K hk hcov hP hsys a
  exact hC hk hk0 hE K hKE X π (S.coarseSpace S.length) (S.coarseSpace S.length) hv subset_rfl ((sys S.length).charts K) a hEtc.1 hEtc.2.1
    (hsys.2.2.1 a) (fun σ P'' hP'' => (hsys.2.2.2.2.1 a a σ P'' hP'').1)
    (fun C hC Q' hQ' hoff => QuotientChartReduction.offZ_comap_of_offZ K hcov.2.1 hYX (hsys.2.1.1 a) C hC Q' hQ' hoff)
    x hx hxc A0 hA0 hA0Y hxA Q hQ hlo M hM hloc

end Foliation.AllRanks.Global.Stages
