import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.CenterConditions
import Desingularization.WeakFactorization.MonomialTowers.InvariantRounds.LocusConditions
import Desingularization.SemistableReduction.LogChartAlgebra.VarietyCharts
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_localizationAt_le {A : Subalgebra k K} {q q' : Ideal A} (hq : q.IsPrime) (hq' : q'.IsPrime)
    (h : _root_.Desingularization.LogRegularModels.localizationAt A q ≤ _root_.Desingularization.LogRegularModels.localizationAt A q') : q' ≤ q := by
  classical
  intro x hx
  by_contra hxq
  have hx0 : (x : K) ≠ 0 := by
    intro h0
    apply hxq
    have : x = 0 := Subtype.ext h0
    rw [this]
    exact q.zero_mem
  have hinv : (x : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A q := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨x, hxq, rfl⟩)
  obtain ⟨a, b, hb, hab⟩ :=
    (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq').1 (h hinv)
  have hb0 : (b : K) ≠ 0 := by
    intro h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact q'.zero_mem
  have hbK : (b : K) = (a : K) * (x : K) := by
    rw [eq_div_iff hb0] at hab
    calc (b : K) = ((x : K)⁻¹ * (b : K)) * (x : K) := by field_simp
      _ = (a : K) * (x : K) := by rw [hab]
  have hbA : b = a * x := Subtype.ext (by simpa using hbK)
  exact hb (hbA ▸ q'.mul_mem_left a hx)

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem generic_points_exist_of_locus_closed (hJJ : LocusClosed k) : GenericPointsExist k := by
  classical
  intro K _ _ X π II ρ₀ hin R hRX hRloc
  have hvar : Desingularization.LogRegularModels.IsNormalVariety X := hin.1.1.is_variety
  obtain ⟨A, hA, hRA, hAX⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.exists_chart_of_mem_variety hvar hRX
  obtain ⟨S, hSA, hS⟩ := hJJ K X π II ρ₀ hin A hA hAX
  obtain ⟨p, hp, rfl⟩ := hRA
  have hIp : Ideal.span {a : A | (a : K) ∈ S} ≤ p :=
    (subset_nonUnits_localizationAt_iff hSA hp).1 ((hS _ ⟨p, hp, rfl⟩).1 hRloc)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a : A | (a : K) ∈ S}) (J := p) hIp
  have hqprime : q.IsPrime := hq.isPrime
  have hIq : Ideal.span {a : A | (a : K) ∈ S} ≤ q := hq.1.2
  have hzA : _root_.Desingularization.LogRegularModels.localizationAt A q ∈
      Desingularization.LogRegularModels.spec A := ⟨q, hqprime, rfl⟩
  refine ⟨_root_.Desingularization.LogRegularModels.localizationAt A q, ⟨hAX hzA, ?_, ?_⟩, ?_⟩
  · exact (hS _ hzA).2 ((subset_nonUnits_localizationAt_iff hSA hqprime).2 hIq)
  · intro R' hR'X hR'loc hzR'
    
    have hAR' : A ≤ R' :=
      le_trans (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A q) hzR'
    have hR'spec : R' ∈ Desingularization.LogRegularModels.spec A := by
      obtain ⟨A', -, hR'A', hA'X⟩ :=
        Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.exists_chart_of_mem_variety
          hvar hR'X
      obtain ⟨p', hp', hR'eq⟩ := hR'A'
      have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
        rw [hR'eq]
        exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp'
      obtain ⟨R₀, ⟨hR₀A, hdom⟩, -⟩ :=
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hloc hAR'
      obtain ⟨O, hO, hOR'⟩ :=
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isValuationSubalgebra_dominates k hloc
      have hOR₀ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hOR' hdom
      have := hvar.2 R₀ (hAX hR₀A) R' hR'X O hO hOR₀ hOR'
      rw [← this]
      exact hR₀A
    obtain ⟨q', hq', rfl⟩ := hR'spec
    have hIq' : Ideal.span {a : A | (a : K) ∈ S} ≤ q' :=
      (subset_nonUnits_localizationAt_iff hSA hq').1 ((hS _ ⟨q', hq', rfl⟩).1 hR'loc)
    have hq'q : q' ≤ q := le_of_localizationAt_le hqprime hq' hzR'
    have hqq' : q ≤ q' := hq.2 ⟨hq', hIq'⟩ hq'q
    rw [le_antisymm hq'q hqq']
  · exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FaceProjection.localizationAt_antitone hqp

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
