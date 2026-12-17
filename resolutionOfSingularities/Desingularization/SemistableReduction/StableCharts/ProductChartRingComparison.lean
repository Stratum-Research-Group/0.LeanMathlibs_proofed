import Desingularization.SemistableReduction.StableCharts.RestrictionToThirdChart
import Desingularization.SemistableReduction.StableCharts.CompatibleFamilies
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem secondChart_sup_adjoin_le_adjoinTuple (X : ChartTowerData p K a FF ℓA) : X.C₂.R ⊔ Algebra.adjoin k (range a) ≤ (adjoinTuple K a).toSubalgebra :=
  sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_localRing X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple i))

theorem productChartRing_le_adjoinTuple (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₂ a ≤ (adjoinTuple K a).toSubalgebra := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (adjoinTuple K a).div_mem (secondChart_sup_adjoin_le_adjoinTuple X hg) (secondChart_sup_adjoin_le_adjoinTuple X hh)

theorem norm_eq_one_of_normValuation_eq_one {h : Ω} (h1 : normValuation Ω h = 1) : ‖h‖ = 1 := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  simpa [normValuation, NormedField.valuation_apply] using this

theorem isCentredPoint_extension_restrictQ_productChartRing (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleInto le_sup_left mem_adjoinTuple q) = eval₂ (restrictQ Y : K →+* Ω) a q) :
    IsCentredPoint (productChartRing X.C₂ a) ![] (Qa.comp (Subalgebra.inclusion (productChartRing_le_adjoinTuple X))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := secondChart_sup_adjoin_le_adjoinTuple X hg
  have hhA := secondChart_sup_adjoin_le_adjoinTuple X hh
  have e : (Subalgebra.inclusion (productChartRing_le_adjoinTuple X) f : adjoinTuple K a) = (⟨g, hgA⟩ : adjoinTuple K a) / (⟨h, hhA⟩ : adjoinTuple K a) := Subtype.ext (by
    simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := norm_extension_restrictQ_of_mem_sup_adjoin Y hY hg1 hga Qa hQa ⟨g, hgA⟩ hg
  have Nh := norm_extension_restrictQ_of_mem_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qa ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  simp only [AlgHom.comp_apply, e, map_div₀, norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

theorem norm_restrictQ_monomialCoordinates (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) (i : Fin X.C₂.r) (f : K) (hf : (f : Ω) = X.C₂.x i) :
    ‖restrictQ Y f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, m, hm⟩ := (X.h₃ true).le.2 i
  have heK : e ∈ K := mem_of_mem_localRing X.C₃ he
  have hxK : ∀ l, X.C₃.x l ∈ K := fun l => mem_of_mem_localRing X.C₃ (X.C₃.x_mem l).1
  have hfe : f = ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l := Subtype.ext (by
    rw [hf, hm]; push_cast; rfl)
  have hQe : ‖restrictQ Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := norm_eq_one_of_normValuation_eq_one he1
    have := (norm_restrictQ_of_mem_thirdChart Y hY ⟨e, heK⟩ he).2.2
    rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖restrictQ Y ⟨X.C₃.x l, hxK l⟩‖ = ‖X.C₃.x l‖ := fun l =>
    hY.2.1 l (IntermediateField.inclusion le_sup_left ⟨X.C₃.x l, hxK l⟩) rfl
  rw [hfe, map_mul, map_prod, norm_mul, norm_prod, hQe, one_mul]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l : K) : Ω) = e * ∏ l, X.C₃.x l ^ m l by push_cast; rfl]
  rw [norm_mul, norm_eq_one_of_normValuation_eq_one he1, one_mul, norm_prod]
  simp only [norm_zpow]

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward
