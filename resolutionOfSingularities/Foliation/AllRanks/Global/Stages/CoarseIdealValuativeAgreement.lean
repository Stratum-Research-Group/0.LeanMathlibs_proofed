import Foliation.AllRanks.Global.Stages.CoarseIdealGluingPieces
import Foliation.AllRanks.Global.Stages.CoarseIdealLocalGlue
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.Stages.InitialSystemZigzag
import Foliation.AllRanks.Global.Stages.LyingOverAndGaloisTranslates

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Compat.Torification Resolution

universe u

section V

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem span_image_aut_eq_of_span_autImage_eq (σ : E ≃ₐ[K] E) {O : Subalgebra k E} {X Y : Set E}
    (h : Submodule.span (autImage K σ.symm O) X = Submodule.span (autImage K σ.symm O) Y) :
    Submodule.span O ((σ : E → E) '' X) = Submodule.span O ((σ : E → E) '' Y) := by
  have hr : ∀ r ∈ autImage K σ.symm O, σ r ∈ O := fun r hr => by simpa using (CoarseIdeal.mem_autImage_iff K).1 hr
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ Submodule.span (autImage K σ.symm O) Y := h ▸ Submodule.subset_span hz
    exact CoarseIdeal.apply_mem_span_image_of_mem_span K σ hr h1
  · rw [Submodule.span_le]
    rintro _ ⟨z, hz, rfl⟩
    have h1 : z ∈ Submodule.span (autImage K σ.symm O) X := h.symm ▸ Submodule.subset_span hz
    exact CoarseIdeal.apply_mem_span_image_of_mem_span K σ hr h1

def valuationCentreIdeal {O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (D : Subalgebra k E) (hDO : D ≤ O) : Ideal D where
  carrier := {d | (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (d : E) < 1}
  add_mem' := by
    intro x y hx hy
    have hx' : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E) < 1 := hx
    have hy' : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (y : E) < 1 := hy
    show (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation ((x : E) + (y : E)) < 1
    exact Valuation.map_add_lt _ hx' hy'
  zero_mem' := by
    show (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (0 : E) < 1
    rw [map_zero]
    exact zero_lt_one
  smul_mem' := by
    intro c x hx0
    have hx : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E) < 1 := hx0
    show (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation ((c : E) * (x : E)) < 1
    rw [map_mul]
    have hc : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (c : E) ≤ 1 := ((CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).2 (hDO c.2)
    calc (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (c : E) * (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E)
        ≤ 1 * (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E) := mul_le_mul' hc le_rfl
      _ = (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E) := one_mul _
      _ < 1 := hx

theorem valuationCentreIdeal_isPrime {O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (D : Subalgebra k E) (hDO : D ≤ O) :
    (valuationCentreIdeal hO D hDO).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : D) ∈ valuationCentreIdeal hO D hDO := htop ▸ Submodule.mem_top
    have h2 : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation ((1 : D) : E) < 1 := h1
    rw [OneMemClass.coe_one, map_one] at h2
    exact lt_irrefl _ h2
  · intro x y hxy
    have h1 : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation ((x : E) * (y : E)) < 1 := hxy
    rw [map_mul] at h1
    by_contra hcon
    push Not at hcon
    have hx : ¬ (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E) < 1 := hcon.1
    have hy : ¬ (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (y : E) < 1 := hcon.2
    have hx1 : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (x : E) = 1 :=
      le_antisymm (((CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).2 (hDO x.2)) (not_lt.1 hx)
    have hy1 : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (y : E) = 1 :=
      le_antisymm (((CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).2 (hDO y.2)) (not_lt.1 hy)
    rw [hx1, hy1, one_mul] at h1
    exact lt_irrefl _ h1

theorem locE_valuationCentreIdeal_le {O : Subalgebra k E} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) (D : Subalgebra k E) (hDO : D ≤ O) :
    locE D (valuationCentreIdeal hO D hDO) ≤ O := by
  show Algebra.adjoin k ((D : Set E) ∪ {x | ∃ b : D, b ∉ valuationCentreIdeal hO D hDO ∧ x = (b : E)⁻¹}) ≤ O
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hDO hx
  · have hb1 : (CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation (b : E) = 1 :=
      le_antisymm (((CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).2 (hDO b.2)) (not_lt.1 hb)
    refine (CoarseIdeal.mem_valuationSubringOfSubalgebra hO).1 (((CoarseIdeal.valuationSubringOfSubalgebra O hO).valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, hb1, inv_one]

end V

theorem chartIdealsAgreeOnValuationRings {k E : Type u} [Field k] [Field E] [Algebra k E] (Good : CoverGoodness k E) : ChartIdealsAgreeOnValuationRings Good := by
  intro hk h0 hE K halg F X π V Y CS hCP ρ n P hPr Yi sys hsys hopen v hmax hfin j e hj hjz
  intro O hO a b σ τ haO hbO
  haveI := h0
  set ρ : E ≃ₐ[K] E := τ.trans σ.symm with hρ
  have hO' : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra (autImage K σ.symm O) := CoarseIdeal.isValuationSubalgebra_autImage K hO σ.symm
  have hsymm : ∀ z, z ∈ autImage K σ.symm O ↔ σ z ∈ O := fun z => by
    rw [CoarseIdeal.mem_autImage_iff K]
    simp
  have haO' : sys.chart K a ≤ autImage K σ.symm O := by
    intro z hz
    rw [hsymm]
    exact haO ((CoarseIdeal.mem_autImage_iff K).2 (by simpa using hz))
  have hbO' : autImage K ρ (sys.chart K b) ≤ autImage K σ.symm O := by
    intro z hz
    rw [CoarseIdeal.mem_autImage_iff K] at hz
    rw [hsymm]
    refine hbO ((CoarseIdeal.mem_autImage_iff K).2 ?_)
    simpa [hρ] using hz
  have hC : Algebra.adjoin k ((sys.chart K a : Set E) ∪ autImage K ρ (sys.chart K b)) ≤ autImage K σ.symm O := by
    rw [Algebra.adjoin_le_iff]
    exact Set.union_subset haO' hbO'
  have hDO : fibreProductNormalization K (sys.chart K a) (sys.chart K b) ρ ≤ autImage K σ.symm O := by
    intro x hx
    have hxi : IsIntegral (Algebra.adjoin k ((sys.chart K a : Set E) ∪ autImage K ρ (sys.chart K b))) x := hx.1
    exact CoarseIdeal.mem_of_isIntegral_of_isValuationSubalgebra hO' hC hxi
  have heta := CoarseIdeal.isEtaleChart_constructedChart K hk hCP hPr hsys a
  have hetb := CoarseIdeal.isEtaleChart_constructedChart K hk hCP hPr hsys b
  have hetb' : IsEtaleChart K (sys.charts K) (autImage K ρ (sys.chart K b)) :=
    CentreLocus.isEtaleChart_autImage_chart K (sys.charts K) b hetb.1 hetb.2.1 ρ
  have hsca : IsSystemChart K (sys.charts K) (sys.chart K a) := isSystemChart_member K (sys.charts K) a
  have hscb : IsSystemChart K (sys.charts K) (sys.chart K b) := isSystemChart_member K (sys.charts K) b
  have hscb' : IsSystemChart K (sys.charts K) (autImage K ρ (sys.chart K b)) := IsSystemChart.autImage K hscb ρ
  have hDn : IsNormalDomE (fibreProductNormalization K (sys.chart K a) (sys.chart K b) ρ) :=
    isNormalDomE_fibreProductNormalization K ρ heta.1.1 hetb.1.1
  have hP := valuationCentreIdeal_isPrime hO' _ hDO
  obtain ⟨hEa, hEb, -⟩ := hsys.2.2.2.2.1 a b ρ (valuationCentreIdeal hO' _ hDO) hP
  have hglue := hj.1.2.1.2 (sys.chart K a) (autImage K ρ (sys.chart K b)) heta hetb' hsca hscb'
    (fibreProductNormalization K (sys.chart K a) (sys.chart K b) ρ) (valuationCentreIdeal hO' _ hDO) hP hDn hEa hEb
  rw [hj.1.2.2 ρ (sys.chart K b) hetb hscb] at hglue
  have hL := locE_valuationCentreIdeal_le hO' _ hDO
  have h1 : Submodule.span (autImage K σ.symm O) (j (sys.chart K a)) =
      Submodule.span (autImage K σ.symm O) ((ρ : E → E) '' j (sys.chart K b)) := by
    rw [← CoarseIdeal.span_spanIn_eq_of_le hL (j (sys.chart K a)), ← CoarseIdeal.span_spanIn_eq_of_le hL ((ρ : E → E) '' j (sys.chart K b)), hglue]
  have h2 := span_image_aut_eq_of_span_autImage_eq K σ h1
  have e : (σ : E → E) '' ((ρ : E → E) '' j (sys.chart K b)) = (τ : E → E) '' j (sys.chart K b) := by
    ext w
    simp [hρ]
  rw [e] at h2
  exact h2

end Foliation.AllRanks.Global.Stages

end
