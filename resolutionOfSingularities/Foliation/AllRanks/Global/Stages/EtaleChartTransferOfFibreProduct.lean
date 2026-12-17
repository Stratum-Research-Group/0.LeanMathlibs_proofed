import Foliation.AllRanks.Global.Stages.EtaleChartTransferIdealPullback

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleChartTransfer

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Resolution Curves.GlobalStep InvariantIdeals Stages EtaleChartTransfer

set_option linter.style.haveILetI false

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def FibreProductEtaleOverCharts (Good : CoverGoodness k E) : Prop :=
  IsAlgClosed k → CharZero k → IsAlgClosed E →
  ∀ (K : IntermediateField k E), Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K) (CS : ChartSystem k E K),
    IsCoveredPair K Good F X π V Y CS →
    ∀ B, IsEtaleChart K CS.toChartFamily B → ∀ (c : CS.ι) (σ : E ≃ₐ[K] E) (P : Ideal (fibreProductNormalization K B (CS.chart c) σ)), P.IsPrime →
      IsEtaleOverAt B (fibreProductNormalization K B (CS.chart c) σ) (idealSet P) ∧ IsEtaleOverAt (autImage K σ (CS.chart c)) (fibreProductNormalization K B (CS.chart c) σ) (idealSet P)

theorem idealPullback_span_eq [IsAlgClosed k] [CharZero k] (K : IntermediateField k E) {Good : CoverGoodness k E}
    {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K} {V Y : Model k K} {CS : ChartSystem k E K}
    (hcov : IsCoveredPair K Good F X π V Y CS) (B : Subalgebra k E) (hB : IsEtaleChart K CS.toChartFamily B) (c : CS.ι)
    (σ : E ≃ₐ[K] E) (C : Subalgebra k E) (hBC : B ≤ C) (hσC : autImage K σ (CS.chart c) ≤ C) :
    spanIn C (idealOnChart K X π B) = spanIn C (σ '' idealOnChart K X π (CS.chart c)) := by
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hBase : SubalgebraSpectrumProperties k := ChartProperties.subalgebraSpectrumProperties k
  have hXv := hcov.2.1
  have hπ := hcov.2.2.1
  have hWm := hcov.2.2.2.1
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have hEtB := exists_liesOver_of_isEtaleChart K hcov B hB
  have hbB : Statement.mapToExtension K (CS.base c) ≤ CS.chart c := (hcp c).2.2.1.1.trans (hcp c).2.2.2.2.2.1
  have hEtBc := exists_liesOver_of_toE_le K hWm (hcp c).2.1 hbB
  have hbC : Statement.mapToExtension K (CS.base c) ≤ C := by
    intro x hx
    have h : σ x ∈ C := hσC ⟨x, hbB hx, rfl⟩
    rwa [algEquiv_apply_eq_of_mem_toE K σ hx] at h
  have hEtC := exists_liesOver_of_toE_le K hWm (hcp c).2.1 hbC
  have hAC : ∀ b ∈ B, (AlgEquiv.refl : E ≃ₐ[K] E) b ∈ C := fun b hb => hBC hb
  have hA'C : ∀ b ∈ CS.chart c, σ b ∈ C := fun b hb => hσC ⟨b, hb, rfl⟩
  have hloc : ∀ (Q₂ : Ideal C), Q₂.IsPrime →
      spanIn (locE C Q₂) (idealOnChart K X π B) = spanIn (locE C Q₂) (σ '' idealOnChart K X π (CS.chart c)) := by
    intro Q₂ hQ₂
    obtain ⟨R, hR, hlo⟩ := hEtC Q₂ hQ₂
    have h1 := spanIn_image_idealOnChart_eq_idealStalkE K hXv hπ AlgEquiv.refl hAC (fun Q0 hQ0 => hEtB Q0 hQ0) Q₂ hQ₂ R hR hlo
    have h2 := spanIn_image_idealOnChart_eq_idealStalkE K hXv hπ σ hA'C (fun Q0 hQ0 => hEtBc Q0 hQ0) Q₂ hQ₂ R hR hlo
    rw [AlgEquiv.coe_refl, Set.image_id] at h1
    rw [h1, h2]
  ext x
  rw [hBase.span_local, hBase.span_local]
  constructor
  · rintro h _ ⟨p, hp, rfl⟩
    have := h _ ⟨p, hp, rfl⟩
    rwa [show localizationAt C p = locE C p from rfl, hloc p hp] at this
  · rintro h _ ⟨p, hp, rfl⟩
    have := h _ ⟨p, hp, rfl⟩
    rwa [show localizationAt C p = locE C p from rfl, ← hloc p hp] at this

theorem tangentGeneratedAlongEtale_of_fibreProductEtale (Good : CoverGoodness k E) (hFib : FibreProductEtaleOverCharts Good) : TangentGeneratedAlongEtale Good := by
  intro hk hk0 hE K hKE F X π V Y CS hcov B hB θ hθ c σ P hP
  haveI := hk
  haveI : CharZero k := hk0
  obtain ⟨hE1, hE2⟩ := hFib hk hk0 hE K hKE F X π V Y CS hcov B hB c σ P hP
  obtain ⟨hBf, g1, hg1, hg1P, e1⟩ := hE1
  obtain ⟨hσf, g2, hg2, hg2P, e2⟩ := hE2
  have hg10 := InitialZigzag.ne_zero_of_not_mem_idealSet hg1P
  have hg20 := InitialZigzag.ne_zero_of_not_mem_idealSet hg2P
  have eC : IsEtaleOver B (awayE (fibreProductNormalization K B (CS.chart c) σ) (g1 * g2)) := isEtaleOver_awayE_mul hg1 hg2 hg10 hg20 e1
  have eC' : IsEtaleOver (autImage K σ (CS.chart c)) (awayE (fibreProductNormalization K B (CS.chart c) σ) (g1 * g2)) := by
    have := isEtaleOver_awayE_mul hg2 hg1 hg20 hg10 e2
    rwa [mul_comm] at this
  have hcp := hcov.2.2.2.2.2.2.2.2.1
  have hBcfg : (CS.chart c).FG := ((hcp c).2.2.2.2.2.2.1).1
  have hKBc : K ≤ fractionFieldIn (autImage K σ (CS.chart c)) := by
    intro a ha
    obtain ⟨x, hx, y, hy, -, hxy⟩ := (hcp c).1.2.1 ⟨a, ha⟩
    have e : a = σ ((x : K) : E) / σ ((y : K) : E) := by
      have h1 : σ ((x : K) : E) = ((x : K) : E) := σ.commutes x
      have h2 : σ ((y : K) : E) = ((y : K) : E) := σ.commutes y
      rw [h1, h2]
      have := congrArg (fun z : K => (z : E)) hxy
      simpa using this
    rw [e]
    exact IntermediateField.div_mem _
      (IntermediateField.subset_adjoin k _ ⟨_, (hcp c).2.2.2.2.2.1 ((hcp c).2.2.1.1 ⟨x, hx, rfl⟩), rfl⟩)
      (IntermediateField.subset_adjoin k _ ⟨_, (hcp c).2.2.2.2.2.1 ((hcp c).2.2.1.1 ⟨y, hy, rfl⟩), rfl⟩)
  have hPsub : σ '' idealOnChart K X π (CS.chart c) ⊆ autImage K σ (CS.chart c) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hx.1, rfl⟩
  have hcong := idealPullback_span_eq K hcov B hB c σ (awayE (fibreProductNormalization K B (CS.chart c) σ) (g1 * g2)) eC.1 eC'.1
  have s2 := foliationLogDerivationExtensions_etale_eq_span K hKE F (autImage K σ (CS.chart c)) (awayE (fibreProductNormalization K B (CS.chart c) σ) (g1 * g2))
    (σ '' idealOnChart K X π (CS.chart c)) (hBcfg.map _) hKBc hPsub eC'
  have hθ1 : θ ∈ foliationLogDerivationExtensions K F B (idealOnChart K X π B) := (mem_TB_iff_mem_foliationLogDerivationExtensions K F X π B θ).1 hθ
  have hθ2 := foliationLogDerivationExtensions_subset_of_isEtaleOver K F B (awayE (fibreProductNormalization K B (CS.chart c) σ) (g1 * g2)) _ (fun x (hx : x ∈ idealOnChart K X π B) => hx.1) eC θ hθ1
  rw [foliationLogDerivationExtensions_congr_spanIn K F hcong, s2] at hθ2
  obtain ⟨m, f, δ, hf, hδ, hθeq⟩ := hθ2
  refine ⟨g1 * g2, (fibreProductNormalization K B (CS.chart c) σ).mul_mem hg1 hg2, InitialZigzag.mul_not_mem_idealSet hP hg1 hg2 hg1P hg2P, m, f,
    fun l => Stages.conjDerivation K σ.symm (δ l), hf, fun l => ?_, fun x => ?_⟩
  · have h1 := conjDerivation_mem_foliationLogDerivationExtensions K F σ.symm (hδ l)
    rw [autImage_symm_autImage'', algEquiv_symm_image_image] at h1
    exact (mem_TB_iff_mem_foliationLogDerivationExtensions K F X π _ _).2 h1
  · rw [hθeq, derivation_finsetSum_apply_field]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp only [Derivation.smul_apply, smul_eq_mul, Stages.conjDerivation_apply, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]

theorem fibreProductEtaleOverCharts_of_chart (Good : CoverGoodness k E) (K : IntermediateField k E) {F : Submodule K (Derivation k K K)}
    {X : Model k K} {π : IdealSheaf k K} {V Y : Model k K} {CS : ChartSystem k E K}
    (hcov : IsCoveredPair K Good F X π V Y CS) (c' c : CS.ι) (σ : E ≃ₐ[K] E)
    (P : Ideal (fibreProductNormalization K (CS.chart c') (CS.chart c) σ)) (hP : P.IsPrime) :
    IsEtaleOverAt (CS.chart c') (fibreProductNormalization K (CS.chart c') (CS.chart c) σ) (idealSet P) ∧
      IsEtaleOverAt (autImage K σ (CS.chart c)) (fibreProductNormalization K (CS.chart c') (CS.chart c) σ) (idealSet P) :=
  (hcov.2.2.2.2.2.2.2.2.2.2.1 c' c σ).1 P hP

theorem tangentStableOnEtaleCharts_of_fibreProductEtaleOverCharts (Good : CoverGoodness k E) (hFib : FibreProductEtaleOverCharts Good) : TangentStableOnEtaleCharts Good :=
  tangentStableOnEtaleCharts_of_tangentGeneratedAlongEtale Good (tangentGeneratedAlongEtale_of_fibreProductEtale Good hFib)

end Foliation.AllRanks.Global.Stages.EtaleChartTransfer
