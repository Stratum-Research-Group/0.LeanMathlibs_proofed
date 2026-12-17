import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.MonomialAdjoinPreservesCoeffs
import Desingularization.SemistableReduction.PolydiscInvariance.LocalMonomializationOfIsometricEmbedding
import Desingularization.SemistableReduction.PolydiscInvariance.PullbackChart
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseCharts
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization
universe u

namespace UnitMultipleMaps
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem essFiniteType_of_isPoint {R : Subalgebra k K} (h : IsPoint R) : Algebra.EssFiniteType k K := by
  obtain ⟨A, ⟨⟨s, hs⟩, hfr, -⟩, -⟩ := h
  refine IntermediateField.fg_top_iff.1 ⟨s, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  have hle : A ≤ (IntermediateField.adjoin k (s : Set K)).toSubalgebra := by
    rw [← hs]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
  exact div_mem (hle ha) (hle hb)

end UnitMultipleMaps

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem toricRefinementExists_of_imageChartCorrespondence (hE : Desingularization.AbsorbingWords.ExistsHahnEmbedding.{u}) (h1 : PointIsValuation k) (hTo : ChartGivesImageChart k) (hFrom : ChartOfImageComesFromChart k)
    (hMon : ImageChartCorrespondence k) : ToricRefinementExists k := by
  classical
  intro K _ _ η C Ψ hv hC hΨ
  have hK : Algebra.EssFiniteType k K := UnitMultipleMaps.essFiniteType_of_isPoint C.pt
  obtain ⟨v, hvv, hvk⟩ := h1 η hv
  obtain ⟨κ, _, _, hκ, -, hemb⟩ := hE k
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  obtain ⟨P, hP⟩ := hemb K (GaussTupleEmbedding.finite_trdeg_of_essFiniteType hK) v hvk
  have hPi : IsIsometricEmbedding η P := ⟨hv, fun f => by rw [← hvv f, ← hP f]; rfl⟩
  have hL : IsImageField P P.fieldRange := fun z => AlgHom.mem_fieldRange
  have hw := PullbackChart.isTrivialOnBase_normValuation hPi
  have hinj : Function.Injective P := P.toRingHom.injective
  obtain ⟨C1, hR1⟩ := hTo η P _ hPi hL hK C hC
  obtain ⟨hMo1, hSe1, hDe1⟩ := hMon η P _ C C1 hPi hL hR1
  obtain ⟨C2, hLE, hSe2, -, hx2, hXY, -, hR2⟩ := Desingularization.SemistableReduction.Charts.TrivialOnBase.existsToricRefinement_of_isTrivialOnBase hw _ C1 (Ψ.image P) (by
    intro ψ hψ
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hψ
    exact (hMo1 f).1 (hΨ f hf))
  obtain ⟨C3, hC3, hRefines⟩ := hFrom η P _ hPi hL hK C2
  obtain ⟨hMo3, hSe3, hDe3⟩ := hMon η P _ C3 C2 hPi hL hRefines
  have hChartMonomial := ((Desingularization.SemistableReduction.Charts.TrivialOnBase.chartMonomialProperties_of_isTrivialOnBase hw _ C1).2.2.2 C2 hLE).2
  have mem3 : ∀ f, f ∈ C3.R ↔ P f ∈ C2.R := fun f => by
    rw [← SetLike.mem_coe (x := P f), hRefines.1]
    exact hinj.mem_set_image.symm
  have mem1 : ∀ f, f ∈ C.R ↔ P f ∈ C1.R := fun f => by
    rw [← SetLike.mem_coe (x := P f), hR1.1]
    exact hinj.mem_set_image.symm
  have hRle : C.R ≤ C3.R := fun f hf => (mem3 f).2 (hLE.localRing_le ((mem1 f).1 hf))
  obtain ⟨hr1, hc1, -, hx1, -, -⟩ := hR1.2
  obtain ⟨hr3, hc3, -, hx3, -, -⟩ := hRefines.2
  obtain ⟨hr2, hc2, -, -⟩ := hXY
  refine ⟨C3, hC3, fun ψ hψ => (hSe3 ψ).2 (hSe2 _ (Finset.mem_image_of_mem P hψ)), by omega, hRle,
    fun f hf => (hMo3 f).2 (hLE.isMonomial ((hMo1 f).1 hf)), fun f hf => (hSe3 f).2 (hChartMonomial _ ((hSe1 f).1 hf)),
    fun A hA => (hDe3 A).2 (((hDe1 A).1 hA).of_isDominatedBy hLE), ?_⟩
  intro σ τ hM hk
  have hP3 : ∀ i, P (C3.x i) = C2.x (Fin.cast hr3.symm i) := fun i => by
    rw [hx3]; simp
  have hx3' : ∀ i, ∃ b : Fin C1.r → ℤ, C3.x i = ∏ j, C.x (Fin.cast hr1 j) ^ b j := by
    intro i
    obtain ⟨b, hb⟩ := hx2 (Fin.cast hr3.symm i)
    refine ⟨b, hinj ?_⟩
    rw [hP3, hb, laurentMonomial, map_prod]
    simp only [map_zpow₀, hx1]
  choose a ha using hx3'
  have hmap : (C.R ⊔ Algebra.adjoin k (Set.range C3.x)).map P =
      C1.R ⊔ Algebra.adjoin k (Set.range C2.x) := by
    rw [Algebra.map_sup, AlgHom.map_adjoin, ← Set.range_comp]
    congr 1
    · exact SetLike.coe_injective (by rw [Subalgebra.coe_map, hR1.1])
    · congr 1
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.cast hr3.symm i, (hP3 i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Fin.cast hr3 i, (hx3 i).symm⟩
  refine UnitMultipleMaps.preservesCoeffs_and_mapsToUnitMultiple_of_adjoin_monomials τ hM C.R C3.R (fun j => C.x (Fin.cast hr1 j)) (fun j => C.x_ne _) hk.1
    (fun j => hk.2 _) C3.x a ha (sup_le hRle (Algebra.adjoin_le ?_)) ?_
  · rintro _ ⟨i, rfl⟩
    exact (mem3 _).2 (by rw [hP3]; exact (C2.x_mem _).1)
  · intro f hf
    have hf2 := (mem3 f).1 hf
    rw [hR2] at hf2
    obtain ⟨G, hG, H, hH, hH1, he⟩ := hf2
    rw [← hmap] at hG hH
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hG
    obtain ⟨h, hh, rfl⟩ := Subalgebra.mem_map.1 hH
    have h0 : h ≠ 0 := fun h0 => by
      rw [h0, map_zero, map_zero] at hH1
      exact zero_ne_one hH1
    refine ⟨g, hg, h, hh, h0, (mem3 _).2 ?_, hinj (by rw [he, map_div₀])⟩
    rw [map_inv₀]
    apply C2.inv_mem _ hH1
    rw [hR2]
    exact LocalMonomialization.le_localizationAtCenterSubalgebra _ (by rw [← hmap]; exact Subalgebra.mem_map.2 ⟨h, hh, rfl⟩)

end Desingularization.SemistableReduction.CubeTranslations
