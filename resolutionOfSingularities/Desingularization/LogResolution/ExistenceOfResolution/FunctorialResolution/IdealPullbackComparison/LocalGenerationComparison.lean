import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.GradedHomConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.UnitWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.WeightZeroGeneration
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.WeightComponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.LocalGenerationComparison
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DirectSum

universe u

section

section
variable {A C : Type u} [CommRing A] [CommRing C] (𝒜 : ℤ → AddSubgroup A) (𝒞 : ℤ → AddSubgroup C)
  [GradedRing 𝒜] [GradedRing 𝒞]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.mem_map_span_of_sum (φ : A →+* C) (hφ : ∀ i, ∀ a ∈ 𝒜 i, φ a ∈ 𝒞 i) (l : ℤ) {s : C} (hs : s ∈ 𝒞 l)
    {n : ℕ} (a : Fin n → A) (b : Fin n → C) (hb : ∀ k, b k ∈ 𝒞 0) (he : s = ∑ k, φ (a k) * b k) :
    s ∈ (Ideal.span (𝒜 l : Set A)).map φ := by
  have h1 : s = ∑ k, φ (decompose 𝒜 (a k) l : A) * b k := by
    conv_lhs => rw [← decompose_of_mem_same 𝒞 hs, he]
    rw [decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coe_decompose_mul_of_right_mem_zero 𝒞 (hb k), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGradingPullback.decompose_map_of_map_mem 𝒜 𝒞 φ hφ]
  rw [h1]
  refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ?_))
  exact SetLike.coe_mem _

end

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.idealsLeComapPullback_of_localGeneration (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.LocallyGeneratedByWeightZero.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.IdealsLeComapPullback.{u} p := by
  intro Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY hsq hY2 hHom l hl
  have hL' := hL Tr hTr κ δ E E' f D D' hE hE' hf hs hD hD' f' hT h hh hY hsq hY2 hHom
  obtain ⟨-, -, -, -, -, -, -, -, hgY, -, -, hW, -⟩ := hD
  obtain ⟨-, -, -, -, -, -, -, -, hgY', -, -, hW', -⟩ := hD'
  choose N hN W hWs hle hx hgen using hL'
  refine Scheme.IdealSheafData.le_of_iSup_eq_top N ?_ fun x => ?_
  · rw [eq_top_iff]
    intro y _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hx y⟩
  · rw [hW' l (N x) (hN x), _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE (D.Il l) hY (W x) (N x) (hle x),
      hW l (W x) (hWs x)]
    refine Ideal.span_le.mpr fun s hs => ?_
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (D.gY.wt (W x)) (hgY.2.2.1 _ (hWs x)).1 (hgY.2.2.1 _ (hWs x)).2
    let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedUnitWeights.gradedRingOfInternal (D'.gY.wt (N x)) (hgY'.2.2.1 _ (hN x)).1 (hgY'.2.2.1 _ (hN x)).2
    obtain ⟨n, a, b, hb, he⟩ := hgen x s
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.mem_map_span_of_sum (D.gY.wt (W x)) (D'.gY.wt (N x)) (hY.appLE (W x).1 (N x).1 (hle x)).hom
      (fun i c hc => hHom.2 _ (hWs x) _ (hN x) (hle x) i c hc) (l : ℤ) hs a b hb he

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.LocalGenerationComparison
