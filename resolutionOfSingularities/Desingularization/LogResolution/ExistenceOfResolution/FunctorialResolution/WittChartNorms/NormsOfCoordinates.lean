import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.NormsOfCoordinates
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.isStrict_of_isStrictL {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
    {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X L γ) :
    χ.IsStrict (X.π.comap (𝟙 X.V)) (fun _ : Unit => ((X.π.comap (𝟙 X.V)).support : Set X.V)) := by
  rw [Scheme.IdealSheafData.comap_id]
  refine ⟨h.2.2.2.2.1, fun _ => ⟨Finset.univ.biUnion L, ?_, ?_⟩⟩
  · intro l hl
    obtain ⟨n, -, hn⟩ := Finset.mem_biUnion.1 hl
    exact (h.2.2.2.2.2.2.2 n).1 hn
  · rw [← X.crs.2.2.2.2.2.2.2.2.2.1, Set.preimage_iUnion]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, exists_prop]
    constructor
    · rintro ⟨n, hx⟩
      rw [(h.2.2.2.2.2.2.2 n).2] at hx
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨l, hl, hx⟩ := hx
      exact ⟨l, ⟨n, hl⟩, hx⟩
    · rintro ⟨l, ⟨n, hl⟩, hx⟩
      refine ⟨n, ?_⟩
      rw [(h.2.2.2.2.2.2.2 n).2]
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨l, hl, hx⟩

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.imagePoint_id_self {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χ j χ j :=
  ⟨rfl, by
    rw [Category.comp_id]
    exact (congrArg (· ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.spec_quotEquivOfEq_rfl (Ideal.span {j (χ.C.equation p)}))).trans (Category.id_comp _)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.norm_eq_of_span_eq (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ' x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have e : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := by
    intro c
    rw [Ideal.span_insert, h, ← Ideal.span_insert]
  simp only [e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.map_mem_span_singleton {S : Type u} [CommRing S] (j : S →+* WittVector p O) {a y : S} (hy : y ∈ Ideal.span {a}) :
    j y ∈ Ideal.span {j a} := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  exact Ideal.mem_span_singleton'.2 ⟨j c, (map_mul j c a).symm⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.normMonoidHom (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : WittVector p O →* ℝ≥0 where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ
  map_one' := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  map_mul' := ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) ξ hξ).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.norm_coordinate_of_isLift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {j : S →+* WittVector p O}
    {τ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j (C.equation p))) (l : Fin n) (hl : l ∈ C.xs) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (C.equation p)) (j (C.coord l)) = Vp.v (τ l) := by
  obtain ⟨w, hw, e⟩ := hL.1 l hl
  have hN := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hD
  rw [e, hN.2.1, hN.1, hN.2.2.2.2.2.2.2.2.2.1 w hw, mul_one]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.NormsOfCoordinates
