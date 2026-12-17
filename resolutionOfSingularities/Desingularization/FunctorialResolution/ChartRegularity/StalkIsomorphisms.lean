import Desingularization.FunctorialResolution.ChartRegularity.ChartMaps
import Desingularization.FunctorialResolution.ColonIdealSheaves.PrincipalColonFactorization
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularCharts
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.ChartRegularity.StalkIsomorphisms
open AlgebraicGeometry CategoryTheory

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.isGoodAt_of_mem_basicOpen (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (g : Γ(W.variety.X, ⊤)) (hg : g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)
    (y : (R.tower W).Y j) (hy : (R.tower W).p j y ∈ W.variety.X.basicOpen g) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt ((R.tower W).Y j) ((R.tower W).B j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.towerIdeal W (R.tower W) j) y := by
  by_contra hb
  have hs : (R.tower W).p j y ∈ R.unresolvedLocus W := ⟨y, hb, rfl⟩
  have h1 : R.unresolvedLocus W ⊆ W.variety.X.zeroLocus (U := ⊤)
      ({f | R.unresolvedLocus W ⊆ W.variety.X.zeroLocus (U := ⊤) {f}} : Set Γ(W.variety.X, ⊤)) := by
    intro x hx
    rw [Scheme.mem_zeroLocus_iff]
    intro f hf
    exact (Scheme.mem_zeroLocus_iff _ _ _).1 (hf hx) f rfl
  have h2 := h1 hs
  rw [← Scheme.zeroLocus_span] at h2
  exact (Scheme.mem_zeroLocus_iff _ _ _).1 h2 g hg hy

theorem _root_.Desingularization.FunctorialResolution.ChartRegularity.isIso_stalkMap_of_isIso_restrict {Y X : Scheme.{u}} (p : Y ⟶ X) (U : X.Opens) (hiso : IsIso (p ∣_ U)) (y : Y)
    (hy : p y ∈ U) : IsIso (p.stalkMap y) := by
  let b' : (p ⁻¹ᵁ U).toScheme := ⟨y, hy⟩
  have i1 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion U.ι)).2 ((p ∣_ U) b')
  have i2 := ((isIso_iff_isIso_stalkMap (p ∣_ U)).mp hiso).2 b'
  have i3 := (IsOpenImmersion.iff_isIso_stalkMap.mp (inferInstance : IsOpenImmersion (p ⁻¹ᵁ U).ι)).2 b'
  have h1 : IsIso ((p ∣_ U ≫ U.ι).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_comp]; exact IsIso.comp_isIso' i1 i2
  have h2 : IsIso (((p ⁻¹ᵁ U).ι ≫ p).stalkMap b') := by
    rw [Scheme.Hom.stalkMap_congr_hom _ _ (morphismRestrict_ι p U).symm b']; infer_instance
  rw [Scheme.Hom.stalkMap_comp] at h2
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ i3 h2

end

end Desingularization.FunctorialResolution.ChartRegularity.StalkIsomorphisms
