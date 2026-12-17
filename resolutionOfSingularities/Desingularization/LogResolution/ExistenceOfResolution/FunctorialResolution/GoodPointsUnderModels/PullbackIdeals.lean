import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.OpenImmersionStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.MonomialIdealRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.PullbackIdeals
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S SB : Scheme.{u}}
  [IsIntegral S] [IsIntegral SB] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel SB k K) (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (ν : S ⟶ SB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.mem_pullback_ideal_iff (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' ν) (I : SB.IdealSheafData) (x : S) (V : SB.affineOpens)
    (hV : ν.base x ∈ (V : SB.Opens)) (U : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (e : (U : S.Opens) ≤ ν ⁻¹ᵁ (V : SB.Opens)) (y : S.presheaf.stalk x) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M' x y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback M.pointSpace (M.idealOfSheaf I) (M'.point x) ↔
      y ∈ ((I.comap ν).ideal U).map (S.presheaf.germ (U : S.Opens) x hx).hom := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.mem_pullback_iff_mem_map_germ M M' ν hC x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.dominates_of_isFunctionFieldCompatible M M' ν hC x) I V hV U hx e y,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I ν V U e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.pullback_ideal_eq_span_germ (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' ν) (I : SB.IdealSheafData) (x : S) (V : SB.affineOpens)
    (hV : ν.base x ∈ (V : SB.Opens)) (U : S.affineOpens) (hx : x ∈ (U : S.Opens))
    (e : (U : S.Opens) ≤ ν ⁻¹ᵁ (V : SB.Opens)) (f : Γ(S, (U : S.Opens)))
    (hf : (I.comap ν).ideal U = Ideal.span {f}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback M.pointSpace (M.idealOfSheaf I) (M'.point x) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (M'.point x) {M'.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x hx).hom f))} := by
  have hiff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.mem_pullback_ideal_iff M M' ν hC I x V hV U hx e
  rw [hf, Ideal.map_span, Set.image_singleton] at hiff
  ext t
  constructor
  · intro ht
    have htR : t ∈ M'.point x :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.pullback_idealOfSheaf_subset_point M M' ν hC x (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.dominates_of_isFunctionFieldCompatible M M' ν hC x) I V hV U hx e ht
    obtain ⟨y, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M').1 htR
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ((hiff y).1 ht)
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.mem_spanIn_singleton_iff.2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkToField M' x c, (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M').2 ⟨c, rfl⟩, ?_⟩
    rw [← hc, map_mul]
    rfl
  · intro ht
    obtain ⟨a, ha, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.mem_spanIn_singleton_iff.1 ht
    obtain ⟨c, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M').1 ha
    have h2 := (hiff (c * (S.presheaf.germ (U : S.Opens) x hx).hom f)).2
      (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
    rw [map_mul] at h2
    exact h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.one_mem_pullback_ideal_of_not_mem_support (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' ν) (I : SB.IdealSheafData) (x : S)
    (hx : x ∉ ((I.comap ν).support : Set S)) :
    (1 : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback M.pointSpace (M.idealOfSheaf I) (M'.point x) := by
  obtain ⟨V, hV, U, hxU, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.exists_affineOpens_le_preimage ν x
  have hiff := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.mem_pullback_ideal_iff M M' ν hC I x V hV U hxU e 1
  rw [map_one] at hiff
  refine hiff.2 ?_
  change x ∉ (I.comap ν).support at hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hxU, Scheme.mem_zeroLocus_iff] at hx
  push Not at hx
  obtain ⟨g, hg, hxg⟩ := hx
  rw [Scheme.mem_basicOpen _ _ _ hxU] at hxg
  rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hg) hxg]
  exact Submodule.mem_top
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodPointsUnderModels.PullbackIdeals
