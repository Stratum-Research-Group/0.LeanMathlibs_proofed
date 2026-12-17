import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.AffineChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.spanIn_subset_rad {R : Subalgebra k K} {T S : Set K} (hS : S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R T := by
  let 𝔞 : Ideal R := Submodule.comap (Algebra.linearMap R K) (Submodule.span R T)
  have key : ∀ z : K, z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R T ↔ ∃ h : z ∈ R, (⟨z, h⟩ : R) ∈ 𝔞.radical := by
    intro z
    constructor
    · rintro ⟨hz, n, hn⟩
      exact ⟨hz, n, by
        show Algebra.linearMap R K ((⟨z, hz⟩ : R) ^ n) ∈ Submodule.span R T
        simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn] using hn⟩
    · rintro ⟨hz, n, hn⟩
      have : Algebra.linearMap R K ((⟨z, hz⟩ : R) ^ n) ∈ Submodule.span R T := hn
      exact ⟨hz, n, by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn] using this⟩
  intro z hz
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact (key 0).2 ⟨R.zero_mem, 𝔞.radical.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨hxR, hx'⟩ := (key x).1 hx
    obtain ⟨hyR, hy'⟩ := (key y).1 hy
    exact (key _).2 ⟨R.add_mem hxR hyR, 𝔞.radical.add_mem hx' hy'⟩
  | smul r x _ hx =>
    obtain ⟨hxR, hx'⟩ := (key x).1 hx
    have hm : (r : K) * x ∈ R := R.mul_mem r.2 hxR
    refine (key _).2 ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact hm, ?_⟩
    have := 𝔞.radical.mul_mem_left r hx'
    exact this
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}}
  [IsIntegral S] [IsIntegral S'] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (M' : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S' k K) (f : S' ⟶ S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.dominates_of_isFunctionFieldCompatible (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsFunctionFieldCompatible M M' f) (x' : S') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (M'.point x') (M.point (f.base x')) := by
  constructor
  · intro r hr
    obtain ⟨s, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M).1 hr
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M').2 ⟨_, hC x' s⟩
  · rintro r ⟨hr, hnu⟩
    obtain ⟨s, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M).1 hr
    have hnu' : ¬ IsUnit s := fun h => hnu ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff M s).2 h)
    refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.mem_point M').2 ⟨_, hC x' s⟩, fun hu => hnu' ?_⟩
    have hu' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M'.point x') (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.stalkToField M' x' ((f.stalkMap x').hom s)) := by
      convert hu using 1; exact hC x' s
    exact (isUnit_map_iff (f.stalkMap x').hom s).1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizationModel.isUnitIn_stalkToField_iff M' _).1 hu')
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ModelIdealLemmas.DominationAndRadicals
