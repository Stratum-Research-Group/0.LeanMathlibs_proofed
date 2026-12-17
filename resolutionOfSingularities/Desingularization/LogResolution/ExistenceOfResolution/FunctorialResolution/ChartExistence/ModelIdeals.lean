import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.UniquenessOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ValuationOnCharts.ChartSections
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.CenterOfDominatingRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.ModelIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T ⊆ R := by
  intro x hx
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => exact R.mul_mem a.2 hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.model_ideal_subset (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (I : S.IdealSheafData) (R : Subalgebra k K) : M.idealOfSheaf I R ⊆ R := by
  rintro f ⟨x, rfl, hf⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.spanIn_subset_of_subset ?_ hf
  intro g hg
  simp only [Set.mem_iUnion, Set.mem_image] at hg
  obtain ⟨U, hU, a, -, rfl⟩ := hg
  exact Algebra.subset_adjoin ⟨_, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.one_mem_model_ideal (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (I : S.IdealSheafData) (y : S) (hy : y ∉ I.support) :
    (1 : K) ∈ M.idealOfSheaf I (M.point y) := by
  rw [Scheme.IdealSheafData.mem_support_iff] at hy
  push Not at hy
  obtain ⟨U, hU⟩ := hy
  rw [Scheme.mem_zeroLocus_iff] at hU
  push Not at hU
  obtain ⟨f, hf, hyf⟩ := hU
  have hyU : y ∈ (U : S.Opens) := S.basicOpen_le f hyf
  have hunit : IsUnit ((S.presheaf.germ (U : S.Opens) y hyU).hom f) := (S.mem_basicOpen f y hyU).mp hyf
  refine ⟨y, rfl, ?_⟩
  obtain ⟨b, hb⟩ := hunit
  have hg : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y hyU).hom f)) ∈
      (⋃ U : S.affineOpens, ⋃ h : y ∈ (U : S.Opens),
        (fun a => M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y h).hom a))) '' (I.ideal U : Set Γ(S, U))) :=
    Set.mem_iUnion.mpr ⟨U, Set.mem_iUnion.mpr ⟨hyU, f, hf, rfl⟩⟩
  have hinv : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom (↑b⁻¹ : S.presheaf.stalk y)) ∈ M.point y := Algebra.subset_adjoin ⟨_, rfl⟩
  have h1 : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom (↑b⁻¹ : S.presheaf.stalk y)) *
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((S.presheaf.germ (U : S.Opens) y hyU).hom f)) = 1 := by
    rw [← hb, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  have := Submodule.smul_mem (Submodule.span (M.point y) _) (⟨_, hinv⟩ : M.point y) (Submodule.subset_span hg)
  rw [Subalgebra.smul_def, smul_eq_mul, h1] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.model_germ_generic_mem (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (W : S.Opens) (x0 : S) (hx0 : x0 ∈ W) (hgen : genericPoint S ∈ W)
    (a : Γ(S, W)) : M.φ ((S.presheaf.germ W (genericPoint S) hgen).hom a) ∈ M.point x0 := by
  have e : (S.presheaf.germ W (genericPoint S) hgen).hom a = (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x0).hom ((S.presheaf.germ W x0 hx0).hom a) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField
    rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  rw [e]
  exact Algebra.subset_adjoin ⟨_, rfl⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
  [CharP O p] [PerfectRing O p] {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.valuation_one_of_centre {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K} {R : Subalgebra k K} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) : P.seminorm 1 = 1 := by
  have h1 := h.2 1 R.one_mem
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have : ¬ P.seminorm 1 < 1 := fun hlt => (h1.2.mp hlt) hu
  exact le_antisymm h1.1 (not_lt.mp this)
end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartExistence.ModelIdeals
