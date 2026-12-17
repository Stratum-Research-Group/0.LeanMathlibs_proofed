import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.BasicLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.ModelEquivalence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.Neighborhoods

section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.fg_of_toric_chart {p : ℕ} {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) : A.FG := by
  classical
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 T.toric.1
  have : Algebra.FiniteType k (AddMonoidAlgebra k Q) := AddMonoidAlgebra.finiteType_of_fg k Q
  have hP : Algebra.FiniteType k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) :=
    Algebra.FiniteType.trans (S := AddMonoidAlgebra k Q) inferInstance inferInstance
  let _ : Algebra k T.S := ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S).comp (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c))).toAlgebra
  have : IsScalarTower k (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) T.S := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hS : Algebra.FiniteType k T.S := Algebra.FiniteType.trans (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricPolynomialRing k Q T.c) hP inferInstance
  let σk : T.S →ₐ[k] K :=
    { T.σ with
      commutes' := fun a => T.σconst a }
  have hA : A = σk.range := by
    apply SetLike.coe_injective
    rw [AlgHom.coe_range, ← T.range]; rfl
  rw [hA, ← Algebra.map_top]
  exact hS.out.map σk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.localizationAway_fg [FaithfulSMul k K] {B : Subalgebra k K} (hB : B.FG) (t : K) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B t).FG := by
  classical
  obtain ⟨s, rfl⟩ := hB
  refine ⟨insert t⁻¹ s, le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away _ _
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away _ _ (Algebra.subset_adjoin hx)
  · apply Algebra.adjoin_le
    rintro x (hx | rfl)
    · exact Algebra.adjoin_mono (by intro y hy; exact Finset.mem_insert_of_mem hy) hx
    · exact Algebra.subset_adjoin (Finset.mem_insert_self _ _)

variable [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_toric_chart_neighborhood [IsDomain k] [IsNoetherianRing k] [CharZero k] {p : ℕ} {A B R : Subalgebra k K} {r : ℕ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (hB : B.FG)
    (hRA : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hRB : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B) :
    ∃ t ∈ B, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R t ∧ Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B t) Q e α) ∧ ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away B t), R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A := by
  obtain ⟨f, hf, g, hg, hfU, hgU, heq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.exists_common_basic_localization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.fg_of_toric_chart T) hB hRA hRB
  obtain ⟨T'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.nonempty_toric_chart_away T hf hfU.2.1
  refine ⟨g, hg, hgU, ⟨heq ▸ T'⟩, fun R' h => ?_⟩
  · rw [← heq] at h
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_spec_and_isUnitIn_of_mem_spec_away hf hfU.2.1 h).1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartSpreading.Neighborhoods
