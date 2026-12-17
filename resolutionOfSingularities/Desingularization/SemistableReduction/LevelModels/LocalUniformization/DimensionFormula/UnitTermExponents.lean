import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleUnitFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace ExponentInjectivity
end ExponentInjectivity
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.MonomialRadicals Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ExponentInjectivity

theorem exponentEqZeroOfIsUnitTerm_of_logChartNearGoodPoint (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk) :
    ExponentEqZeroOfIsUnitTerm vk := by
  intro K _ _ π R hR C q hq0 hU
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  set g : K := algebraMap k K ϖ with hgdef
  have hg : g ∈ R := R.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  obtain ⟨f, hfA, hfU, hgf⟩ := hB.spread (T := {g}) hRA (Set.finite_singleton g)
    (Set.singleton_subset_iff.2 hg)
  obtain ⟨hA1, hspec1⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA1 : R ∈ spec (away A f) := by rw [hspec1]; exact ⟨hRA, hfU⟩
  let π' : IdealSheaf vk K := fun R' => span R' {g}
  have hgen : IsGeneratedOn (away A f) π' {g} := ⟨hgf, fun _ _ => rfl⟩
  let C' : LogCoordinates R (π' R) := { C with
    bdry := ⟨ϖ, hϖ0, hϖ1, by
      change radical R (span R {g}) = radical R {g}
      unfold radical; rw [span_span]⟩ }
  obtain ⟨s, hsA, hsU, a₁, hLC⟩ := hG K π' (away A f) R hA1 hRA1 ⟨{g}, Set.finite_singleton g, hgen⟩ C'
  obtain ⟨_, hspec2⟩ := hB.away_chart hA1 hsA hsU.2.1
  have hRA2 : R ∈ spec (away (away A f) s) := by rw [hspec2]; exact ⟨hRA1, hsU⟩
  obtain ⟨_, hAR, hloc⟩ := hB.spec_iff.1 hRA2
  have hLC' : IsLogChart π' (away (away A f) s) C.e C.monoid C.y C.W a₁ := hLC
  obtain ⟨_, hQ, ⟨hPA, hEt⟩, hInd, -⟩ := hLC'
  have hmemP : ∀ b ∈ C.monoid, monomialTerm C.e b ∈ monoidTermAlgebra (vk := vk) C.e C.monoid C.y C.W :=
    fun b hb => Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))
  have main : ∀ q : k × (Fin C.r → ℤ), monomialTerm C.e q ∈ R → q ∈ C.monoid := by
    intro q hqR
    obtain ⟨c₀, hc0, hc1, hcq⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) C.t q
    obtain ⟨α, hα, β, hβ, hβU, hx⟩ := hloc _ hqR
    have hβ0 : β ≠ 0 := hβU.2.1
    have h2Q : ((c₀, 0) : k × (Fin C.r → ℤ)) ∈ C.monoid := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc1
    have ht1 : monomialTerm C.e (c₀ * q.1, q.2) = algebraMap k K c₀ * monomialTerm C.e q := by
      show algebraMap k K (c₀ * q.1) * _ = algebraMap k K c₀ * (algebraMap k K q.1 * _)
      rw [map_mul, mul_assoc]
    have ht2 : monomialTerm C.e ((c₀, 0) : k × (Fin C.r → ℤ)) = algebraMap k K c₀ := by simp [monomialTerm]
    have hc0K : algebraMap k K c₀ ≠ 0 := (map_ne_zero _).2 hc0
    have hb : β * (α / β) = α := by field_simp
    have key : β * monomialTerm C.e (c₀ * q.1, q.2) = α * monomialTerm C.e ((c₀, 0) : k × (Fin C.r → ℤ)) := by
      rw [ht1, ht2, hx]
      calc β * (algebraMap k K c₀ * (α / β)) = algebraMap k K c₀ * (β * (α / β)) := by ring
        _ = α * algebraMap k K c₀ := by rw [hb, mul_comm]
    obtain ⟨t, ht, htU, h', hh', heq⟩ := exists_isUnitIn_mul_eq_of_isEtaleInclusion hPA hAR hEt C.maxl (hmemP _ hcq) (hmemP _ h2Q) hα hβ hβU key
    refine mem_of_isUnitIn_mul_monomialTerm_eq hQ hInd (hPA.trans hAR) C.maxl (fun q hq h0 hi => by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨q, hq, h0, hi, rfl⟩)) ht htU hh' ?_
    rw [ht1, ht2] at heq
    apply mul_right_cancel₀ hc0K
    rw [← heq]; ring
  have hinv : monomialTerm C.e (q.1⁻¹, -q.2) = (monomialTerm C.e q)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    show algebraMap k K q.1⁻¹ * laurentMonomial C.e (-q.2) * (algebraMap k K q.1 * laurentMonomial C.e q.2) = 1
    rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ hq0, map_one, ← laurentMonomial_add, neg_add_cancel, laurentMonomial_zero, one_mul]
  exact C.sharp q (main q hU.1) hq0 (main (q.1⁻¹, -q.2) (by rw [hinv]; exact hU.2.2))

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
