import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SeparatingResidueBasis
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueBasisAndParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries IsLocalRing
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

namespace GoodnessDescendsFromGenericTranslate
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.isUnitIn_algebraMap_iff (H : Hypotheses τ z ξ π) (a : k) (haz : algebraMap k K a ∈ z) :
    IsUnitIn ξ (algebraMap k K a) ↔ IsUnitIn z (algebraMap k K a) := by
  classical
  rw [H.gen.2 _ haz]
  have hτa : τ (algebraMap k K a) = C (algebraMap k K a) := by
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  constructor
  · rintro ⟨d, hd⟩
    rw [hτa, coeff_C] at hd
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd.2.1
  · intro h
    exact ⟨0, by rw [hτa, coeff_C, if_pos rfl]; exact h⟩

theorem Hypotheses.exists_logCoordinates_monoid_eq_and_isUnitIn_div [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hQ : TermMemMonomialsAndNonUnitIff vk) (hCF : ContractionFinitelyGenerated vk)
    (hCA : ExistsResidueBasisAndParametersAtPoint vk) (H : Hypotheses τ z ξ π) (c : LogCoordinates ξ (π ξ)) :
    ∃ c' : LogCoordinates z (π z), ∃ h : c'.r = c.r,
      (∀ q : k × (Fin c'.r → ℤ), q ∈ c'.monoid ↔ (q.1, fun i => q.2 (Fin.cast h.symm i)) ∈ c.monoid) ∧
      ∀ i, IsUnitIn ξ ((c'.e i : K) / c.e (Fin.cast h i)) := by
  have hc0 := H.exists_algebraMap_mem_ideal_valuation_lt_one hB hK H.lev
  have hcM := fun b hb0 hb1 => H.algebraMap_mem_monomials hB hK H.lev hQ c b hb0 hb1
  obtain ⟨e', he', hcoord⟩ := H.exists_logCoordinates hB hA hK hQ hCF H.lev hc0 hcM c
  obtain ⟨d', W', hres, hsep, hd, y', hmaxl⟩ := hCA τ z ξ π H.move H.lev H.pt H.keep H.gen H.sub H.ne H.ext H.hrad
    H.vert H.exists_eq_span_singleton_of_isGenericTranslate H.pkeep H.rξ c e' he'
  obtain ⟨ϖ, hϖ0, hϖ1, hrad₀⟩ := c.bdry
  have hϖz : algebraMap k K ϖ ∈ z := z.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  have hϖ0' : algebraMap k K ϖ ≠ 0 := (map_ne_zero _).2 hϖ0
  have hb : radical z (π z) = radical z {algebraMap k K ϖ} :=
    H.radical_ideal_eq_of_radical_larger_eq hB hK (H.le hB hϖz) (hcM ϖ hϖ0 hϖ1.le)
      (by rw [div_self hϖ0']; exact ⟨one_mem ξ, one_ne_zero, by rw [inv_one]; exact one_mem ξ⟩) hrad₀
  have hor : c.m = 0 → c.r = 0 ∧ ∀ a : k, algebraMap k K a ∈ z := by
    intro hm0
    exfalso
    have hinv := (c.hor hm0).2 (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹
    have hϖ₀ne : Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
    have hUξ : IsUnitIn ξ (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) :=
      ⟨H.le hB H.vert.1, (map_ne_zero _).2 hϖ₀ne, by rw [← map_inv₀]; exact hinv⟩
    exact H.vert.2 ((H.isUnitIn_algebraMap_iff _ H.vert.1).1 hUξ)
  refine ⟨⟨c.r, c.c + c.d - d', d', c.m, e', c.t, y', W', hor, c.sharp, hmaxl, hres, hsep, ?_,
    ⟨ϖ, hϖ0, hϖ1, hb⟩⟩, rfl, fun q => Iff.rfl, hcoord⟩
  rw [c.dim]; congr 1; omega

end
end GoodnessDescendsFromGenericTranslate

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate in
theorem goodnessDescendsFromGenericTranslate_of_contractionFG (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : CommutativeAlgebra.SpecLocalizationProperties vk)
    (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hQ : CommutativeAlgebra.LogCharts.TermMemMonomialsAndNonUnitIff vk) (hCF : ContractionFinitelyGenerated vk) (hCA : ExistsResidueBasisAndParametersAtPoint vk) : GoodnessDescendsFromGenericTranslate vk := by
  intro K _ _ σ _ τ z ξ π hmove hlev hpt hkeep hgen hsub hne hext hrad hvert hprin hpkeep hrξ
  have H : Hypotheses τ z ξ π := ⟨hmove, hlev, hpt, hkeep, hgen, hsub, hne, hext, hrad, hvert, hprin, hpkeep, hrξ⟩
  have hc0 := H.exists_algebraMap_mem_ideal_valuation_lt_one hB hK hlev
  exact ⟨fun m hm => H.exists_mem_monomials_isUnitIn_div hB hA hK hCF hlev hc0 hm, fun m hm => H.mem_monomials_and_isUnitIn_iff_of_mem_monomials hB hK hm, H.span_monomials_inter_nonunitsIn_inter_eq hB hA hK hCF hlev hc0,
    fun c => H.exists_logCoordinates_monoid_eq_and_isUnitIn_div hB hA hK hQ hCF hCA c⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
