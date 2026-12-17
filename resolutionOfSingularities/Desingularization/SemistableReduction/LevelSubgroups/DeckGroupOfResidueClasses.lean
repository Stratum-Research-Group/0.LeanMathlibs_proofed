import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.ResiduePointFixing
import Desingularization.SemistableReduction.LevelSubgroups.NoInvariantResiduePoint
import Desingularization.SemistableReduction.LevelSubgroups.SettingOfFrame
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames

namespace GenericResiduePoint
namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

theorem exists_isSmallSubfield : ∃ A : Subfield P, S.IsSmallSubfield A := by
  have hc0 : ℵ₀ ≤ max #S.N ℵ₀ := le_max_right _ _
  have hT₀ : #((S.N : Set P) ∪ S.expansionCoeffSet : Set P) ≤ max #S.N ℵ₀ :=
    mk_union_le_of_infinite_cardinal (le_max_left _ _) S.card_expansionCoeffSet_le hc0
  obtain ⟨A₀, hA₀T, -, -, hA₀c⟩ := exists_subfield_stable_card_le (RingEquiv.refl P) ((S.N : Set P) ∪ S.expansionCoeffSet)
  refine ⟨A₀, S.isSmallSubfield_of_card_le A₀ ?_ ?_ (hA₀c.trans (max_le hT₀ hc0))⟩
  · exact fun x hx => hA₀T (Or.inl hx)
  · exact fun x hx => hA₀T (Or.inr hx)

theorem exists_norm_sum_mul_map_sub_sub_one_lt_one [CompleteSpace P] (hU : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hne : δ ≠ 1) : ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  obtain ⟨A, hA⟩ := S.exists_isSmallSubfield
  refine S.exists_sum_mul_sub_close_to_one_of_no_invariant_point hA hδ fun u => ?_
  by_contra hcon
  push Not at hcon
  choose z₀ hz₀ hz₀r using fun i => exists_norm_le_one_residue_eq (u i)
  have hu : (fun l => residue (z₀ l)) = u := funext hz₀r
  exact hne (S.eq_one_of_fixes_residue_point hU hδ hz₀ (by rw [hu]; exact hcon))

end RestrictedExpansionData
end GenericResiduePoint

theorem forallDeckGroupOfResidueClasses_of_fullLevelProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : Desingularization.SemistableReduction.UniversalPolydiscs.IsometryExtends.{u}) (htop : FullLevelProperties k p) : ForallDeckGroupOfResidueClasses k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hfr hsj Y _ _ _ F U hUF D hcls
  obtain ⟨hUF⟩ := hUF
  have hKj : Y.Kj = Y.T.K' := (htop K P v η n t s j hj hη hfr hsj Y).1
  haveI : CompleteSpace P := Desingularization.SemistableReduction.AlgClosedValuedFields.ConvergentArcs.completeSpace_of_sphericallyComplete U.big.sph
  refine ⟨D.iso, D.apply_embedding_eq, fun δ hδ => ⟨D.d δ, (D.d_lt δ hδ).2, fun y hy => D.base δ hδ y hy⟩,
    fun δ hδ hne => ?_⟩
  exact (GenericResiduePoint.settingOfFrame Y U F hUF hKj D hcls).exists_norm_sum_mul_map_sub_sub_one_lt_one hU hδ hne

end Desingularization.SemistableReduction.AnalyticFrames
