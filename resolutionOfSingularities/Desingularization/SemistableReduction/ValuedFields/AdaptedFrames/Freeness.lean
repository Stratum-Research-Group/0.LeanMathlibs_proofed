import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FreeActionCardinality
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.FreeActionCriterion
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionConstructions
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

namespace ExtensionGenerators
namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : ExtensionData k P η M m)

theorem exists_small : ∃ A : Subfield P, S.Smallness A := by
  have hc0 : ℵ₀ ≤ max #S.N ℵ₀ := le_max_right _ _
  have hT₀ : #((S.N : Set P) ∪ S.coefficients : Set P) ≤ max #S.N ℵ₀ :=
    card_union_le (le_max_left _ _) S.card_coeffs hc0
  obtain ⟨A₀, hA₀T, -, -, hA₀c⟩ := exists_stable (RingEquiv.refl P) ((S.N : Set P) ∪ S.coefficients)
  exact ⟨A₀, S.isSmooth_of_spec A₀ (fun x hx => hA₀T (Or.inl hx)) (fun x hx => hA₀T (Or.inr hx))
    (hA₀c.trans (max_le hT₀ hc0))⟩

theorem isFree [CompleteSpace P] (hU : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ)
    (hne : δ ≠ 1) : ∃ (s : ℕ) (a b : Fin s → S.AA), (∀ i, ‖(a i : P)‖ ≤ 1 ∧ ‖(b i : P)‖ ≤ 1) ∧
      ‖∑ i, (a i : P) * ((δ (b i) : P) - b i) - 1‖ < 1 := by
  obtain ⟨A, hA⟩ := S.exists_small
  refine S.free_of_forall_smul_ne_self hA hδ fun u => ?_
  by_contra hcon
  push Not at hcon
  choose z₀ hz₀ hz₀r using fun i => reduction_surjective (u i)
  have hu : (fun l => residueElement (z₀ l)) = u := funext hz₀r
  exact hne (S.forall_smul_ne_self hU hδ hz₀ (by rw [hu]; exact hcon))

end ExtensionData
end ExtensionGenerators

theorem moduleFree {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : Desingularization.SemistableReduction.RegularModels.HullDynamics.universalExtension.{u}) (htop : MaximalExtensionProperties k p) : IsFreeDeckAction k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hfr hsj Y _ _ _ F U hUF D hcls
  obtain ⟨hUF⟩ := hUF
  have hKj : Y.Kj = Y.T.K' := (htop K P v η n t s j hj hη hfr hsj Y).1
  haveI : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs.complete_of_sphericallyComplete U.big.sph
  refine ⟨D.iso, D.isInvariant, fun δ hδ => ⟨D.d δ, (D.d_lt δ hδ).2, fun y hy => D.base δ hδ y hy⟩,
    fun δ hδ hne => ?_⟩
  exact (ExtensionGenerators.derivationOf Y U F hUF hKj D hcls).isFree hU hδ hne

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
