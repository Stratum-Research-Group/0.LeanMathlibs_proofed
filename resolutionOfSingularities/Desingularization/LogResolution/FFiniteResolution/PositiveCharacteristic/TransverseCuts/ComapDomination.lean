import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.TrivialPresentation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem center_of_dominates {w : SeminormPoint k K} {R R₁ : Subalgebra k K} (hw : w.HasCenterOn R) (hd : Dominates R R₁) :
    w.HasCenterOn R₁ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem isUnitIn_comap_iff (i : K →ₐ[k] K') {S : Subalgebra k K'} {f : K} :
    IsUnitIn (S.comap i) f ↔ IsUnitIn S (i f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (map_ne_zero_iff _ i.toRingHom.injective).2 h2, ?_⟩
    have : i f⁻¹ = (i f)⁻¹ := map_inv₀ i f
    rw [← this]
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by rw [h, map_zero]), ?_⟩
    show i f⁻¹ ∈ S
    rw [map_inv₀]
    exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') {S : Subalgebra k K'} (hS : IsLocalSubalgebra S) : IsLocalSubalgebra (S.comap i) := by
  intro x hx
  rcases hS (i x) hx with h | h
  · exact Or.inl ((isUnitIn_comap_iff i).2 h)
  · refine Or.inr ((isUnitIn_comap_iff i).2 ?_)
    rwa [map_sub, map_one]

theorem dominates_comap (i : K →ₐ[k] K') {S T : Subalgebra k K'} (h : Dominates S T) :
    Dominates (S.comap i) (T.comap i) := by
  refine ⟨fun x hx => h.1 hx, fun f hf => ⟨h.1 hf.1, fun hu => ?_⟩⟩
  have h2 := h.2 ⟨hf.1, fun hu' => hf.2 ((isUnitIn_comap_iff i).2 hu')⟩
  exact h2.2 ((isUnitIn_comap_iff i).1 hu)

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') {S : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates S (R.map i)) :
    Dominates (S.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, fun f hf => ⟨h.1 ⟨f, hf.1, rfl⟩, fun hu => ?_⟩⟩
  have hn : i f ∈ nonUnitsIn (R.map i) := by
    refine ⟨⟨f, hf.1, rfl⟩, fun hu' => hf.2 ⟨hf.1, fun h0 => hu'.2.1 (by rw [h0, map_zero]), ?_⟩⟩
    obtain ⟨g, hg, hgf⟩ := hu'.2.2
    have : g = f⁻¹ := by
      apply i.toRingHom.injective
      show i g = i f⁻¹
      rw [map_inv₀]
      exact hgf
    rw [← this]
    exact hg
  exact (h.2 hn).2 ((isUnitIn_comap_iff i).1 hu)

theorem isFractionSubalgebra_top : IsFractionSubalgebra (⊤ : Subalgebra k K) := fun x =>
  ⟨x, Algebra.mem_top, 1, Algebra.mem_top, one_ne_zero, by rw [div_one]⟩

theorem le_normalization (S : Subalgebra k K) : S ≤ GlobalPresentations.normalization S := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral S x
  exact isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem normalization_le (hB : SubalgebraSpecProperties k) {S T : Subalgebra k K} (hST : S ≤ T) (hT : IsNormal T) :
    GlobalPresentations.normalization S ≤ T := by
  apply Algebra.adjoin_le
  intro x hx
  apply hT
  rw [hB.normal_val]
  intro O hO hTO
  exact (hB.normal_val.1 hx) O hO (hST.trans hTO)

theorem exists_forall₂_of_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : α → γ → Prop} {R₁ : γ → δ → Prop}
    {R₂ : β → δ → Prop} (H : ∀ a b c, P a b → Q a c → ∃ d, R₁ c d ∧ R₂ b d) :
    ∀ {as : List α} {bs : List β} {cs : List γ}, List.Forall₂ P as bs → List.Forall₂ Q as cs →
      ∃ ds : List δ, List.Forall₂ R₁ cs ds ∧ List.Forall₂ R₂ bs ds := by
  intro as bs cs h1 h2
  induction h1 generalizing cs with
  | nil =>
    cases h2
    exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hac h2' =>
      obtain ⟨d, hd1, hd2⟩ := H _ _ _ hab hac
      obtain ⟨ds, h3, h4⟩ := ih h2'
      exact ⟨d :: ds, List.Forall₂.cons hd1 h3, List.Forall₂.cons hd2 h4⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalPrincipalizationOrCube
