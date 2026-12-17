import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.HenselianCompatibility
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section

namespace AdjoinPreimage
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {L : Type*} [CommRing L]
  [Algebra k L]

theorem exists_mem_apply_eq_of_mem_adjoin (Q ϑ : L →ₐ[k] Ω) (T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (Γ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (S : Set L)
    (hS : ∀ y ∈ S, ∃ h : Q y ∈ T, Γ ⟨_, h⟩ = ϑ y) :
    ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S, ∃ h : Q y ∈ T, Γ ⟨_, h⟩ = ϑ y := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c =>
    have hc : Q (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) L c) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c :=
      Q.commutes c.1
    have h : Q (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) L c) ∈ T := by
      rw [hc]; exact T.algebraMap_mem c
    refine ⟨h, ?_⟩
    have e : (⟨Q (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) L c), h⟩ : T) =
        algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) T c := Subtype.ext hc
    rw [e, AlgHom.commutes]
    exact (ϑ.commutes c.1).symm
  | add x y _ _ hx hy =>
    obtain ⟨hx1, ex⟩ := hx
    obtain ⟨hy1, ey⟩ := hy
    have h : Q (x + y) ∈ T := by rw [map_add]; exact add_mem hx1 hy1
    refine ⟨h, ?_⟩
    have e : (⟨Q (x + y), h⟩ : T) = ⟨Q x, hx1⟩ + ⟨Q y, hy1⟩ :=
      Subtype.ext (by show Q (x + y) = Q x + Q y; exact map_add Q x y)
    rw [e, map_add, ex, ey, map_add]
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, ex⟩ := hx
    obtain ⟨hy1, ey⟩ := hy
    have h : Q (x * y) ∈ T := by rw [map_mul]; exact mul_mem hx1 hy1
    refine ⟨h, ?_⟩
    have e : (⟨Q (x * y), h⟩ : T) = ⟨Q x, hx1⟩ * ⟨Q y, hy1⟩ :=
      Subtype.ext (by show Q (x * y) = Q x * Q y; exact map_mul Q x y)
    rw [e, map_mul, ex, ey, map_mul]

end AdjoinPreimage

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem apply_extensionEmbedding_eq_of_eq_on_generators (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (Hs : Set Ω) (hHsR : Hs ⊆ Z.R₁.R)
    (Γ₀ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (G₁ : Set Ω) (hG₁ : Z.A₁ = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G₁)
    (hG₁L : G₁ ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)
    (hgen : ∀ (y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b), (y : Ω) ∈ G₁ ∪ insert Y.u (Set.range Z.b) →
      ∃ hy : Z.Qb y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs, Γ₀ ⟨_, hy⟩ = ϑ y) :
    ∀ (y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (hy : Z.Qb y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs), Γ₀ ⟨_, hy⟩ = ϑ y := by
  classical
  have hsub : G₁ ∪ insert Y.u (Set.range Z.b) ⊆ Set.range (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val := by
    rintro x (h | rfl | ⟨i, rfl⟩)
    · exact ⟨⟨x, hG₁L h⟩, rfl⟩
    · exact ⟨⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_gaussVar Z⟩, rfl⟩
    · exact ⟨⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.gaussVar_mem_adjoinParams Z i⟩, rfl⟩
  have hmap : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val ⁻¹' (G₁ ∪ insert Y.u (Set.range Z.b)))).map
      ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) = Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (G₁ ∪ insert Y.u (Set.range Z.b)) := by
    rw [AlgHom.map_adjoin]
    exact congrArg _ (Set.image_preimage_eq_of_subset hsub)
  have hEval : ∀ (y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b),
      (y : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (Set.range Z.b)) →
      ∃ hq : Z.Qb y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs, Γ₀ ⟨_, hq⟩ = ϑ y := by
    intro y hyB
    rw [hG₁, ← Algebra.adjoin_union, ← hmap] at hyB
    obtain ⟨y₀, hy₀, e₀⟩ := Subalgebra.mem_map.1 hyB
    obtain rfl : y₀ = y := Subtype.ext e₀
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.AdjoinPreimage.exists_mem_apply_eq_of_mem_adjoin Z.Qb ϑ _ Γ₀ _ (fun y hy => hgen y hy) y₀ hy₀
  intro y hy
  have hR : Z.Qb y ∈ Z.R₁.R := Algebra.adjoin_le hHsR hy
  obtain ⟨m, hm, hmono, hym⟩ := Z.den.2 (Z.Qb y) hR
  obtain ⟨y', hy'B, rfl⟩ := Subalgebra.mem_map.1 hm
  obtain ⟨y'', hy''B, e''⟩ := Subalgebra.mem_map.1 hym
  obtain ⟨hq', e'⟩ := hEval y' hy'B
  obtain ⟨hq'', e2⟩ := hEval y'' hy''B
  have hinj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have hyy : y'' = y * y' := hinj (by rw [map_mul]; exact e'')
  have hm0 : Z.Qb y' ≠ 0 := hmono.ne_zero
  have hy'0 : y' ≠ 0 := fun h => hm0 (by rw [h, map_zero])
  have hϑ0 : ϑ y' ≠ 0 := fun h => hy'0 (ϑ.toRingHom.injective (by rw [map_zero]; exact h))
  have hprod : (⟨Z.Qb y'', hq''⟩ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) = ⟨Z.Qb y, hy⟩ * ⟨Z.Qb y', hq'⟩ :=
    Subtype.ext (by show Z.Qb y'' = Z.Qb y * Z.Qb y'; exact e'')
  have key : Γ₀ ⟨Z.Qb y, hy⟩ * ϑ y' = ϑ y * ϑ y' :=
    calc Γ₀ ⟨Z.Qb y, hy⟩ * ϑ y' = Γ₀ ⟨Z.Qb y, hy⟩ * Γ₀ ⟨Z.Qb y', hq'⟩ := by rw [e']
      _ = Γ₀ (⟨Z.Qb y, hy⟩ * ⟨Z.Qb y', hq'⟩) := (map_mul Γ₀ _ _).symm
      _ = Γ₀ ⟨Z.Qb y'', hq''⟩ := by rw [hprod]
      _ = ϑ y'' := e2
      _ = ϑ y * ϑ y' := by rw [hyy, map_mul]
  exact mul_right_cancel₀ hϑ0 key

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
