import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.ExtensionsFixingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.HenselizationAndUnitCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def snocCoords {j : ℕ} (i : K →ₐ[k] K') (χ : Fin j → K) (u : K') : Fin (j + 1) → K' :=
  Fin.snoc (α := fun _ => K') (fun a => i (χ a)) u

@[simp] theorem snocCoords_castSucc {j : ℕ} (i : K →ₐ[k] K') (χ : Fin j → K) (u : K') (a : Fin j) :
    snocCoords i χ u (Fin.castSucc a) = i (χ a) := by simp [snocCoords]

@[simp] theorem snocCoords_last {j : ℕ} (i : K →ₐ[k] K') (χ : Fin j → K) (u : K') :
    snocCoords i χ u (Fin.last j) = u := by simp [snocCoords]

theorem isFamilyAt_adjoin_of_isGaussExtension (hG : GaussExtensionProperties vk) (hA : SeparableAlgebraicityOfWords vk) {ι : Type} [Finite ι] {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ}
    {p : LocalPresentation vk K} {p' : LocalPresentation vk K'} (hI : ExtendsPresentationFixingVars i v p p') (hgrp : p.HasGroupLaw → p'.HasGroupLaw) (hV : IsPurelyTranscendentalBy i v)
    {η₀ η₁ : SeminormPoint vk K} {η₁' : SeminormPoint vk K'} (hg : IsGaussExtension i v c η₁ η₁') (hc0 : ∀ a, 0 ≤ c a)
    {R₀ S : Subalgebra vk.integer K} (hF : IsFamilyAt η₀ R₀ S p) (hfix : IsInvariantUnderUnitPolydisc η₁ p.τ) {R' : Subalgebra vk.integer K'}
    (hloc : IsLocalSubalgebra R') (hdom : Dominates R' (R₀.map (i.restrictScalars vk.integer))) (hvR : ∀ a, v a ∈ R') (hT : η₁'.v (i p.T) ≤ 1) :
    IsFamilyAt η₁' R' (Algebra.adjoin vk.integer (i '' (S : Set K) ∪ Set.range v)) p' := by
  have hT' := radius_eq_of_extendsPresentationFixingVars hI
  have hgr := hgrp hF.grp
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases p' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv hT' hgr ⊢
  subst h
  have hE : IsExtensionFixing i v p.τ τ' := ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, hv⟩
  refine ⟨hgr, ?_, ?_, ?_, ?_⟩
  · show η₁'.v T' ≤ 1
    rw [hT']; exact hT
  · exact (hG.invariantWithRadius_iff (ρ := fun _ => 1) p.τ τ' hV hg hc0 (fun _ => zero_le_one) p.id0 hE).2 hfix
  · exact isFractionSubalgebra_of_isPurelyTranscendentalBy i v hV S hF.frac _ (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
      (fun a => Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  · exact hA.car_ext i v p.τ τ' hE hloc hdom hvR hF.car hV

theorem isTorusPresentation_map_castSucc {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {l : Fin j} {i : K →ₐ[k] K'} {u : K'}
    {p : LocalPresentation vk K} {p' : LocalPresentation vk K'} (hI : ExtendsPresentationFixingVars i ![u] p p') (ht : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsTorusPresentation K₀ χ l p) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsTorusPresentation (K₀.map i) (snocCoords i χ u) (Fin.castSucc l) p' := by
  obtain ⟨l0, h0, h1⟩ := ht
  obtain ⟨⟨h, -, -, hc⟩, hv⟩ := hI
  rcases p' with ⟨N', τ', id0', T', ε', fixT'⟩
  dsimp only at h hc hv ⊢
  subst h
  have hE : IsExtensionFixing i ![u] p.τ τ' := ⟨fun f d => by
    obtain ⟨_, hd⟩ := hc ⟨f, Algebra.mem_top⟩ d
    simpa using hd, hv⟩
  refine ⟨l0, ?_, ?_⟩
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := (IntermediateField.mem_map _).1 hf
    show τ' (i g) = C (i g)
    rw [map_apply_of_isExtensionFixing hE, h0 g hg, map_C]
    rfl
  · intro i'
    refine Fin.lastCases ?_ (fun a => ?_) i'
    · have := hv 0
      simp only [Matrix.cons_val_zero] at this
      have hne : Fin.last j ≠ Fin.castSucc l := (Fin.castSucc_lt_last l).ne'
      simp only [snocCoords_last, if_neg hne]
      exact this
    · simp only [snocCoords_castSucc]
      rw [map_apply_of_isExtensionFixing hE, h1 a]
      by_cases hal : a = l
      · subst hal; simp
      · rw [if_neg hal, if_neg (fun h => hal (Fin.castSucc_injective _ h)), map_C]; rfl

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
