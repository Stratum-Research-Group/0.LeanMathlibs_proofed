import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.AppendedCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenamingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isDeformationMap_torus (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) {σ : Type} (s : σ) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) :
    ∃ τ : PowerSeriesHom vk K' σ, IsDeformationMap τ ∧ (∀ f, τ (i f) = C (i f)) ∧ τ u = C u * (1 + X s) := by
  obtain ⟨τ, hm, h1, h2⟩ := hPowerSeriesExtensionProperties.ext i ![u] ((IsScalarTower.toAlgHom k K' (MvPowerSeries σ K')).comp i)
    ![C u * (1 + X s)] hV.1 hV.2 (fun f => by simp [MvPowerSeries.algebraMap_apply]) (fun a => by fin_cases a; simp)
  refine ⟨τ, hm, fun f => by rw [h1]; simp [MvPowerSeries.algebraMap_apply], by simpa using h2 0⟩

theorem mapsFieldOfDefinitionToPowerSeries_of_torus (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {σ : Type} {s : σ} {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u])
    {τ : PowerSeriesHom vk K' σ} (hm : IsDeformationMap τ) (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X s)) : MapsFieldOfDefinitionToPowerSeries vk τ := by
  obtain ⟨K₀, hK₀⟩ := hlev
  refine Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure hV hm hK₀ (fun f hf d => ?_) (fun a d => ?_)
  · have hi : i f ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range ![u]) :=
      Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩)
    rw [h1]; exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing.coeff_C_mem_subfield hi d
  · have hv : ![u] a ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range ![u]) :=
      Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
    rw [Matrix.cons_val_fin_one u _ a] at hv ⊢
    rw [h2]; exact Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing.coeff_C_mul_one_add_X_mem_subfield hv _ d

noncomputable abbrev torusPresentation (τ : PowerSeriesHom vk K' (Fin 1)) (hm : IsDeformationMap τ) (hl : MapsFieldOfDefinitionToPowerSeries vk τ) : LocalPresentation vk K' :=
  ⟨1, τ, hm, 1, fun _ => true, by simp, hl⟩

theorem isTorusPresentation_torusPresentation_last {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {i : K →ₐ[k] K'} {u : K'}
    {τ : PowerSeriesHom vk K' (Fin 1)} (hm : IsDeformationMap τ) (hl : MapsFieldOfDefinitionToPowerSeries vk τ) (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X 0)) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsTorusPresentation (K₀.map i) (snocCoords i χ u) (Fin.last j) (torusPresentation τ hm hl) := by
  refine ⟨(0 : Fin 1), ?_, ?_⟩
  · intro f hf
    obtain ⟨g, -, rfl⟩ := (IntermediateField.mem_map _).1 hf
    exact h1 g
  · intro i'
    refine Fin.lastCases ?_ (fun a => ?_) i'
    · simp only [snocCoords_last]; exact h2
    · have hne : Fin.castSucc a ≠ Fin.last j := (Fin.castSucc_lt_last a).ne
      simp only [snocCoords_castSucc, if_neg hne]
      exact h1 _

theorem hasCoeffsIn_bot_one_add_X {σ : Type} (s : σ) : HasCoeffsIn ((⊥ : Subalgebra vk.integer K') : Set K') (1 + X s : MvPowerSeries σ K') := by
  classical
  intro d
  rw [map_add, coeff_one, coeff_X]
  refine Subalgebra.add_mem _ ?_ ?_ <;> split_ifs
  all_goals first | exact Subalgebra.one_mem _ | exact Subalgebra.zero_mem _

theorem torus_mem_polynomialSubalgebra_adjoin {i : K →ₐ[k] K'} {u : K'} {A : Subalgebra vk.integer K} {g : K} (hg : g ∈ A) (hg0 : g ≠ 0)
    {τ : PowerSeriesHom vk K' (Fin 1)} (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X 0)) :
    ∀ f ∈ Algebra.adjoin vk.integer (i '' (A : Set K) ∪ {u / i g}),
      τ f ∈ polynomialSubalgebra (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ {u / i g})) (Fin 1) := by
  set S := Algebra.adjoin vk.integer (i '' (A : Set K) ∪ {u / i g})
  have hle : S ≤ (polynomialSubalgebra S (Fin 1)).comap (τ.restrictScalars vk.integer) := by
    rw [Algebra.adjoin_le_iff]
    rintro f (⟨a, ha, rfl⟩ | hf)
    · show τ (i a) ∈ polynomialSubalgebra S (Fin 1)
      rw [h1]
      exact Algebra.subset_adjoin (Or.inl ⟨i a, Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩), rfl⟩)
    · rw [Set.mem_singleton_iff] at hf
      subst hf
      show τ (u / i g) ∈ polynomialSubalgebra S (Fin 1)
      have hig : i g ≠ 0 := by simpa using hg0
      have key : τ (u / i g) * C (i g) = C u * (1 + X 0) := by
        rw [← h1, ← map_mul, div_mul_cancel₀ _ hig, h2]
      have e : τ (u / i g) = C (u / i g) * (1 + X 0) := by
        have : τ (u / i g) = τ (u / i g) * (C (i g) * C (i g)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hig, map_one, mul_one]
        rw [this, ← mul_assoc, key, div_eq_mul_inv, map_mul]; ring
      rw [e]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inr rfl), rfl⟩))
        (Subalgebra.add_mem _ (Subalgebra.one_mem _) (Algebra.subset_adjoin (Or.inr ⟨0, rfl⟩)))
  exact fun f hf => hle hf

theorem isFamilyAt_torusPresentation (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hG : GaussExtensionProperties vk) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u])
    {τ : PowerSeriesHom vk K' (Fin 1)} (hm : IsDeformationMap τ) (hl : MapsFieldOfDefinitionToPowerSeries vk τ) (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X 0))
    {N : ℕ} {x : Fin N → K} (hx : IsSeparablyGenerated vk x) {c : Fin 1 → ℝ} {η₁ : SeminormPoint vk K} {η₁' : SeminormPoint vk K'}
    (hg : IsGaussExtension i ![u] c η₁ η₁') (hc0 : ∀ a, 0 ≤ c a) {R' S : Subalgebra vk.integer K'} (hSR : S ≤ R') (hS : IsFractionSubalgebra S)
    (hkeep : ∀ f ∈ S, τ f ∈ polynomialSubalgebra S (Fin 1)) : IsFamilyAt η₁' R' S (torusPresentation τ hm hl) := by
  classical
  refine ⟨?_, ?_, ?_, hS, ?_⟩
  · refine hPowerSeriesExtensionProperties.grp (torusPresentation τ hm hl) ![u] (fun a => i (x a)) (isSeparablyGenerated_sumElim i u x hV hx) ?_ (fun b => h1 _)
    intro a
    have ha : a = (0 : Fin 1) := Subsingleton.elim _ _
    subst ha
    show τ u = (if true = true then C u * (1 + C (1 : K') * X (0 : Fin 1)) else C u + C (1 : K') * X (0 : Fin 1))
    rw [if_pos rfl, map_one, one_mul]; exact h2
  · show η₁'.v 1 ≤ 1
    rw [η₁'.one]
  · refine hG.tor τ hV hg hc0 h1 (fun a => ?_)
    fin_cases a
    exact ⟨1 + X 0, hasCoeffsIn_bot_one_add_X 0, by simp, by simpa using h2⟩
  · have hCS := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.polynomialSubalgebra_le_mvPowerSeriesCoeffsIn S (hkeep f hf)
    refine ⟨hSR, fun f hf => hCS f hf, 0, 0, 1, Polynomial.X, fun d => by simp, Polynomial.monic_X,
      fun n => ?_, by simp, ?_, Subalgebra.zero_mem _, Subalgebra.one_mem _, ?_, ?_, fun f hf => ?_, ?_⟩
    · rw [Polynomial.coeff_X]; split_ifs
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · refine ⟨0, ?_⟩
      simp only [Polynomial.derivative_X, Polynomial.eval_one, coeff_zero_eq_constantCoeff, map_one]
      exact ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
    · refine ⟨0, ?_⟩
      simp only [coeff_zero_eq_constantCoeff, map_one]
      exact ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
    · intro d
      simp only [mul_zero, sub_zero, map_zero]
      exact ⟨R'.zero_mem, fun h => h.2.1 rfl⟩
    · refine ⟨τ f, le_sup_left (a := polynomialSubalgebra S (Fin 1)) (hkeep f hf), 1, Subalgebra.one_mem _, ?_, one_mul _⟩
      refine ⟨0, ?_⟩
      simp only [coeff_zero_eq_constantCoeff, map_one]
      exact ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
    · obtain ⟨L, hL, -⟩ := hl
      exact ⟨L, hL, fun d => by rw [map_zero]; exact zero_mem _⟩

theorem renameEquiv_eq_rename {σ σ' : Type} (e : σ ≃ σ') (F : MvPowerSeries σ K') : renameEquiv K' e F = rename e F := rfl

theorem hasCoeffsIn_renameEquiv {σ σ' : Type} (e : σ ≃ σ') (R : Subalgebra vk.integer K') {F : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) : HasCoeffsIn (R : Set K') (renameEquiv K' e F) := by
  intro d
  rw [renameEquiv_eq_rename, coeff_rename]
  exact Subalgebra.sum_mem _ fun x _ => hF x

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart
