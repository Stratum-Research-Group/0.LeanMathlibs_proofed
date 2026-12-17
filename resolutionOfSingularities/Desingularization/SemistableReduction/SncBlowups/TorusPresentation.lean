import Desingularization.SemistableReduction.SncBlowups.SnocCoordinates
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isDeformation_mul_one_add_X (hDeformationExtension : DeformationExtensionProperties k) {σ : Type} (s : σ) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) :
    ∃ τ : SeriesAlgHom k K' σ, IsDeformation τ ∧ (∀ f, τ (i f) = C (i f)) ∧ τ u = C u * (1 + X s) := by
  obtain ⟨τ, hm, h1, h2⟩ := hDeformationExtension.ext i ![u] ((IsScalarTower.toAlgHom k K' (MvPowerSeries σ K')).comp i)
    ![C u * (1 + X s)] hV.1 hV.2 (fun f => by simp [MvPowerSeries.algebraMap_apply]) (fun a => by fin_cases a; simp)
  refine ⟨τ, hm, fun f => by rw [h1]; simp [MvPowerSeries.algebraMap_apply], by simpa using h2 0⟩

noncomputable abbrev torusPresentation (τ : SeriesAlgHom k K' (Fin 1)) (hm : IsDeformation τ) : LocalPresentation k K' :=
  ⟨1, τ, hm, 1, fun _ => true, by simp⟩

theorem isCoordinateTorus_torusPresentation_last {j : ℕ} {K₀ : IntermediateField k K} {χ : Fin j → K} {i : K →ₐ[k] K'} {u : K'}
    {τ : SeriesAlgHom k K' (Fin 1)} (hm : IsDeformation τ) (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X 0)) :
    IsCoordinateTorus (K₀.map i) (snocCoords i χ u) (Fin.last j) (torusPresentation τ hm) := by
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

theorem hasCoeffsIn_bot_one_add_X {σ : Type} (s : σ) : HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (1 + X s : MvPowerSeries σ K') := by
  classical
  intro d
  rw [map_add, coeff_one, coeff_X]
  refine Subalgebra.add_mem _ ?_ ?_ <;> split_ifs
  all_goals first | exact Subalgebra.one_mem _ | exact Subalgebra.zero_mem _

theorem apply_mem_polynomialSubalgebra_adjoin_div {i : K →ₐ[k] K'} {u : K'} {A : Subalgebra k K} {g : K} (hg : g ∈ A) (hg0 : g ≠ 0)
    {τ : SeriesAlgHom k K' (Fin 1)} (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X 0)) :
    ∀ f ∈ Algebra.adjoin k (i '' (A : Set K) ∪ {u / i g}),
      τ f ∈ polynomialSubalgebra (Algebra.adjoin k (i '' (A : Set K) ∪ {u / i g})) (Fin 1) := by
  set S := Algebra.adjoin k (i '' (A : Set K) ∪ {u / i g})
  have hle : S ≤ (polynomialSubalgebra S (Fin 1)).comap τ := by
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

theorem isFamilyAt_torusPresentation (hDeformationExtension : DeformationExtensionProperties k) (hG : GaussExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u])
    {τ : SeriesAlgHom k K' (Fin 1)} (hm : IsDeformation τ) (h1 : ∀ f, τ (i f) = C (i f)) (h2 : τ u = C u * (1 + X 0))
    {N : ℕ} {x : Fin N → K} (hx : IsSeparablyGenerated k x) {c : Fin 1 → ℝ} {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} {η₁' : Desingularization.LogRegularModels.SeminormPoint k K'}
    (hg : IsGaussExtension i ![u] c η₁ η₁') (hc0 : ∀ a, 0 ≤ c a) {R' S : Subalgebra k K'} (hSR : S ≤ R') (hS : SpansFractionField S)
    (hkeep : ∀ f ∈ S, τ f ∈ polynomialSubalgebra S (Fin 1)) : IsFamilyAt η₁' R' S (torusPresentation τ hm) := by
  classical
  refine ⟨?_, ?_, ?_, hS, ?_⟩
  · refine hDeformationExtension.grp (torusPresentation τ hm) ![u] (fun a => i (x a)) (isSeparablyGenerated_var_sumElim i u x hV hx) ?_ (fun b => h1 _)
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
  · have hCS := fun f hf => Desingularization.SemistableReduction.CubeTranslations.CarriedDeformationsSeparablyAlgebraic.polynomialSubalgebra_le_mvPowerSeriesCoeffIn S (hkeep f hf)
    refine ⟨hSR, fun f hf => hCS f hf, 0, 0, 1, Polynomial.X, fun d => by simp, Polynomial.monic_X,
      fun n => ?_, by simp, ?_, Subalgebra.zero_mem _, Subalgebra.one_mem _, ?_, ?_, fun f hf => ?_⟩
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

theorem renameEquiv_eq_rename {σ σ' : Type} (e : σ ≃ σ') (F : MvPowerSeries σ K') : renameEquiv K' e F = rename e F := rfl

theorem hasCoeffsIn_renameEquiv {σ σ' : Type} (e : σ ≃ σ') (R : Subalgebra k K') {F : MvPowerSeries σ K'}
    (hF : HasCoeffsIn (R : Set K') F) : HasCoeffsIn (R : Set K') (renameEquiv K' e F) := by
  intro d
  rw [renameEquiv_eq_rename, coeff_rename]
  exact Subalgebra.sum_mem _ fun x _ => hF x

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation
