import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def substitutionFamily (g : σ → MvPowerSeries (σ' ⊕ σ) K) : σ' ⊕ σ → MvPowerSeries (σ' ⊕ σ) K :=
  Sum.elim (fun a => X (Sum.inl a)) g

theorem hasSubst_substitutionFamily [Finite σ] [Finite σ'] {g : σ → MvPowerSeries (σ' ⊕ σ) K}
    (hg0 : ∀ i, constantCoeff (g i) = 0) : HasSubst (substitutionFamily g) :=
  hasSubst_of_constantCoeff_zero fun s => by
    cases s with
    | inl a => simp [substitutionFamily]
    | inr i => exact hg0 i

theorem subst_substitutionFamily_rename_inlEmbedding {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hc : HasSubst (substitutionFamily g)) (A : MvPowerSeries σ' K) :
    subst (substitutionFamily g) (rename (inlEmbedding σ' σ) A) = rename (inlEmbedding σ' σ) A := by
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hc]
  congr 1
  funext s
  show subst (substitutionFamily g) (X (Sum.inl s)) = X (Sum.inl s)
  rw [subst_X hc]
  rfl

theorem subst_substitutionFamily_X_inr {g : σ → MvPowerSeries (σ' ⊕ σ) K} (hc : HasSubst (substitutionFamily g)) (i : σ) :
    subst (substitutionFamily g) (X (Sum.inr i) : MvPowerSeries (σ' ⊕ σ) K) = g i := by
  rw [subst_X hc]
  rfl

theorem hasCoeffsIn_nonunitsIn_sub_X_of_isTranslationBy (hA : CoeffSpanProperties vk) (hB : SpecLocalizationProperties vk) [Finite σ] [Finite σ'] {q φ : PowerSeriesHom vk K σ} {α : PowerSeriesHom vk K σ'} {x : σ → K}
    {ε : σ → Bool} {Rs z : Subalgebra vk.integer K} {h u u' : K} (hz : IsLocalSubalgebra z)
    (hq : IsDeformationMap q) (hTr : IsTranslationBy q x ε X 1) (hφ : ∀ f, φ f = rescaleBy (fun _ => u) q f)
    (hαm : IsDeformationMap α) (hαu : α u = C u) (hu0 : u ≠ 0) (hx0 : ∀ i, ε i = true → x i ≠ 0)
    (hh : h ≠ 0) (hqk : MapsCoeffsInto (rescaleBy (fun _ => h) q) (Rs : Set K)) (hqh : ScalesByUnit (Rs : Set K) (rescaleBy (fun _ => h) q) h)
    (hu' : q u' = C u') (hhR : h ∈ Rs) (hRz : Rs ≤ z) (huh : u / h ∈ nonunitsIn z) (hu'h : u' / h ^ 4 ∈ nonunitsIn z)
    (hE : ∀ i, ∀ a, a ≠ 0 → ∃ r ∈ Rs, (if ε i then (x i)⁻¹ else 1) * coeff a (α (x i)) =
      u' ^ Finsupp.degree a * r / h ^ (Finsupp.degree a + 1))
    (g : σ → MvPowerSeries (σ' ⊕ σ) K) (hg0 : ∀ i, constantCoeff (g i) = 0)
    (hid : ∀ f, coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α f) =
      subst (substitutionFamily g) (coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (φ f)))
    (i : σ) : HasCoeffsIn (nonunitsIn z) (g i - X (Sum.inr i)) := by
  classical
  have hc := hasSubst_substitutionFamily hg0
  have hφc : ∀ y, (φ : K →+* MvPowerSeries σ K) y = φ y := fun _ => rfl
  have hαc : ∀ y, (α : K →+* MvPowerSeries σ' K) y = α y := fun _ => rfl
  have huz : u ∈ z := by
    have := z.mul_mem huh.1 (hRz hhR)
    rwa [div_mul_cancel₀ _ hh] at this
  set E : MvPowerSeries σ' K := if ε i then C (x i)⁻¹ * α (x i) - 1 else α (x i) - C (x i) with hEdef
  have hEa : ∀ a, a ≠ 0 → coeff a E = (if ε i then (x i)⁻¹ else 1) * coeff a (α (x i)) := by
    intro a ha
    rw [hEdef]
    split_ifs
    · rw [map_sub, coeff_C_mul, coeff_one, if_neg ha, sub_zero]
    · rw [map_sub, coeff_C, if_neg ha, sub_zero, one_mul]
  have hE0 : constantCoeff E = 0 := by
    rw [hEdef]
    split_ifs with hε
    · rw [map_sub, map_mul, constantCoeff_C, hαm, map_one, inv_mul_cancel₀ (hx0 i hε), sub_self]
    · rw [map_sub, constantCoeff_C, hαm, sub_self]
  have hEc : ∀ a, a ≠ 0 → ∃ r ∈ Rs, coeff a E = u' ^ Finsupp.degree a * r / h ^ (Finsupp.degree a + 1) := by
    intro a ha
    rw [hEa a ha]
    exact hE i a ha
  have hEz : HasCoeffsIn (z : Set K) E := by
    intro a
    by_cases ha : a = 0
    · rw [ha, coeff_zero_eq_constantCoeff_apply, hE0]
      exact z.zero_mem
    · obtain ⟨r, hr, hra⟩ := hEc a ha
      rw [hra]
      exact (pow_mul_div_pow_mem_nonunitsIn hh hhR hRz hu'h hr _ ((Finsupp.degree_eq_zero_iff _).not.mpr ha)).1
  have hΔ := C_mul_correctionSeries hq hφ E
  have hΔN := correctionSeries_hasCoeffsIn_nonunitsIn hA hh hqk hqh hu' hhR hRz huh hu'h hE0 hEc
  have hid_i := hid (x i)
  rw [rescaleBy_apply_of_isTranslationBy hTr hφ i] at hid_i
  have hUX : HasCoeffsIn (z : Set K) (1 + C u * X (Sum.inr i) : MvPowerSeries (σ' ⊕ σ) K) :=
    mem_powerSeriesWithCoeffsIn.mp ((powerSeriesWithCoeffsIn z _).add_mem (powerSeriesWithCoeffsIn z _).one_mem
      ((powerSeriesWithCoeffsIn z _).mul_mem (mem_powerSeriesWithCoeffsIn.mpr (hasCoeffsIn_C_of_mem huz)) (mem_powerSeriesWithCoeffsIn.mpr (hasCoeffsIn_X z _))))
  by_cases hεi : ε i = true
  · rw [if_pos hεi] at hid_i
    have hx : x i ≠ 0 := hx0 i hεi
    have h1 : α (x i) = C (x i) * (1 + E) := by
      rw [hEdef, if_pos hεi, add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul]
    have h2 : coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α (x i)) =
        C (x i) * (1 + C u * X (Sum.inr i)) * (1 + coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) E) := by
      rw [h1, map_mul, map_add, map_one, coeffwiseMapSwap_C, hφc, rescaleBy_apply_of_isTranslationBy hTr hφ i, if_pos hεi]
      simp only [map_mul, map_add, map_one, rename_C, rename_X]
      rfl
    have h3 : coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (C (x i) * (1 + C u * X i)) =
        rename (inlEmbedding σ' σ) (α (x i)) * (1 + C u * X (Sum.inr i)) := by
      rw [map_mul, map_add, map_one, map_mul, coeffwiseMapHom_C, coeffwiseMapHom_C, coeffwiseMapHom_X, hαc, hαc, hαu, rename_C]
    have h4 : subst (substitutionFamily g) (rename (inlEmbedding σ' σ) (α (x i)) * (1 + C u * X (Sum.inr i))) =
        C (x i) * (1 + rename (inlEmbedding σ' σ) E) * (1 + C u * g i) := by
      rw [← coe_substAlgHom hc]
      simp only [map_mul, map_add, map_one]
      rw [coe_substAlgHom hc, subst_substitutionFamily_rename_inlEmbedding hc, subst_C, subst_substitutionFamily_X_inr hc, h1, map_mul, map_add, map_one, rename_C]
    rw [h2, h3, h4] at hid_i
    have heq : (1 + C u * X (Sum.inr i)) * (1 + coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) E) =
        (1 + rename (inlEmbedding σ' σ) E) * (1 + C u * g i) :=
      eq_of_C_mul_eq_C_mul hx (by rw [← mul_assoc, ← mul_assoc, hid_i])
    have hWc : constantCoeff (1 + rename (inlEmbedding σ' σ) E : MvPowerSeries (σ' ⊕ σ) K) = 1 := by
      rw [map_add, map_one, constantCoeff_rename, hE0, add_zero]
    have hWz : HasCoeffsIn (z : Set K) (1 + rename (inlEmbedding σ' σ) E : MvPowerSeries (σ' ⊕ σ) K) :=
      mem_powerSeriesWithCoeffsIn.mp ((powerSeriesWithCoeffsIn z _).add_mem (powerSeriesWithCoeffsIn z _).one_mem (mem_powerSeriesWithCoeffsIn.mpr (hasCoeffsIn_rename_inlEmbedding hEz)))
    have hWi := hA.coefIn_inv hWz (by rw [hWc]; exact isUnitIn_one z)
    have key : C u * ((g i - X (Sum.inr i)) * (1 + rename (inlEmbedding σ' σ) E)) =
        C u * ((1 + C u * X (Sum.inr i)) * correctionSeries q u E) := by
      linear_combination (-1 : MvPowerSeries (σ' ⊕ σ) K) * heq - (1 + C u * X (Sum.inr i)) * hΔ
    have key2 := eq_of_C_mul_eq_C_mul hu0 key
    have key3 : g i - X (Sum.inr i) =
        (1 + rename (inlEmbedding σ' σ) E)⁻¹ * ((1 + C u * X (Sum.inr i)) * correctionSeries q u E) := by
      rw [← key2]
      calc g i - X (Sum.inr i)
          = (g i - X (Sum.inr i)) * ((1 + rename (inlEmbedding σ' σ) E) * (1 + rename (inlEmbedding σ' σ) E)⁻¹) := by
            rw [hWi.2, mul_one]
        _ = _ := by ring
    rw [key3]
    exact hasCoeffsIn_nonunitsIn_mul hA hB hz hWi.1 (hasCoeffsIn_nonunitsIn_mul hA hB hz hUX hΔN)
  · rw [if_neg hεi] at hid_i
    have h1 : α (x i) = C (x i) + E := by
      rw [hEdef, if_neg hεi]
      ring
    have h2 : coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) (α (x i)) =
        C (x i) + C u * X (Sum.inr i) + coeffwiseMapSwap (σ := σ') (φ : K →+* MvPowerSeries σ K) E := by
      rw [h1, map_add, coeffwiseMapSwap_C, hφc, rescaleBy_apply_of_isTranslationBy hTr hφ i, if_neg hεi]
      simp only [map_mul, map_add, rename_C, rename_X]
      rfl
    have h3 : coeffwiseMapHom (σ' := σ) (α : K →+* MvPowerSeries σ' K) (C (x i) + C u * X i) =
        rename (inlEmbedding σ' σ) (α (x i)) + C u * X (Sum.inr i) := by
      rw [map_add, map_mul, coeffwiseMapHom_C, coeffwiseMapHom_C, coeffwiseMapHom_X, hαc, hαc, hαu, rename_C]
    have h4 : subst (substitutionFamily g) (rename (inlEmbedding σ' σ) (α (x i)) + C u * X (Sum.inr i)) =
        C (x i) + rename (inlEmbedding σ' σ) E + C u * g i := by
      rw [← coe_substAlgHom hc]
      simp only [map_mul, map_add]
      rw [coe_substAlgHom hc, subst_substitutionFamily_rename_inlEmbedding hc, subst_C, subst_substitutionFamily_X_inr hc, h1, map_add, rename_C]
    rw [h2, h3, h4] at hid_i
    have key : C u * (g i - X (Sum.inr i)) = C u * correctionSeries q u E := by
      linear_combination (-1 : MvPowerSeries (σ' ⊕ σ) K) * hid_i - hΔ
    rw [eq_of_C_mul_eq_C_mul hu0 key]
    exact hΔN

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.VisibleDescends
