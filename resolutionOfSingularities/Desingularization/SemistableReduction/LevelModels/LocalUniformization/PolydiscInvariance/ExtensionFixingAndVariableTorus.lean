import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BoundaryCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem adjoin_image_union_eq_top_of_isPurelyTranscendentalBy {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPurelyTranscendentalBy i v) {A : Subalgebra vk.integer K} (hA : IsFractionSubalgebra A) (E : Set K')
    (hE : Set.range v ⊆ E) : IntermediateField.adjoin k (i '' (A : Set K) ∪ E) = ⊤ := by
  rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hA f
    rw [map_div₀]
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, ha, rfl⟩))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨b, hb, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (hE ⟨a, rfl⟩))

theorem fg_adjoin_image_union_finite (i : K →ₐ[k] K') {A : Subalgebra vk.integer K} (hA : A.FG) {E : Set K'} (hE : E.Finite) :
    (Algebra.adjoin vk.integer (i '' (A : Set K) ∪ E)).FG := by
  obtain ⟨s, rfl⟩ := hA
  have e : Algebra.adjoin vk.integer (i '' ((Algebra.adjoin vk.integer (s : Set K) : Subalgebra vk.integer K) : Set K) ∪ E) =
      Algebra.adjoin vk.integer (i '' (s : Set K) ∪ E) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨f, hf, rfl⟩ | he)
      · have : i f ∈ (Algebra.adjoin vk.integer (s : Set K)).map (i.restrictScalars vk.integer) := ⟨f, hf, rfl⟩
        rw [AlgHom.map_adjoin] at this
        exact Algebra.adjoin_mono Set.subset_union_left this
      · exact Algebra.subset_adjoin (Or.inr he)
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono Algebra.subset_adjoin))
  rw [e]
  exact ⟨(s.finite_toSet.image i |>.union hE).toFinset, by rw [Set.Finite.coe_toFinset]⟩

section
variable (i : K →ₐ[k] K') (B : Subalgebra vk.integer K') {R : Subalgebra vk.integer K} (hiB : ∀ f ∈ R, i f ∈ B)
include hiB

theorem scalesByUnit_image_of_isExtensionFixing {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ} (h : IsExtensionFixing i v τ τ') {a : K}
    (ha : ScalesByUnit (R : Set K) τ a) : ScalesByUnit (B : Set K') τ' (i a) := by
  obtain ⟨u, hu, hu1, hua⟩ := ha
  refine ⟨MvPowerSeries.map (i : K →+* K') u, fun d => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact hiB _ (hu d)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  · ext d; rw [h.1, hua, coeff_C_mul, coeff_C_mul, coeff_map, map_mul]; rfl

theorem hasCoeffsIn_of_isExtensionFixing {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ} (h : IsExtensionFixing i v τ τ')
    (hk : MapsCoeffsInto τ (R : Set K)) : ∀ f ∈ R, HasCoeffsIn (B : Set K') (τ' (i f)) := by
  intro f hf d
  rw [h.1]
  exact hiB _ (hk f hf d)

theorem hasCoeffsIn_of_isVariableTorus {s : ℕ} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom vk K' Unit} (h : IsVariableTorus i v b τ') :
    ∀ f ∈ R, HasCoeffsIn (B : Set K') (τ' (i f)) := by
  classical
  intro f hf d
  rw [h.1, coeff_C]
  split_ifs
  · exact hiB f hf
  · exact B.zero_mem

theorem scalesByUnit_image_of_isVariableTorus {s : ℕ} {v : Fin s → K'} {b : Fin s} {τ' : PowerSeriesHom vk K' Unit} (h : IsVariableTorus i v b τ') (a : K) :
    ScalesByUnit (B : Set K') τ' (i a) := ⟨1, fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact B.one_mem
  · exact B.zero_mem, map_one _, by rw [h.1, mul_one]⟩

end

theorem scalesByUnit_var_of_isExtensionFixing {v : ι → K'} {i : K →ₐ[k] K'} (B : Subalgebra vk.integer K') {τ : K → MvPowerSeries σ K} {τ' : PowerSeriesHom vk K' σ}
    (h : IsExtensionFixing i v τ τ') (t : ι) : ScalesByUnit (B : Set K') τ' (v t) := ⟨1, fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact B.one_mem
  · exact B.zero_mem, map_one _, by rw [h.2, mul_one]⟩

theorem scalesByUnit_var_of_isVariableTorus {s : ℕ} {v : Fin s → K'} {i : K →ₐ[k] K'} (B : Subalgebra vk.integer K') {b : Fin s} {τ' : PowerSeriesHom vk K' Unit}
    (h : IsVariableTorus i v b τ') (t : Fin s) : ScalesByUnit (B : Set K') τ' (v t) := by
  classical
  by_cases hb : t = b
  · refine ⟨1 + X (), fun d => ?_, by simp, by rw [h.2, if_pos hb]⟩
    rw [map_add, coeff_one, coeff_X]; split_ifs
    · exact B.add_mem B.one_mem B.one_mem
    · exact B.add_mem B.one_mem B.zero_mem
    · exact B.add_mem B.zero_mem B.one_mem
    · exact B.add_mem B.zero_mem B.zero_mem
  · exact ⟨1, fun d => by
      rw [coeff_one]; split_ifs
      · exact B.one_mem
      · exact B.zero_mem, map_one _, by rw [h.2, if_neg hb, mul_one]⟩

theorem mapsCoeffsInto_adjoin_image_union_monomialRatios (hK : CoeffPreservationProperties vk) (hSA : CoeffSpanProperties vk) {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (hv0 : ∀ t, v t ≠ 0)
    {R : Subalgebra vk.integer K} {p : K} {E : Set K'}
    (hE : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (τ' : PowerSeriesHom vk K' σ) (h1 : ∀ f ∈ R, HasCoeffsIn ((Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) : Subalgebra vk.integer K') : Set K') (τ' (i f)))
    (h2 : ∀ a ∈ monomials (principalIdeal p) R, ScalesByUnit ((Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) : Subalgebra vk.integer K') : Set K') τ' (i a))
    (h3 : ∀ t, ScalesByUnit ((Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) : Subalgebra vk.integer K') : Set K') τ' (v t)) :
    MapsCoeffsInto τ' ((Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) : Subalgebra vk.integer K') : Set K') := by
  intro f hf
  refine hK.kadjoin τ' ?_ f hf
  rintro _ (⟨g, hg, rfl⟩ | he)
  · exact h1 g hg
  · rename_i e
    obtain ⟨a, ha, b, hb, n, rfl⟩ := hE e he
    refine hasCoeffsIn_of_scalesByUnit (Algebra.subset_adjoin (Or.inr he)) ?_
    have hb0 : i b ≠ 0 := by simpa using hb.2.1
    rw [div_eq_mul_inv]
    refine scalesByUnit_mul (scalesByUnit_mul (h2 a ha) (scalesByUnit_inv hSA hb0 (h2 b hb))) ?_
    exact scalesByUnit_prod _ _ fun t _ => scalesByUnit_zpow hSA (hv0 t) (h3 t) _

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExtensionFixing
