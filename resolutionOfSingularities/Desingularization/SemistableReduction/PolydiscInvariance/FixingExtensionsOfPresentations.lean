import Desingularization.SemistableReduction.PolydiscInvariance.UnitMultiplePreservation
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}
variable {K' : Type u} [Field K'] [Algebra k K'] {ι : Type}

theorem intermediateField_adjoin_image_union_eq_top {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalExtension i v) {A : Subalgebra k K} (hA : SpansFractionField A) (E : Set K')
    (hE : Set.range v ⊆ E) : IntermediateField.adjoin k (i '' (A : Set K) ∪ E) = ⊤ := by
  rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
  rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := hA f
    rw [map_div₀]
    exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, ha, rfl⟩))
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨b, hb, rfl⟩))
  · exact IntermediateField.subset_adjoin _ _ (Or.inr (hE ⟨a, rfl⟩))

theorem fg_adjoin_image_union (i : K →ₐ[k] K') {A : Subalgebra k K} (hA : A.FG) {E : Set K'} (hE : E.Finite) :
    (Algebra.adjoin k (i '' (A : Set K) ∪ E)).FG := by
  obtain ⟨s, rfl⟩ := hA
  have e : Algebra.adjoin k (i '' ((Algebra.adjoin k (s : Set K) : Subalgebra k K) : Set K) ∪ E) =
      Algebra.adjoin k (i '' (s : Set K) ∪ E) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ (⟨f, hf, rfl⟩ | he)
      · have : i f ∈ (Algebra.adjoin k (s : Set K)).map i := ⟨f, hf, rfl⟩
        rw [AlgHom.map_adjoin] at this
        exact Algebra.adjoin_mono Set.subset_union_left this
      · exact Algebra.subset_adjoin (Or.inr he)
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono Algebra.subset_adjoin))
  rw [e]
  exact ⟨(s.finite_toSet.image i |>.union hE).toFinset, by rw [Set.Finite.coe_toFinset]⟩

section
variable (i : K →ₐ[k] K') (B : Subalgebra k K') {R : Subalgebra k K} (hiB : ∀ f ∈ R, i f ∈ B)
include hiB

theorem mapsToUnitMultiple_map_of_extendsFixing {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ} (h : ExtendsFixing i v τ τ') {a : K}
    (ha : MapsToUnitMultiple (R : Set K) τ a) : MapsToUnitMultiple (B : Set K') τ' (i a) := by
  obtain ⟨u, hu, hu1, hua⟩ := ha
  refine ⟨MvPowerSeries.map (i : K →+* K') u, fun d => ?_, ?_, ?_⟩
  · rw [coeff_map]; exact hiB _ (hu d)
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hu1, map_one]
  · ext d; rw [h.1, hua, coeff_C_mul, coeff_C_mul, coeff_map, map_mul]; rfl

theorem hasCoeffsIn_map_of_extendsFixing {v : ι → K'} {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ} (h : ExtendsFixing i v τ τ')
    (hk : PreservesCoeffs τ (R : Set K)) : ∀ f ∈ R, HasCoeffsIn (B : Set K') (τ' (i f)) := by
  intro f hf d; rw [h.1]; exact hiB _ (hk f hf d)

theorem hasCoeffsIn_map_of_isVariableTorus {s : ℕ} {v : Fin s → K'} {b : Fin s} {τ' : SeriesAlgHom k K' Unit} (h : IsVariableTorus i v b τ') :
    ∀ f ∈ R, HasCoeffsIn (B : Set K') (τ' (i f)) := by
  classical
  intro f hf d; rw [h.1, coeff_C]; split_ifs
  · exact hiB f hf
  · exact B.zero_mem

theorem mapsToUnitMultiple_map_of_isVariableTorus {s : ℕ} {v : Fin s → K'} {b : Fin s} {τ' : SeriesAlgHom k K' Unit} (h : IsVariableTorus i v b τ') (a : K) :
    MapsToUnitMultiple (B : Set K') τ' (i a) := ⟨1, fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact B.one_mem
  · exact B.zero_mem, map_one _, by rw [h.1, mul_one]⟩

end

theorem mapsToUnitMultiple_var_of_extendsFixing {v : ι → K'} {i : K →ₐ[k] K'} (B : Subalgebra k K') {τ : K → MvPowerSeries σ K} {τ' : SeriesAlgHom k K' σ}
    (h : ExtendsFixing i v τ τ') (t : ι) : MapsToUnitMultiple (B : Set K') τ' (v t) := ⟨1, fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact B.one_mem
  · exact B.zero_mem, map_one _, by rw [h.2, mul_one]⟩

theorem mapsToUnitMultiple_var_of_isVariableTorus {s : ℕ} {v : Fin s → K'} {i : K →ₐ[k] K'} (B : Subalgebra k K') {b : Fin s} {τ' : SeriesAlgHom k K' Unit}
    (h : IsVariableTorus i v b τ') (t : Fin s) : MapsToUnitMultiple (B : Set K') τ' (v t) := by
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

theorem preservesCoeffs_adjoin_image_union (hK : CoeffPreservationProperties k) (hSA : CoeffSpanProperties k) {s : ℕ} (i : K →ₐ[k] K') (v : Fin s → K') (hv0 : ∀ t, v t ≠ 0)
    {R : Subalgebra k K} {p : K} {E : Set K'}
    (hE : ∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, ∃ n : Fin s → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (τ' : SeriesAlgHom k K' σ) (h1 : ∀ f ∈ R, HasCoeffsIn ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') (τ' (i f)))
    (h2 : ∀ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal p) R, MapsToUnitMultiple ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') τ' (i a))
    (h3 : ∀ t, MapsToUnitMultiple ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') τ' (v t)) :
    PreservesCoeffs τ' ((Algebra.adjoin k (i '' (R : Set K) ∪ E) : Subalgebra k K') : Set K') := by
  intro f hf
  refine hK.kadjoin τ' ?_ f hf
  rintro _ (⟨g, hg, rfl⟩ | he)
  · exact h1 g hg
  · rename_i e
    obtain ⟨a, ha, b, hb, n, rfl⟩ := hE e he
    refine hasCoeffsIn_of_mapsToUnitMultiple (Algebra.subset_adjoin (Or.inr he)) ?_
    have hb0 : i b ≠ 0 := by simpa using hb.2.1
    rw [div_eq_mul_inv]
    refine mapsToUnitMultiple_mul (mapsToUnitMultiple_mul (h2 a ha) (mapsToUnitMultiple_inv hSA hb0 (h2 b hb))) ?_
    exact mapsToUnitMultiple_prod _ _ fun t _ => mapsToUnitMultiple_zpow hSA (hv0 t) (h3 t) _

end Desingularization.SemistableReduction.CubeTranslations.ExtendedPresentation
