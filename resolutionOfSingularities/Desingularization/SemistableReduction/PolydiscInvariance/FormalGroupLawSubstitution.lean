import Desingularization.SemistableReduction.PolydiscInvariance.PushedPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

noncomputable def groupLaw (ε : σ → Bool) (i : σ) : MvPowerSeries (σ ⊕ σ) K :=
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then X (Sum.inl i) * X (Sum.inr i) else 0)

lemma constantCoeff_groupLaw (ε : σ → Bool) (i : σ) : constantCoeff (groupLaw (K := K) ε i) = 0 := by
  unfold groupLaw; split_ifs <;> simp

lemma hasSubst_groupLaw [Finite σ] (ε : σ → Bool) : HasSubst (groupLaw (K := K) ε) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_groupLaw ε)

lemma coeff_compExpand (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (f : K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (compExpand τ₁ τ₂ f) = coeff a (τ₁ (coeff b (τ₂ f))) := by
  simp [compExpand, coeff_apply]

lemma sumFinsuppEquivProdFinsupp_symm_eq_zero_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = 0 ↔ a = 0 ∧ b = 0 := by
  have : (0 : σ ⊕ σ' →₀ ℕ) = Finsupp.sumFinsuppEquivProdFinsupp.symm (0, 0) := by ext (j | j) <;> simp
  rw [this, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inl i) 1 ↔ a = Finsupp.single i 1 ∧ b = 0 := by
  have : (Finsupp.single (Sum.inl i) 1 : σ ⊕ σ' →₀ ℕ) = Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.single i 1, 0) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [this, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ') :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inr i) 1 ↔ a = 0 ∧ b = Finsupp.single i 1 := by
  have : (Finsupp.single (Sum.inr i) 1 : σ ⊕ σ' →₀ ℕ) = Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single i 1) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [this, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inl_add_single_inr_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ) (i' : σ') :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i') 1 ↔
      a = Finsupp.single i 1 ∧ b = Finsupp.single i' 1 := by
  have : (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i') 1 : σ ⊕ σ' →₀ ℕ) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.single i 1, Finsupp.single i' 1) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [this, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma compExpand_of_eq_C_add_X (q : SeriesAlgHom k K σ) (xi : K) (i : σ) (hx : q xi = C xi + X i) :
    compExpand q q xi = C xi + (X (Sum.inl i) + X (Sum.inr i)) := by
  classical
  ext d
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  have hs : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  rw [coeff_compExpand, hx]
  simp only [map_add, coeff_C, coeff_X, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff]
  by_cases hb : b = 0
  · subst hb; simp [Ne.symm hs, hs, coeff_C, coeff_X, coeff_one] <;> (try split_ifs) <;> simp_all [coeff_one, coeff_C, coeff_X, coeff_C_mul]
  · by_cases hb' : b = Finsupp.single i 1
    · subst hb'; simp [hs, coeff_one]
    · simp [hb, hb']

lemma compExpand_of_eq_C_mul_one_add_X (q : SeriesAlgHom k K σ) (xi : K) (i : σ) (hx : q xi = C xi * (1 + X i)) :
    compExpand q q xi = C xi * (1 + (X (Sum.inl i) + X (Sum.inr i) + X (Sum.inl i) * X (Sum.inr i))) := by
  classical
  ext d
  obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective d
  have hs : (Finsupp.single i 1 : σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hXX : (X (Sum.inl i) * X (Sum.inr i) : MvPowerSeries (σ ⊕ σ) K) =
      monomial (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) 1 := by
    rw [X_def, X_def, monomial_mul_monomial, one_mul]
  rw [coeff_compExpand, hx, hXX]
  simp only [map_add, coeff_C_mul, coeff_C, coeff_X, coeff_one, coeff_monomial, sumFinsuppEquivProdFinsupp_symm_eq_zero_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff, sumFinsuppEquivProdFinsupp_symm_eq_single_inl_add_single_inr_iff]
  by_cases hb : b = 0
  · subst hb; simp [Ne.symm hs, hs, coeff_C_mul, coeff_X, coeff_one, mul_add] <;> (try split_ifs) <;> simp_all [coeff_one, coeff_C, coeff_X, coeff_C_mul]
  · by_cases hb' : b = Finsupp.single i 1
    · subst hb'; simp [hs, hx, coeff_C_mul, coeff_X, coeff_one]
    · simp [hb, hb']

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ' : Type} {c : σ → MvPowerSeries τ' K} (ha : HasSubst c) (hc : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) : constantCoeff (subst c F) = constantCoeff F := by
  have e : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [e, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc (by simp)]
  simp

theorem compExpand_eq_subst_groupLaw (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) [Fintype σ] (q : SeriesAlgHom k K σ) (x : σ → K) (ε : σ → Bool)
    (hb : IsCoordinateBall k q x ε) (f : K) : compExpand q q f = subst (groupLaw ε) (q f) := by
  obtain ⟨φ, hφ⟩ := hA.exists_powerSeriesHom_compose q q
  let ψ : K →ₐ[k] MvPowerSeries (σ ⊕ σ) K :=
    ((substAlgHom (hasSubst_groupLaw (K := K) ε)).restrictScalars k).comp q
  have hψ : ∀ g, ψ g = subst (groupLaw ε) (q g) := fun g => by simp [ψ]
  have key : φ = ψ := by
    refine hB.uniq x φ ψ hb.2.1 (fun g => ?_) (fun i => ?_)
    · rw [hφ, hψ, constantCoeff_subst_of_constantCoeff_eq_zero (hasSubst_groupLaw ε) (constantCoeff_groupLaw ε), hb.1 g]
      exact hA.dbl_move (τ₁ := q) (τ₂ := q) hb.1 hb.1 g
    · rw [hφ, hψ]
      have ht := hb.2.2.2.1 i
      simp only [map_one, one_mul] at ht
      by_cases he : ε i = true
      · rw [if_pos he] at ht
        rw [compExpand_of_eq_C_mul_one_add_X q (x i) i ht, ht, subst_mul (hasSubst_groupLaw ε), subst_C, subst_add (hasSubst_groupLaw ε),
          subst_X (hasSubst_groupLaw ε), ← map_one (C (σ := σ) (R := K)), subst_C]
        simp [groupLaw, he]
      · rw [if_neg he] at ht
        rw [compExpand_of_eq_C_add_X q (x i) i ht, ht, subst_add (hasSubst_groupLaw ε), subst_C, subst_X (hasSubst_groupLaw ε)]
        simp [groupLaw, he]
  rw [← hφ f, key, hψ]

end Desingularization.SemistableReduction.CubeTranslations.FamiliesPreservePushedValuation
