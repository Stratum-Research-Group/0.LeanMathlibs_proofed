import Desingularization.SemistableReduction.PolydiscInvariance.RenameBoundedSeries
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ₁ σ₂ : Type}

noncomputable def sumExponentsEquiv : (σ₁ ⊕ σ₂ →₀ ℕ) ≃ (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

@[simp] theorem sumExponentsEquiv_fst (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₁) : (sumExponentsEquiv d).1 x = d (Sum.inl x) := by simp [sumExponentsEquiv]
@[simp] theorem sumExponentsEquiv_snd (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₂) : (sumExponentsEquiv d).2 x = d (Sum.inr x) := by simp [sumExponentsEquiv]

theorem sumExponentsEquiv_add (a b : σ₁ ⊕ σ₂ →₀ ℕ) : sumExponentsEquiv (a + b) = sumExponentsEquiv a + sumExponentsEquiv b := by
  ext x <;> simp

theorem sumExponentsEquiv_symm_add (a b : (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ)) : sumExponentsEquiv.symm (a + b) = sumExponentsEquiv.symm a + sumExponentsEquiv.symm b := by
  apply sumExponentsEquiv.injective; rw [sumExponentsEquiv_add]; simp

theorem eq_zero_iff_sumExponentsEquiv_eq_zero {d : σ₁ ⊕ σ₂ →₀ ℕ} : d = 0 ↔ (sumExponentsEquiv d).1 = 0 ∧ (sumExponentsEquiv d).2 = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩; ext (x | x)
    · have := congrArg (fun f => f x) h1; simpa using this
    · have := congrArg (fun f => f x) h2; simpa using this

noncomputable def mapCoeffsFlatten (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (sumExponentsEquiv d).1 (τ (coeff (sumExponentsEquiv d).2 F))

theorem coeff_mapCoeffsFlatten (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (mapCoeffsFlatten τ F) = coeff (sumExponentsEquiv d).1 (τ (coeff (sumExponentsEquiv d).2 F)) := rfl

theorem mapCoeffsFlatten_eq_compExpand (τ : K →+* MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K) :
    mapCoeffsFlatten τ (τ₂ f) = compExpand τ τ₂ f := rfl

theorem mapCoeffsFlatten_add (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    mapCoeffsFlatten τ (F + G) = mapCoeffsFlatten τ F + mapCoeffsFlatten τ G := by
  ext d; simp [coeff_mapCoeffsFlatten]

theorem mapCoeffsFlatten_zero (τ : K →+* MvPowerSeries σ₁ K) : mapCoeffsFlatten τ (0 : MvPowerSeries σ₂ K) = 0 := by
  ext d; simp [coeff_mapCoeffsFlatten]

open Classical in
theorem coeff_mapCoeffsFlatten_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (mapCoeffsFlatten τ (C y : MvPowerSeries σ₂ K)) = if (sumExponentsEquiv d).2 = 0 then coeff (sumExponentsEquiv d).1 (τ y) else 0 := by
  classical
  rw [coeff_mapCoeffsFlatten, coeff_C]; split_ifs <;> simp

theorem mapCoeffsFlatten_one (τ : K →+* MvPowerSeries σ₁ K) : mapCoeffsFlatten τ (1 : MvPowerSeries σ₂ K) = 1 := by
  classical
  ext d
  have h1 : (1 : MvPowerSeries σ₂ K) = C 1 := by simp
  rw [h1, coeff_mapCoeffsFlatten_C, map_one, coeff_one, coeff_one]
  by_cases ha : (sumExponentsEquiv d).1 = 0 <;> by_cases hb : (sumExponentsEquiv d).2 = 0 <;> simp [ha, hb, eq_zero_iff_sumExponentsEquiv_eq_zero (d := d)]

theorem mapCoeffsFlatten_mul (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    mapCoeffsFlatten τ (F * G) = mapCoeffsFlatten τ F * mapCoeffsFlatten τ G := by
  classical
  ext d
  rw [coeff_mapCoeffsFlatten, coeff_mul, map_sum, map_sum, coeff_mul]
  simp_rw [map_mul, coeff_mul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun r => (((sumExponentsEquiv r.1).2, (sumExponentsEquiv r.2).2), ((sumExponentsEquiv r.1).1, (sumExponentsEquiv r.2).1)))
    (fun x => (sumExponentsEquiv.symm (x.2.1, x.1.1), sumExponentsEquiv.symm (x.2.2, x.1.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r1, r2⟩ hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← hr, sumExponentsEquiv_add]; simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← sumExponentsEquiv_symm_add, Prod.mk_add_mk]
    simp only at hx
    rw [hx.1, hx.2]; simp
  · rintro ⟨r1, r2⟩ -; simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ -; simp
  · rintro ⟨r1, r2⟩ -; simp [coeff_mapCoeffsFlatten]

noncomputable def mapCoeffsFlattenRingHom (τ : K →+* MvPowerSeries σ₁ K) : MvPowerSeries σ₂ K →+* MvPowerSeries (σ₁ ⊕ σ₂) K where
  toFun := mapCoeffsFlatten τ
  map_one' := mapCoeffsFlatten_one τ
  map_mul' := mapCoeffsFlatten_mul τ
  map_zero' := mapCoeffsFlatten_zero τ
  map_add' := mapCoeffsFlatten_add τ

theorem mapCoeffsFlattenRingHom_apply (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : mapCoeffsFlattenRingHom τ F = mapCoeffsFlatten τ F := rfl

open Classical in
theorem coeff_rename_inl (G : MvPowerSeries σ₁ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (rename (Function.Embedding.inl) G) = if (sumExponentsEquiv d).2 = 0 then coeff (sumExponentsEquiv d).1 G else 0 := by
  classical
  split_ifs with h
  · have hd : d = Finsupp.embDomain Function.Embedding.inl (sumExponentsEquiv d).1 := by
      ext (x | x)
      · simp
      · have := congrArg (fun f => f x) h; simp at this; simp [this]
    conv_lhs => rw [hd]
    rw [coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨a, rfl⟩
    apply h; ext x; simp [Finsupp.mapDomain_of_notMem_range]

theorem mapCoeffsFlatten_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) :
    mapCoeffsFlatten τ (C y : MvPowerSeries σ₂ K) = rename Function.Embedding.inl (τ y) := by
  ext d; rw [coeff_mapCoeffsFlatten_C, coeff_rename_inl]

theorem mapCoeffsFlatten_X (τ : K →+* MvPowerSeries σ₁ K) (i : σ₂) :
    mapCoeffsFlatten τ (X i : MvPowerSeries σ₂ K) = X (Sum.inr i) := by
  classical
  ext d
  have key : d = Finsupp.single (Sum.inr i) 1 ↔ (sumExponentsEquiv d).1 = 0 ∧ (sumExponentsEquiv d).2 = Finsupp.single i 1 := by
    constructor
    · rintro rfl; constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩; ext (x | x)
      · have := congrArg (fun f => f x) h1; simpa using this
      · have := congrArg (fun f => f x) h2; simpa [Finsupp.single_apply] using this
  rw [coeff_mapCoeffsFlatten, coeff_X, coeff_X]
  by_cases h2 : (sumExponentsEquiv d).2 = Finsupp.single i 1 <;> by_cases h1 : (sumExponentsEquiv d).1 = 0 <;> simp [h1, h2, key, coeff_one]

end Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
