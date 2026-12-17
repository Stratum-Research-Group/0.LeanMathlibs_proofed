import Mathlib
open MvPowerSeries
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
universe u
variable {K : Type u} [Field K] {σ₁ σ₂ : Type}

noncomputable def sumFinsuppEquiv : (σ₁ ⊕ σ₂ →₀ ℕ) ≃ (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

@[simp] theorem sumFinsuppEquiv_fst_apply (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₁) : (sumFinsuppEquiv d).1 x = d (Sum.inl x) := by simp [sumFinsuppEquiv]
@[simp] theorem sumFinsuppEquiv_snd_apply (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₂) : (sumFinsuppEquiv d).2 x = d (Sum.inr x) := by simp [sumFinsuppEquiv]

theorem sumFinsuppEquiv_add (a b : σ₁ ⊕ σ₂ →₀ ℕ) : sumFinsuppEquiv (a + b) = sumFinsuppEquiv a + sumFinsuppEquiv b := by
  ext x <;> simp

theorem sumFinsuppEquiv_symm_add (a b : (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ)) : sumFinsuppEquiv.symm (a + b) = sumFinsuppEquiv.symm a + sumFinsuppEquiv.symm b := by
  apply sumFinsuppEquiv.injective; rw [sumFinsuppEquiv_add]; simp

theorem eq_zero_iff_sumFinsuppEquiv_fst_snd_eq_zero {d : σ₁ ⊕ σ₂ →₀ ℕ} : d = 0 ↔ (sumFinsuppEquiv d).1 = 0 ∧ (sumFinsuppEquiv d).2 = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩; ext (x | x)
    · have := congrArg (fun f => f x) h1; simpa using this
    · have := congrArg (fun f => f x) h2; simpa using this

noncomputable def mapCoeffsToSumFun (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (sumFinsuppEquiv d).1 (τ (coeff (sumFinsuppEquiv d).2 F))

theorem coeff_mapCoeffsToSumFun (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (mapCoeffsToSumFun τ F) = coeff (sumFinsuppEquiv d).1 (τ (coeff (sumFinsuppEquiv d).2 F)) := rfl

theorem mapCoeffsToSumFun_add (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    mapCoeffsToSumFun τ (F + G) = mapCoeffsToSumFun τ F + mapCoeffsToSumFun τ G := by
  ext d; simp [coeff_mapCoeffsToSumFun]

theorem mapCoeffsToSumFun_zero (τ : K →+* MvPowerSeries σ₁ K) : mapCoeffsToSumFun τ (0 : MvPowerSeries σ₂ K) = 0 := by
  ext d; simp [coeff_mapCoeffsToSumFun]

open Classical in
theorem coeff_mapCoeffsToSumFun_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (mapCoeffsToSumFun τ (C y : MvPowerSeries σ₂ K)) = if (sumFinsuppEquiv d).2 = 0 then coeff (sumFinsuppEquiv d).1 (τ y) else 0 := by
  classical
  rw [coeff_mapCoeffsToSumFun, coeff_C]; split_ifs <;> simp

theorem mapCoeffsToSumFun_one (τ : K →+* MvPowerSeries σ₁ K) : mapCoeffsToSumFun τ (1 : MvPowerSeries σ₂ K) = 1 := by
  classical
  ext d
  have h1 : (1 : MvPowerSeries σ₂ K) = C 1 := by simp
  rw [h1, coeff_mapCoeffsToSumFun_C, map_one, coeff_one, coeff_one]
  by_cases ha : (sumFinsuppEquiv d).1 = 0 <;> by_cases hb : (sumFinsuppEquiv d).2 = 0 <;> simp [ha, hb, eq_zero_iff_sumFinsuppEquiv_fst_snd_eq_zero (d := d)]

theorem mapCoeffsToSumFun_mul (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    mapCoeffsToSumFun τ (F * G) = mapCoeffsToSumFun τ F * mapCoeffsToSumFun τ G := by
  classical
  ext d
  rw [coeff_mapCoeffsToSumFun, coeff_mul, map_sum, map_sum, coeff_mul]
  simp_rw [map_mul, coeff_mul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun r => (((sumFinsuppEquiv r.1).2, (sumFinsuppEquiv r.2).2), ((sumFinsuppEquiv r.1).1, (sumFinsuppEquiv r.2).1)))
    (fun x => (sumFinsuppEquiv.symm (x.2.1, x.1.1), sumFinsuppEquiv.symm (x.2.2, x.1.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r1, r2⟩ hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← hr, sumFinsuppEquiv_add]; simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← sumFinsuppEquiv_symm_add, Prod.mk_add_mk]
    simp only at hx
    rw [hx.1, hx.2]; simp
  · rintro ⟨r1, r2⟩ -; simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ -; simp
  · rintro ⟨r1, r2⟩ -; simp [coeff_mapCoeffsToSumFun]

noncomputable def mapCoeffsToSumHom (τ : K →+* MvPowerSeries σ₁ K) : MvPowerSeries σ₂ K →+* MvPowerSeries (σ₁ ⊕ σ₂) K where
  toFun := mapCoeffsToSumFun τ
  map_one' := mapCoeffsToSumFun_one τ
  map_mul' := mapCoeffsToSumFun_mul τ
  map_zero' := mapCoeffsToSumFun_zero τ
  map_add' := mapCoeffsToSumFun_add τ

theorem mapCoeffsToSumHom_apply (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : mapCoeffsToSumHom τ F = mapCoeffsToSumFun τ F := rfl

open Classical in
theorem coeff_rename_inl (G : MvPowerSeries σ₁ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (rename (Function.Embedding.inl) G) = if (sumFinsuppEquiv d).2 = 0 then coeff (sumFinsuppEquiv d).1 G else 0 := by
  classical
  split_ifs with h
  · have hd : d = Finsupp.embDomain Function.Embedding.inl (sumFinsuppEquiv d).1 := by
      ext (x | x)
      · simp
      · have := congrArg (fun f => f x) h; simp at this; simp [this]
    conv_lhs => rw [hd]
    rw [coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨a, rfl⟩
    apply h; ext x; simp [Finsupp.mapDomain_of_notMem_range]

theorem mapCoeffsToSumFun_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) :
    mapCoeffsToSumFun τ (C y : MvPowerSeries σ₂ K) = rename Function.Embedding.inl (τ y) := by
  ext d; rw [coeff_mapCoeffsToSumFun_C, coeff_rename_inl]

theorem mapCoeffsToSumFun_X (τ : K →+* MvPowerSeries σ₁ K) (i : σ₂) :
    mapCoeffsToSumFun τ (X i : MvPowerSeries σ₂ K) = X (Sum.inr i) := by
  classical
  ext d
  have key : d = Finsupp.single (Sum.inr i) 1 ↔ (sumFinsuppEquiv d).1 = 0 ∧ (sumFinsuppEquiv d).2 = Finsupp.single i 1 := by
    constructor
    · rintro rfl; constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩; ext (x | x)
      · have := congrArg (fun f => f x) h1; simpa using this
      · have := congrArg (fun f => f x) h2; simpa [Finsupp.single_apply] using this
  rw [coeff_mapCoeffsToSumFun, coeff_X, coeff_X]
  by_cases h2 : (sumFinsuppEquiv d).2 = Finsupp.single i 1 <;> by_cases h1 : (sumFinsuppEquiv d).1 = 0 <;> simp [h1, h2, key, coeff_one]

end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
