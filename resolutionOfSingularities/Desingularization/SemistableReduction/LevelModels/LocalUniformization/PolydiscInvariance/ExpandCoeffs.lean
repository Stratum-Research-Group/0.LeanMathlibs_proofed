import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameBoundedSeries
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ₁ σ₂ : Type}

noncomputable def sumExponentEquiv : (σ₁ ⊕ σ₂ →₀ ℕ) ≃ (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

@[simp] theorem sumExponentEquiv_fst_apply (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₁) : (sumExponentEquiv d).1 x = d (Sum.inl x) := by simp [sumExponentEquiv]
@[simp] theorem sumExponentEquiv_snd_apply (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₂) : (sumExponentEquiv d).2 x = d (Sum.inr x) := by simp [sumExponentEquiv]

theorem sumExponentEquiv_add (a b : σ₁ ⊕ σ₂ →₀ ℕ) : sumExponentEquiv (a + b) = sumExponentEquiv a + sumExponentEquiv b := by
  ext x <;> simp

theorem sumExponentEquiv_symm_add (a b : (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ)) : sumExponentEquiv.symm (a + b) = sumExponentEquiv.symm a + sumExponentEquiv.symm b := by
  apply sumExponentEquiv.injective
  rw [sumExponentEquiv_add]
  simp

theorem eq_zero_iff_sumExponentEquiv_eq_zero {d : σ₁ ⊕ σ₂ →₀ ℕ} : d = 0 ↔ (sumExponentEquiv d).1 = 0 ∧ (sumExponentEquiv d).2 = 0 := by
  constructor
  · rintro rfl
    constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := congrArg (fun f => f x) h1
      simpa using this
    · have := congrArg (fun f => f x) h2
      simpa using this

noncomputable def expandCoeffsFun (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (sumExponentEquiv d).1 (τ (coeff (sumExponentEquiv d).2 F))

theorem coeff_expandCoeffsFun (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (expandCoeffsFun τ F) = coeff (sumExponentEquiv d).1 (τ (coeff (sumExponentEquiv d).2 F)) := rfl

theorem expandCoeffsFun_eq_composeExpansions (τ : K →+* MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K) :
    expandCoeffsFun τ (τ₂ f) = composeExpansions τ τ₂ f := rfl

theorem expandCoeffsFun_add (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    expandCoeffsFun τ (F + G) = expandCoeffsFun τ F + expandCoeffsFun τ G := by
  ext d
  simp [coeff_expandCoeffsFun]

theorem expandCoeffsFun_zero (τ : K →+* MvPowerSeries σ₁ K) : expandCoeffsFun τ (0 : MvPowerSeries σ₂ K) = 0 := by
  ext d
  simp [coeff_expandCoeffsFun]

open Classical in
theorem coeff_expandCoeffsFun_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (expandCoeffsFun τ (C y : MvPowerSeries σ₂ K)) = if (sumExponentEquiv d).2 = 0 then coeff (sumExponentEquiv d).1 (τ y) else 0 := by
  classical
  rw [coeff_expandCoeffsFun, coeff_C]
  split_ifs <;> simp

theorem expandCoeffsFun_one (τ : K →+* MvPowerSeries σ₁ K) : expandCoeffsFun τ (1 : MvPowerSeries σ₂ K) = 1 := by
  classical
  ext d
  have h1 : (1 : MvPowerSeries σ₂ K) = C 1 := by simp
  rw [h1, coeff_expandCoeffsFun_C, map_one, coeff_one, coeff_one]
  by_cases ha : (sumExponentEquiv d).1 = 0 <;> by_cases hb : (sumExponentEquiv d).2 = 0 <;> simp [ha, hb, eq_zero_iff_sumExponentEquiv_eq_zero (d := d)]

theorem expandCoeffsFun_mul (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    expandCoeffsFun τ (F * G) = expandCoeffsFun τ F * expandCoeffsFun τ G := by
  classical
  ext d
  rw [coeff_expandCoeffsFun, coeff_mul, map_sum, map_sum, coeff_mul]
  simp_rw [map_mul, coeff_mul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun r => (((sumExponentEquiv r.1).2, (sumExponentEquiv r.2).2), ((sumExponentEquiv r.1).1, (sumExponentEquiv r.2).1)))
    (fun x => (sumExponentEquiv.symm (x.2.1, x.1.1), sumExponentEquiv.symm (x.2.2, x.1.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r1, r2⟩ hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← hr, sumExponentEquiv_add]
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← sumExponentEquiv_symm_add, Prod.mk_add_mk]
    simp only at hx
    rw [hx.1, hx.2]
    simp
  · rintro ⟨r1, r2⟩ -
    simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ -
    simp
  · rintro ⟨r1, r2⟩ -
    simp [coeff_expandCoeffsFun]

noncomputable def expandCoeffsRingHom (τ : K →+* MvPowerSeries σ₁ K) : MvPowerSeries σ₂ K →+* MvPowerSeries (σ₁ ⊕ σ₂) K where
  toFun := expandCoeffsFun τ
  map_one' := expandCoeffsFun_one τ
  map_mul' := expandCoeffsFun_mul τ
  map_zero' := expandCoeffsFun_zero τ
  map_add' := expandCoeffsFun_add τ

theorem expandCoeffsRingHom_apply (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : expandCoeffsRingHom τ F = expandCoeffsFun τ F := rfl

open Classical in
theorem coeff_rename_inl (G : MvPowerSeries σ₁ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (rename (Function.Embedding.inl) G) = if (sumExponentEquiv d).2 = 0 then coeff (sumExponentEquiv d).1 G else 0 := by
  classical
  split_ifs with h
  · have hd : d = Finsupp.embDomain Function.Embedding.inl (sumExponentEquiv d).1 := by
      ext (x | x)
      · simp
      · have := congrArg (fun f => f x) h
        simp at this
        simp [this]
    conv_lhs => rw [hd]
    rw [coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨a, rfl⟩
    apply h
    ext x
    simp [Finsupp.mapDomain_of_notMem_range]

theorem expandCoeffsFun_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) :
    expandCoeffsFun τ (C y : MvPowerSeries σ₂ K) = rename Function.Embedding.inl (τ y) := by
  ext d
  rw [coeff_expandCoeffsFun_C, coeff_rename_inl]

theorem expandCoeffsFun_X (τ : K →+* MvPowerSeries σ₁ K) (i : σ₂) :
    expandCoeffsFun τ (X i : MvPowerSeries σ₂ K) = X (Sum.inr i) := by
  classical
  ext d
  have key : d = Finsupp.single (Sum.inr i) 1 ↔ (sumExponentEquiv d).1 = 0 ∧ (sumExponentEquiv d).2 = Finsupp.single i 1 := by
    constructor
    · rintro rfl
      constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩
      ext (x | x)
      · have := congrArg (fun f => f x) h1
        simpa using this
      · have := congrArg (fun f => f x) h2
        simpa [Finsupp.single_apply] using this
  rw [coeff_expandCoeffsFun, coeff_X, coeff_X]
  by_cases h2 : (sumExponentEquiv d).2 = Finsupp.single i 1 <;> by_cases h1 : (sumExponentEquiv d).1 = 0 <;>
    simp [h1, h2, key, coeff_one]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
