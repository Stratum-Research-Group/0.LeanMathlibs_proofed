import Foliation.AllRanks.Local.TowerCharts.RootsOfUnityAction

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem xPrimeE_ne_zero (hA : C.MonomialCondition) (i : Fin C.r) : C.xPrimeE i ≠ 0 := by
  obtain ⟨-, -, -, he, -⟩ := hA
  intro h
  apply he i
  have : C.monomialParam i = 0 := Subtype.ext h
  rw [this, map_zero]

theorem laurentMonomial_ne_zero (hA : C.MonomialCondition) (b : Fin C.r → ℤ) : C.laurentMonomial b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun j _ => zpow_ne_zero _ (xPrimeE_ne_zero hA j))

theorem chartRootOrder_pos (hA : C.MonomialCondition) : 0 < C.chartRootOrder := hA.2.1

theorem xPrimeE_pow_chartRootOrder_mem_K (hA : C.MonomialCondition) (i : Fin C.r) : C.xPrimeE i ^ C.chartRootOrder ∈ D.K := by
  obtain ⟨hx, -, hq, -⟩ := hA
  show ((C.monomialParam i : C.R) : E) ^ C.chartRootOrder ∈ D.K
  rw [hq i]
  exact D.K.toSubfield.prod_mem (fun j _ => D.K.toSubfield.zpow_mem (hx j).1 _)

theorem n_pow_rootOrder_mem_K (hV : D.IsValidWithoutGoodOrDensity n ρ) (i : Fin D.numBoundary) : D.n i ^ D.rootOrder ∈ D.K := by
  rw [hV.isWeakKummerData.2.2.1 i]; exact mem_K_of_mem_O hV (hV.isWeakKummerData.2.1 i)

variable (σ : E →ₐ[D.K] E)

theorem algHom_xPrimeE_eq_root_mul (hA : C.MonomialCondition) (i : Fin C.r) : ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ σ (C.xPrimeE i) = ζ * C.xPrimeE i :=
  exists_rootOfUnity_mul_of_pow_mem σ (xPrimeE_pow_chartRootOrder_mem_K hA i)

theorem algHom_laurentMonomial_eq_root_mul (hA : C.MonomialCondition) (b : Fin C.r → ℤ) :
    ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ σ (C.laurentMonomial b) = ζ * C.laurentMonomial b := by
  choose ζ hζ hσ using algHom_xPrimeE_eq_root_mul σ hA
  exact ⟨∏ j, ζ j ^ b j, prod_zpow_pow_eq_one_of_pow_eq_one hζ b, algHom_prod_zpow_of_eq_mul σ _ ζ hσ b⟩

theorem algHom_n_eq_root_mul (hV : D.IsValidWithoutGoodOrDensity n ρ) (hS4 : C.ContainsRootsOfUnity) (i : Fin D.numBoundary) :
    ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ σ (D.n i) = ζ * D.n i := by
  obtain ⟨ζ, h1, h2⟩ := exists_rootOfUnity_mul_of_pow_mem σ (n_pow_rootOrder_mem_K hV i)
  exact ⟨ζ, pow_eq_one_of_pow_eq_one_of_dvd h1 hS4.1, h2⟩

theorem algHom_eq_root_mul_of_isHomogeneous (hV : D.IsValidWithoutGoodOrDensity n ρ) (hS4 : C.ContainsRootsOfUnity) {y : E} (hy : D.IsHomogeneous y) :
    ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ σ y = ζ * y := by
  obtain ⟨k₀, hk₀, al, rfl⟩ := hy
  choose ζ hζ hσ using algHom_n_eq_root_mul σ hV hS4 (C := C)
  refine ⟨∏ j, ζ j ^ al j, prod_zpow_pow_eq_one_of_pow_eq_one hζ al, ?_⟩
  rw [map_mul, algHom_prod_zpow_of_eq_mul σ _ ζ hσ al]
  have : σ k₀ = k₀ := by simpa using σ.commutes (⟨k₀, hk₀⟩ : D.K)
  rw [this]; ring

theorem algHom_sigmaE_eq_root_mul (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hS4 : C.ContainsRootsOfUnity) (i : Fin D.numBoundary) :
    ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ σ (C.sigmaE i) = ζ * C.sigmaE i := by
  have hn : D.n i = C.sigmaE i * C.laurentMonomial (C.boundaryExponent i) := hA.2.2.2.2.2.2.2.2.2 i
  obtain ⟨ζ₁, h₁, e₁⟩ := algHom_n_eq_root_mul σ hV hS4 (C := C) i
  obtain ⟨ζ₂, h₂, e₂⟩ := algHom_laurentMonomial_eq_root_mul σ hA (C.boundaryExponent i)
  have hx := laurentMonomial_ne_zero hA (C.boundaryExponent i)
  have hζ₂ : ζ₂ ≠ 0 := by rintro rfl; rw [zero_pow (chartRootOrder_pos hA).ne'] at h₂; exact zero_ne_one h₂
  refine ⟨ζ₁ / ζ₂, by rw [div_pow, h₁, h₂, div_one], ?_⟩
  have : σ (D.n i) = σ (C.sigmaE i) * (ζ₂ * C.laurentMonomial (C.boundaryExponent i)) := by rw [hn, map_mul, e₂]
  rw [e₁, hn] at this
  have h3 : (σ (C.sigmaE i) * ζ₂) * C.laurentMonomial (C.boundaryExponent i) = (ζ₁ * C.sigmaE i) * C.laurentMonomial (C.boundaryExponent i) := by
    linear_combination -this
  have h4 := mul_right_cancel₀ hx h3
  rw [div_mul_eq_mul_div, eq_div_iff hζ₂]; linear_combination h4

theorem algHom_uE_eq (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (hS4 : C.ContainsRootsOfUnity) (p : Fin C.c) :
    ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ (C.center p = 0 → σ (C.uE p) = ζ * C.uE p) ∧
      (C.center p ≠ 0 → σ (C.uE p) = ζ⁻¹ * (C.uE p + (C.center p - σ (C.center p)) / C.laurentMonomial (C.radiusExponent p))) := by
  obtain ⟨hu, hy, hrest⟩ := hB p
  have hu' : C.uE p * C.laurentMonomial (C.radiusExponent p) = C.y p - C.center p := hu
  obtain ⟨ζ₂, h₂, e₂⟩ := algHom_laurentMonomial_eq_root_mul σ hA (C.radiusExponent p)
  have hx := laurentMonomial_ne_zero hA (C.radiusExponent p)
  have hζ₂ : ζ₂ ≠ 0 := by rintro rfl; rw [zero_pow (chartRootOrder_pos hA).ne'] at h₂; exact zero_ne_one h₂
  have key : σ (C.uE p) * (ζ₂ * C.laurentMonomial (C.radiusExponent p)) = σ (C.y p) - σ (C.center p) := by
    rw [← e₂, ← map_mul, hu', map_sub]
  by_cases ha : C.center p = 0
  · obtain ⟨ζ₁, h₁, e₁⟩ := algHom_eq_root_mul_of_isHomogeneous σ hV hS4 (C := C) hy
    refine ⟨ζ₁ / ζ₂, by rw [div_pow, h₁, h₂, div_one], fun _ => ?_, fun h => absurd ha h⟩
    rw [ha, map_zero, sub_zero, e₁] at key
    rw [ha, sub_zero] at hu'
    have h3 : (σ (C.uE p) * ζ₂) * C.laurentMonomial (C.radiusExponent p) = (ζ₁ * C.uE p) * C.laurentMonomial (C.radiusExponent p) := by
      rw [← hu'] at key; linear_combination key
    have h4 := mul_right_cancel₀ hx h3
    rw [div_mul_eq_mul_div, eq_div_iff hζ₂]; linear_combination h4
  · refine ⟨ζ₂, h₂, fun h => absurd h ha, fun _ => ?_⟩
    have hyK : C.y p ∈ D.K := by
      rcases hrest with h | h
      · exact absurd h ha
      · exact h.1
    have hfix : σ (C.y p) = C.y p := by simpa using σ.commutes (⟨C.y p, hyK⟩ : D.K)
    rw [hfix] at key
    have h3 : (σ (C.uE p) * ζ₂) * C.laurentMonomial (C.radiusExponent p) = (C.uE p + (C.center p - σ (C.center p)) / C.laurentMonomial (C.radiusExponent p)) * C.laurentMonomial (C.radiusExponent p) := by
      rw [add_mul, div_mul_cancel₀ _ hx]; linear_combination key - hu'
    have h4 := mul_right_cancel₀ hx h3
    rw [← h4]; field_simp

end Chart

end Foliation.AllRanks.Local.TowerCharts
