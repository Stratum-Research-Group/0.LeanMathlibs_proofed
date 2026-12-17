import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TriangularSystem
open MvPowerSeries MvPowerSeries.WithPiTopology Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K] {σ : Type} [Finite σ]

noncomputable def evalCoeffsHom (τ : K →+* MvPowerSeries σ K) : MvPowerSeries σ K →+* MvPowerSeries σ K :=
  letI : UniformSpace K := ⊥
  eval₂Hom (φ := τ) (a := X) continuous_of_discreteTopology
    (HasSubst.X (S := K) (σ := σ)).hasEval

theorem coeff_evalCoeffsHom [DecidableEq σ] (τ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (evalCoeffsHom τ F) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, coeff p.1 (τ (coeff p.2 F)) := by
  let : UniformSpace K := ⊥
  have hs := (hasSum_eval₂ (φ := τ) (a := X) continuous_of_discreteTopology
    (HasSubst.X (S := K) (σ := σ)).hasEval F).map (coeff d) (continuous_coeff K d)
  have h1 : evalCoeffsHom τ F = eval₂ τ X F := by
    simp only [evalCoeffsHom]; rw [coe_eval₂Hom]
  rw [h1]
  set f : (σ →₀ ℕ) → K := fun e => coeff d (τ (coeff e F) * e.prod fun s n => X s ^ n) with hf
  have hfe : ∀ e, f e = if e ≤ d then coeff (d - e) (τ (coeff e F)) else 0 := by
    intro e
    simp only [hf, ← monomial_one_eq, coeff_mul_monomial, mul_one]
  have hs2 : HasSum f (∑ e ∈ (Finset.HasAntidiagonal.antidiagonal d).image Prod.snd, f e) := by
    apply hasSum_sum_of_ne_finset_zero
    intro e he
    rw [hfe, if_neg]
    intro hle
    apply he
    rw [Finset.mem_image]
    exact ⟨(d - e, e), by simp [tsub_add_cancel_of_le hle], rfl⟩
  have := hs.unique hs2
  rw [this, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [hfe, if_pos (by rw [← hp]; exact le_add_self)]
    congr 2
    rw [← hp, add_tsub_cancel_right]
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp hq
    ext1
    · have : p.1 + p.2 = q.1 + q.2 := by rw [hp, hq]
      rw [hpq] at this; exact add_right_cancel this
    · exact hpq

theorem evalCoeffsHom_eq_coeffLinearExtension (τ : K →+* MvPowerSeries σ K) (F : MvPowerSeries σ K) : evalCoeffsHom τ F = coeffLinearExtension (⇑τ) F := by
  classical
  ext d
  rw [coeff_evalCoeffsHom]
  unfold coeffLinearExtension
  convert rfl using 0
  rfl
end

section
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} [Finite σ]

theorem evalCoeffsHom_C (τ : K →+* MvPowerSeries σ K) (f : K) : evalCoeffsHom τ (C f) = τ f := by
  let : UniformSpace K := ⊥
  simp only [evalCoeffsHom]; rw [coe_eval₂Hom, eval₂_C]

theorem evalCoeffsHom_X (τ : K →+* MvPowerSeries σ K) (i : σ) : evalCoeffsHom τ (X i) = X i := by
  let : UniformSpace K := ⊥
  simp only [evalCoeffsHom]; rw [coe_eval₂Hom, eval₂_X]

theorem exists_algEquiv_eq_coeffLinearExtension_of_isConstantCoeffSection (τ : PowerSeriesHom k K σ) (hτ : IsConstantCoeffSection (⇑τ)) :
    ∃ θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K, (∀ F, θ F = coeffLinearExtension (⇑τ) F) ∧ (∀ i, θ (X i) = X i) ∧
      (∀ f, θ (C f) = τ f) ∧ (∀ F, constantCoeff (θ F) = constantCoeff F) ∧
      ∀ S : AddSubgroup K, Preserves (⇑τ) S → ∀ F, HasCoeffsIn S (θ F) ↔ HasCoeffsIn S F := by
  classical
  let T0 := evalCoeffsHom (τ : K →+* MvPowerSeries σ K)
  let θa : MvPowerSeries σ K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K :=
    AlgHom.mk T0 (Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot T0)
  let t : (σ →₀ ℕ) → Finset ((σ →₀ ℕ) × (σ →₀ ℕ)) := fun d =>
    (Finset.HasAntidiagonal.antidiagonal d).erase (0, d)
  let φ : (σ →₀ ℕ) → ((σ →₀ ℕ) × (σ →₀ ℕ)) → K →+ K := fun _ p =>
    (coeff p.1 : MvPowerSeries σ K →ₗ[K] K).toAddMonoidHom.comp (τ : K →+* MvPowerSeries σ K).toAddMonoidHom
  have hg : ∀ d, ∀ p ∈ t d, (p.2).degree < d.degree := by
    intro d p hp
    rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h1 : p.1 ≠ 0 := by
      intro h
      apply hp.1
      ext1
      · exact h
      · rw [← hp.2, h, zero_add]
    rw [← hp.2, map_add]
    have : 0 < p.1.degree := Nat.pos_of_ne_zero (by rwa [Ne, Finsupp.degree_eq_zero_iff])
    omega
  have hT : ∀ F d, coeff d (T0.toAddMonoidHom F) = coeff d F + ∑ p ∈ t d, φ d p (coeff p.2 F) := by
    intro F d
    show coeff d (T0 F) = _
    have hmem : ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d := by simp
    rw [coeff_evalCoeffsHom, ← Finset.add_sum_erase _ _ hmem]
    congr 1
    rw [coeff_zero_eq_constantCoeff_apply]; exact hτ _
  have hbij := triangular_bijective t (fun _ p => p.2) φ hg T0.toAddMonoidHom hT
  refine ⟨AlgEquiv.ofBijective θa hbij, fun F => evalCoeffsHom_eq_coeffLinearExtension _ F, fun i => evalCoeffsHom_X _ i,
    fun f => evalCoeffsHom_C _ f, ?_, ?_⟩
  · intro F
    show constantCoeff (T0 F) = _
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_evalCoeffsHom, Finset.HasAntidiagonal.antidiagonal_zero,
      Finset.sum_singleton]
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]
    exact hτ _
  · intro S hS F
    exact triangular_coeff_mem_iff t (fun _ p => p.2) φ hg T0.toAddMonoidHom hT S (fun d p _ x hx => hS x hx p.1) F
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution
