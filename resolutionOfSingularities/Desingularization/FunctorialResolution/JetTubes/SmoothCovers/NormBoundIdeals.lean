import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.IdealMembershipFromNormBounds
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

variable {k KY : Type u} [Field k] [Field KY] [Algebra k KY] {ι V : Type} {Ach : ι → Subalgebra k KY}
  {co : V → KY} {hco : ∀ i v, co v ∈ Ach i} {vT : V} {B : Type u} [CommRing B] [Algebra k B] {T : B}

abbrev integralClosurePowIdeal (I : ∀ i, Ideal (Ach i)) (d : ℕ) (i : ι) : Ideal (Ach i) := Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (I i ^ d)

def chartNormBound (C : AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d : ℕ) {κ : Type u} [Field κ] [Algebra k κ]
    (ξ : B →ₐ[k] HahnRing κ) (m : Fin C.size) (hm : IsUnit (ξ (C.denominator m))) : ℝ :=
  setNorm ((awayPointExtension ξ hm).comp (C.chartMap m)) (integralClosurePowIdeal I d (C.chartIndex m) : Set (Ach (C.chartIndex m)))

def normBoundIdeal (C : AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d : ℕ) : Ideal B where
  carrier := {b | ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B →ₐ[k] HahnRing κ, 0 < hahnNorm (ξ T) →
    hahnNorm (ξ T) < 1 → ∀ m (hm : IsUnit (ξ (C.denominator m))), hahnNorm (ξ b) ≤ chartNormBound C I d ξ m hm}
  zero_mem' := fun κ _ _ _ ξ _ _ m hm => by
    rw [map_zero, HahnNorm.hahnNorm_zero]; exact supNorm_nonneg _ _
  add_mem' := fun {a b} ha hb κ _ _ hκ ξ h0 h1 m hm => by
    rw [map_add]
    exact le_trans (HahnNorm.hahnNorm_add_le_max _ _) (max_le (ha κ hκ ξ h0 h1 m hm) (hb κ hκ ξ h0 h1 m hm))
  smul_mem' := fun c b hb κ _ _ hκ ξ h0 h1 m hm => by
    rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
    exact le_trans (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)) (hb κ hκ ξ h0 h1 m hm)

theorem awayExtension_coord (C : AwayChartCover Ach co hco vT B T) {κ : Type u} [Field κ] [Algebra k κ] (ξ : B →ₐ[k] HahnRing κ)
    (m : Fin C.size) (hm : IsUnit (ξ (C.denominator m))) : (awayPointExtension ξ hm) (C.chartMap m ⟨co vT, hco (C.chartIndex m) vT⟩) = ξ T := by
  rw [C.chartMap_parameter m]
  exact IsLocalization.lift_eq _ _

theorem pow_mem_normBoundIdeal (C : AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ)
    (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i) : T ^ (k₀ * d) ∈ normBoundIdeal C I d := by
  intro κ _ _ _ ξ _ _ m hm
  have hmem : (⟨co vT, hco (C.chartIndex m) vT⟩ : Ach (C.chartIndex m)) ^ (k₀ * d) ∈
      integralClosurePowIdeal I d (C.chartIndex m) := by
    apply IntegralClosurePowers.le_integralClosureIdeal
    rw [pow_mul]
    exact Ideal.pow_mem_pow (hTk _) d
  have hle := le_supNorm ((awayPointExtension ξ hm).comp (C.chartMap m)) hmem
  rw [map_pow, AlgHom.comp_apply, awayExtension_coord C ξ m hm] at hle
  rw [map_pow]
  exact hle

theorem chartNormBound_eq (C : AwayChartCover Ach co hco vT B T) (I : ∀ i, Ideal (Ach i)) (d : ℕ)
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
      (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < hahnNorm (y ⟨_, hco i vT⟩) →
      hahnNorm (y ⟨_, hco i vT⟩) < 1 → setNorm y (I i : Set (Ach i)) = setNorm y' (I i' : Set (Ach i')))
    {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (ξ : B →ₐ[k] HahnRing κ) (h0 : 0 < hahnNorm (ξ T))
    (h1 : hahnNorm (ξ T) < 1) (m m' : Fin C.size) (hm : IsUnit (ξ (C.denominator m))) (hm' : IsUnit (ξ (C.denominator m'))) :
    chartNormBound C I d ξ m hm = chartNormBound C I d ξ m' hm' := by
  unfold chartNormBound integralClosurePowIdeal
  rw [supNorm_integralClosure, supNorm_integralClosure, supNorm_pow, supNorm_pow]
  congr 1
  apply hCoh κ hκ
  · intro v
    exact C.agree κ ξ h0 h1 m m' hm hm' v
  · rw [AlgHom.comp_apply, awayExtension_coord C ξ m hm]
    exact h0
  · rw [AlgHom.comp_apply, awayExtension_coord C ξ m hm]
    exact h1

theorem subsingleton_away_of_eq_zero {s : B} (hs : s = 0) : Subsingleton (Localization.Away s) := by
  subst hs
  exact IsLocalization.subsingleton (M := Submonoid.powers (0 : B)) ⟨1, pow_one 0⟩

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
