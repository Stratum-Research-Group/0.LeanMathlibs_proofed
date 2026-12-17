import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.NormBoundIdeals
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

variable {k KY : Type u} [Field k] [Field KY] [Algebra k KY] {ι V : Type} {Ach : ι → Subalgebra k KY}
  {co : V → KY} {hco : ∀ i v, co v ∈ Ach i} {vT : V} {B : Type u} [CommRing B] [Algebra k B] {T : B}

variable [IsDomain B] [IsIntegrallyClosed B]

private theorem awayExt_eq_of_comp {R : Type u} [CommRing R] [Algebra k R] {κ : Type u} [Field κ] [Algebra k κ] {s : R}
    (ξ : R →ₐ[k] HahnRing κ) (hs : IsUnit (ξ s)) (y : Localization.Away s →ₐ[k] HahnRing κ)
    (h : y.comp (IsScalarTower.toAlgHom k R (Localization.Away s)) = ξ) : awayPointExtension ξ hs = y := by
  subst h
  obtain ⟨_, e⟩ := awayExtension_restrict y
  exact e

theorem le_map_normBoundIdeal_step (C : AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0) (hft : ∀ i, Algebra.FiniteType k (Ach i))
    (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ) (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
      (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < hahnNorm (y ⟨_, hco i vT⟩) →
      hahnNorm (y ⟨_, hco i vT⟩) < 1 → setNorm y (I i : Set (Ach i)) = setNorm y' (I i' : Set (Ach i')))
    (m m'' : Fin C.size) (hs : C.denominator m ≠ 0) (hs'' : C.denominator m'' ≠ 0) (x : Localization.Away (C.denominator m))
    (hx : x ∈ (integralClosurePowIdeal I d (C.chartIndex m)).map (C.chartMap m)) (N : ℕ) (b : B)
    (hb : x * algebraMap B (Localization.Away (C.denominator m)) (C.denominator m) ^ N = algebraMap B _ b) :
    ∃ N'' : ℕ, ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B →ₐ[k] HahnRing κ, 0 < hahnNorm (ξ T) →
      hahnNorm (ξ T) < 1 → ∀ (hm'' : IsUnit (ξ (C.denominator m''))), hahnNorm (ξ (C.denominator m ^ N'' * b)) ≤ chartNormBound C I d ξ m'' hm'' := by
  classical
  have h2 := isDomain_isIntegrallyClosed_away (C.denominator m'') hs''
  have := h2.1
  have := h2.2
  have := hft (C.chartIndex m'')
  have hinj2 : Function.Injective (algebraMap B (Localization.Away (C.denominator m''))) :=
    IsLocalization.injective (Localization.Away (C.denominator m'')) (powers_le_nonZeroDivisors_of_noZeroDivisors hs'')
  have hu : algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m) ≠ 0 := fun h => hs (hinj2 (by rw [h, map_zero]))
  have h3 := isDomain_isIntegrallyClosed_away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)) hu
  have := h3.1
  have := h3.2
  have hinj3 : Function.Injective (algebraMap (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)))) :=
    IsLocalization.injective (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
  let φ : Ach (C.chartIndex m'') →ₐ[k] Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)) :=
    (IsScalarTower.toAlgHom k (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)))).comp (C.chartMap m'')
  have hφ : letI := φ.toRingHom.toAlgebra; Algebra.Smooth (Ach (C.chartIndex m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) := by
    let : Algebra (Ach (C.chartIndex m'')) (Localization.Away (C.denominator m'')) := (C.chartMap m'').toRingHom.toAlgebra
    have : Algebra.Smooth (Ach (C.chartIndex m'')) (Localization.Away (C.denominator m'')) := C.smooth m''
    let : Algebra (Ach (C.chartIndex m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) := φ.toRingHom.toAlgebra
    have hst := IsScalarTower.of_algebraMap_eq (R := Ach (C.chartIndex m'')) (S := Localization.Away (C.denominator m'')) (A := Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)))
      (fun _ => rfl)
    exact @Algebra.Smooth.comp (Ach (C.chartIndex m'')) _ (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) _ _ _ _ _ hst _ _
  have hφt : φ ⟨co vT, hco (C.chartIndex m'') vT⟩ = algebraMap B (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) T := by
    simp only [φ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', C.chartMap_parameter]
    exact (IsScalarTower.algebraMap_apply B (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) T).symm
  have hmem : algebraMap B (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) b ∈ (integralClosurePowIdeal I d (C.chartIndex m'')).map φ := by
    refine mem_ideal_of_norm_bound φ hφ (I (C.chartIndex m'')) d _ k₀ (hTk _) ?_ _ ?_
    · rw [hφt]
      intro h
      apply hT0
      apply hinj2
      apply hinj3
      rw [map_zero, map_zero, ← IsScalarTower.algebraMap_apply]
      exact h
    · intro κ _ _ hκ y h0 h1
      let ξ : B →ₐ[k] HahnRing κ := y.comp (IsScalarTower.toAlgHom k B (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))))
      let y2 : (Localization.Away (C.denominator m'')) →ₐ[k] HahnRing κ := y.comp (IsScalarTower.toAlgHom k (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))))
      have hξ2 : y2.comp (IsScalarTower.toAlgHom k B (Localization.Away (C.denominator m''))) = ξ := by
        ext c
        simp only [y2, ξ, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        rw [← IsScalarTower.algebraMap_apply]
      have hξT : y (φ ⟨co vT, hco (C.chartIndex m'') vT⟩) = ξ T := by
        rw [hφt]
        rfl
      rw [hξT] at h0 h1
      have hm2 : IsUnit (ξ (C.denominator m'')) := by
        rw [← hξ2]
        simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
        exact (IsLocalization.Away.algebraMap_isUnit (C.denominator m'')).map y2
      have hm1 : IsUnit (ξ (C.denominator m)) := by
        show IsUnit (y (algebraMap B (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) (C.denominator m)))
        rw [IsScalarTower.algebraMap_apply B (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)))]
        exact (IsLocalization.Away.algebraMap_isUnit (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))).map y
      have hext2 : awayPointExtension ξ hm2 = y2 := awayExt_eq_of_comp ξ hm2 y2 hξ2
      have hbx : hahnNorm (ξ b) ≤ hahnNorm (awayPointExtension ξ hm1 x) := by
        have e := congrArg (awayPointExtension ξ hm1) hb
        rw [map_mul, map_pow, awayExtension_algebraMap, awayExtension_algebraMap] at e
        rw [← e, HahnNorm.hahnNorm_mul]
        exact mul_le_of_le_one_right (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)
      have hx1 : hahnNorm (awayPointExtension ξ hm1 x) ≤ chartNormBound C I d ξ m hm1 := by
        unfold chartNormBound
        rw [← supNorm_map]
        exact le_supNorm _ hx
      have heq := chartNormBound_eq C I d hCoh hκ ξ h0 h1 m m'' hm1 hm2
      have hfin : chartNormBound C I d ξ m'' hm2 =
          setNorm (y.comp φ) (integralClosurePowIdeal I d (C.chartIndex m'') : Set (Ach (C.chartIndex m''))) := by
        unfold chartNormBound
        rw [hext2]
        rfl
      calc hahnNorm (y (algebraMap B (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) b)) = hahnNorm (ξ b) := rfl
        _ ≤ _ := hbx.trans (hx1.trans (heq.trans hfin).le)
  have hmem2 : algebraMap (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) (algebraMap B (Localization.Away (C.denominator m'')) b) ∈
      ((integralClosurePowIdeal I d (C.chartIndex m'')).map (C.chartMap m'')).map (algebraMap (Localization.Away (C.denominator m'')) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m)))) := by
    rw [← IsScalarTower.algebraMap_apply]
    refine (Ideal.map_le_iff_le_comap.mpr ?_) hmem
    intro a ha
    exact Ideal.mem_comap.mpr (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
    (Submonoid.powers (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) (Localization.Away (algebraMap B (Localization.Away (C.denominator m'')) (C.denominator m))) _ _).mp hmem2
  refine ⟨n, fun κ _ _ hκ ξ h0 h1 hm'' => ?_⟩
  beta_reduce at hn
  rw [← map_pow, ← map_mul] at hn
  unfold chartNormBound
  rw [← supNorm_map, ← awayExtension_algebraMap ξ hm'' (C.denominator m ^ n * b)]
  exact le_supNorm _ hn

theorem map_normBoundIdeal_le (C : AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0) (hft : ∀ i, Algebra.FiniteType k (Ach i))
    (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ) (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i) (m : Fin C.size) :
    (normBoundIdeal C I d).map (algebraMap B (Localization.Away (C.denominator m))) ≤ (integralClosurePowIdeal I d (C.chartIndex m)).map (C.chartMap m) := by
  by_cases hs : C.denominator m = 0
  · have := subsingleton_away_of_eq_zero hs
    intro x _
    rw [Subsingleton.elim x 0]
    exact Ideal.zero_mem _
  have h2 := isDomain_isIntegrallyClosed_away (C.denominator m) hs
  have := h2.1
  have := h2.2
  have := hft (C.chartIndex m)
  have hinj : Function.Injective (algebraMap B (Localization.Away (C.denominator m))) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  rw [Ideal.mem_comap]
  refine mem_ideal_of_norm_bound (C.chartMap m) (C.smooth m) (I (C.chartIndex m)) d _ k₀ (hTk _) ?_ _ ?_
  · rw [C.chartMap_parameter]
    intro h
    exact hT0 (hinj (by rw [h, map_zero]))
  · intro κ _ _ hκ y h0 h1
    obtain ⟨hs', hy⟩ := awayExtension_restrict y
    rw [C.chartMap_parameter] at h0 h1
    have e := hb κ hκ (y.comp (IsScalarTower.toAlgHom k B _)) h0 h1 m hs'
    unfold chartNormBound at e
    rw [hy] at e
    exact e

theorem le_map_normBoundIdeal (C : AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0) (hft : ∀ i, Algebra.FiniteType k (Ach i))
    (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ) (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
      (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < hahnNorm (y ⟨_, hco i vT⟩) →
      hahnNorm (y ⟨_, hco i vT⟩) < 1 → setNorm y (I i : Set (Ach i)) = setNorm y' (I i' : Set (Ach i')))
    (m : Fin C.size) :
    (integralClosurePowIdeal I d (C.chartIndex m)).map (C.chartMap m) ≤ (normBoundIdeal C I d).map (algebraMap B (Localization.Away (C.denominator m))) := by
  classical
  by_cases hs : C.denominator m = 0
  · have := subsingleton_away_of_eq_zero hs
    intro x _
    rw [Subsingleton.elim x 0]
    exact Ideal.zero_mem _
  intro x hx
  obtain ⟨⟨b, ⟨_, N, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers (C.denominator m)) x
  have hb0 : x * algebraMap B (Localization.Away (C.denominator m)) (C.denominator m ^ N) =
      algebraMap B (Localization.Away (C.denominator m)) b := hb
  have hb1 : x * algebraMap B (Localization.Away (C.denominator m)) (C.denominator m) ^ N =
      algebraMap B (Localization.Away (C.denominator m)) b := by
    rw [← map_pow]
    exact hb0
  have key : ∀ m'' : Fin C.size, ∃ N'' : ℕ, ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ ξ : B →ₐ[k] HahnRing κ, 0 < hahnNorm (ξ T) → hahnNorm (ξ T) < 1 →
        ∀ (hm'' : IsUnit (ξ (C.denominator m''))),
          hahnNorm (ξ (C.denominator m ^ N'' * b)) ≤ chartNormBound C I d ξ m'' hm'' := by
    intro m''
    by_cases hs'' : C.denominator m'' = 0
    · refine ⟨0, fun κ _ _ _ ξ _ _ hm'' => absurd hm'' ?_⟩
      rw [hs'', map_zero]
      exact not_isUnit_zero
    · exact le_map_normBoundIdeal_step C hT0 hft I d k₀ hTk hCoh m m'' hs hs'' x hx N b hb1
  choose Nf hNf using key
  have hmemB : C.denominator m ^ (Finset.univ.sup Nf) * b ∈ normBoundIdeal C I d := by
    intro κ _ _ hκ ξ h0 h1 m'' hm''
    have hle : Nf m'' ≤ Finset.univ.sup Nf := Finset.le_sup (Finset.mem_univ _)
    have e : C.denominator m ^ (Finset.univ.sup Nf) * b =
        C.denominator m ^ (Finset.univ.sup Nf - Nf m'') * (C.denominator m ^ Nf m'' * b) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [e, map_mul, HahnNorm.hahnNorm_mul]
    exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans
      (hNf m'' κ hκ ξ h0 h1 hm'')
  have hxM : x * algebraMap B (Localization.Away (C.denominator m)) (C.denominator m ^ (N + Finset.univ.sup Nf)) =
      algebraMap B (Localization.Away (C.denominator m)) (C.denominator m ^ (Finset.univ.sup Nf) * b) := by
    rw [pow_add, map_mul, map_mul, ← mul_assoc, hb0]
    ring
  have hunit : IsUnit (algebraMap B (Localization.Away (C.denominator m)) (C.denominator m ^ (N + Finset.univ.sup Nf))) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (C.denominator m)).pow _
  exact (Ideal.mul_unit_mem_iff_mem _ hunit).mp (hxM ▸ Ideal.mem_map_of_mem _ hmemB)

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
