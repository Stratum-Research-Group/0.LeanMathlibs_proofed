import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.LocalInvariant.LengthBounds

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

open MvPowerSeries

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem equalRanks_length_eq_length_residueField [Algebra (ResidueField D) D]
    (hres : ∀ c : ResidueField D, residue D (algebraMap (ResidueField D) D c) = c)
    (M : Type*) [AddCommGroup M] [Module D M] [Module (ResidueField D) M]
    [IsScalarTower (ResidueField D) D M] :
    Module.length D M = Module.length (ResidueField D) M := by
  have : IsLocalHom (algebraMap (ResidueField D) D) := ⟨fun a ha => by
    by_contra h
    rw [isUnit_iff_ne_zero, not_not] at h
    subst h
    simp at ha⟩
  rw [IsLocalRing.length_restrictScalars (ResidueField D) D M]
  have hs : Function.Surjective
      (algebraMap (ResidueField (ResidueField D)) (ResidueField D)) := by
    intro y
    obtain ⟨d, rfl⟩ := residue_surjective y
    refine ⟨residue (ResidueField D) (residue D d), ?_⟩
    rw [ResidueField.algebraMap_residue, hres]
  rw [Module.length_eq_of_surjective hs, Module.length_eq_one (ResidueField D) (ResidueField D),
    mul_one]

variable {σ : Type*} [Fintype σ]

theorem equalRanks_restrictScalars_pow [Algebra (MvPowerSeries σ (ResidueField D)) D] (k : ℕ) :
    (projectionIdeal D (algebraMap (MvPowerSeries σ (ResidueField D)) D) ^ k).restrictScalars
        (MvPowerSeries σ (ResidueField D)) =
      (lengthBoundsOrderIdeal σ (ResidueField D) k • ⊤ :
        Submodule (MvPowerSeries σ (ResidueField D)) D) := by
  rw [← lengthBounds_pow_span_X_eq_orderIdeal, Ideal.smul_top_eq_map, Ideal.map_pow, Ideal.map_span,
    ← Set.range_comp]
  rfl

theorem equalRanks_length_quotient_pow [Algebra (MvPowerSeries σ (ResidueField D)) D]
    [Algebra (ResidueField D) D] [IsScalarTower (ResidueField D) (MvPowerSeries σ (ResidueField D)) D]
    (k : ℕ) :
    Module.length (ResidueField D)
        (D ⧸ projectionIdeal D (algebraMap (MvPowerSeries σ (ResidueField D)) D) ^ k) =
      Module.length (ResidueField D) (D ⧸ (lengthBoundsOrderIdeal σ (ResidueField D) k • ⊤ :
        Submodule (MvPowerSeries σ (ResidueField D)) D)) := by
  let I := projectionIdeal D (algebraMap (MvPowerSeries σ (ResidueField D)) D) ^ k
  let e := ((Submodule.quotEquivOfEq _ _ (equalRanks_restrictScalars_pow (D := D) k)).symm.trans
    (Submodule.Quotient.restrictScalarsEquiv (MvPowerSeries σ (ResidueField D)) I))
  exact (e.restrictScalars (ResidueField D)).length_eq.symm

theorem equalRanks_count_congr {σ τ : Type*} [Fintype σ] [Fintype τ]
    (h : Fintype.card σ = Fintype.card τ) (k : ℕ) :
    lengthBoundsCount σ k = lengthBoundsCount τ k := by
  classical
  let e : σ ≃ τ := Fintype.equivOfCardEq h
  unfold lengthBoundsCount
  exact Nat.card_congr (Equiv.subtypeEquiv (Finsupp.equivCongrLeft e) (fun μ => by
    rw [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain,
      Finsupp.degree_mapDomain]))

theorem equalRanks_card_eq {σ τ : Type*} [Fintype σ] [Fintype τ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} {φ' : MvPowerSeries τ (ResidueField D) →+* D}
    (hφ : IsProjection D φ) (hφ' : IsProjection D φ') : Fintype.card σ = Fintype.card τ := by
  have h1 : ringKrullDim (MvPowerSeries σ (ResidueField D)) = ringKrullDim D := by
    let _ := φ.toAlgebra
    have : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
    exact ringKrullDim_eq_of_isIntegral hφ.injective
  have h2 : ringKrullDim (MvPowerSeries τ (ResidueField D)) = ringKrullDim D := by
    let _ := φ'.toAlgebra
    have : Module.Finite (MvPowerSeries τ (ResidueField D)) D := hφ'.finite
    exact ringKrullDim_eq_of_isIntegral hφ'.injective
  rw [ringKrullDim_mvPowerSeries] at h1 h2
  exact_mod_cast h1.trans h2.symm

theorem equalRanks_estimate {σ : Type*} [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D}
    (hφ : IsProjection D φ) :
    ∃ c e : ℕ, ∀ k : ℕ,
      Module.length D (D ⧸ projectionIdeal D φ ^ k) ≤
        ((projectionRank D φ * lengthBoundsCount σ k +
          c * (lengthBoundsCount σ k - lengthBoundsCount σ (k - e)) : ℕ) : ℕ∞) ∧
      ((projectionRank D φ * lengthBoundsCount σ k : ℕ) : ℕ∞) ≤
        Module.length D (D ⧸ projectionIdeal D φ ^ k) +
          ((c * (lengthBoundsCount σ k - lengthBoundsCount σ (k - e)) : ℕ) : ℕ∞) := by
  let _ : Algebra (MvPowerSeries σ (ResidueField D)) D := φ.toAlgebra
  let _ : Algebra (ResidueField D) D :=
    (φ.comp (algebraMap (ResidueField D) (MvPowerSeries σ (ResidueField D)))).toAlgebra
  have : IsScalarTower (ResidueField D) (MvPowerSeries σ (ResidueField D)) D :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφ.finite
  have hres : ∀ c : ResidueField D, residue D (algebraMap (ResidueField D) D c) = c := by
    intro c
    change residue D (φ (algebraMap (ResidueField D) (MvPowerSeries σ (ResidueField D)) c)) = c
    rw [MvPowerSeries.algebraMap_apply]
    exact hφ.residue_apply_C c
  have hL : ∀ k, Module.length D (D ⧸ projectionIdeal D φ ^ k) =
      Module.length (ResidueField D) (D ⧸ (lengthBoundsOrderIdeal σ (ResidueField D) k • ⊤ :
        Submodule (MvPowerSeries σ (ResidueField D)) D)) := by
    intro k
    rw [equalRanks_length_eq_length_residueField hres]
    exact equalRanks_length_quotient_pow (D := D) k
  obtain ⟨c, e, h⟩ := lengthBounds_length_estimate (σ := σ) (κ := ResidueField D) D
  refine ⟨c, e, fun k => ?_⟩
  rw [hL]
  exact h k

theorem equalRanks_sandwich {σ τ : Type*} [Fintype σ] [Fintype τ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} {φ' : MvPowerSeries τ (ResidueField D) →+* D}
    (hφ : IsReductionProjection D φ) (hφ' : IsProjection D φ') :
    ∃ N : ℕ, ∀ k : ℕ, Module.length D (D ⧸ projectionIdeal D φ ^ k) ≤
      Module.length D (D ⧸ projectionIdeal D φ' ^ (k + N)) := by
  obtain ⟨N, hN⟩ := hφ.exists_reduction
  have hle' : projectionIdeal D φ' ≤ maximalIdeal D := by
    rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have := hφ'.isLocalHom
    refine map_nonunit φ' _ ((IsLocalRing.mem_maximalIdeal _).mpr fun h => ?_)
    have := isUnit_iff_constantCoeff.mp h
    simp at this
  have hpow : ∀ j, maximalIdeal D ^ (N + j) ≤ projectionIdeal D φ ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc maximalIdeal D ^ (N + (j + 1)) = maximalIdeal D ^ (N + 1) * maximalIdeal D ^ j := by
            rw [← pow_add]; ring_nf
        _ = projectionIdeal D φ * maximalIdeal D ^ (N + j) := by rw [hN, mul_assoc, ← pow_add]
        _ ≤ projectionIdeal D φ * projectionIdeal D φ ^ j := Ideal.mul_mono_right ih
        _ = projectionIdeal D φ ^ (j + 1) := by rw [pow_succ']
  refine ⟨N, fun k => ?_⟩
  have hsub : projectionIdeal D φ' ^ (k + N) ≤ projectionIdeal D φ ^ k :=
    (Ideal.pow_right_mono hle' (k + N)).trans (by rw [add_comm]; exact hpow k)
  refine Module.length_le_of_surjective (Submodule.mapQ _ _ LinearMap.id (fun x hx => hsub hx)) ?_
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  exact ⟨Submodule.Quotient.mk y, rfl⟩

theorem equalRanks_projectionRank_le {σ τ : Type*} [Fintype σ] [Fintype τ]
    {φ : MvPowerSeries σ (ResidueField D) →+* D} {φ' : MvPowerSeries τ (ResidueField D) →+* D}
    (hφ : IsReductionProjection D φ) (hφ' : IsProjection D φ') :
    projectionRank D φ ≤ projectionRank D φ' := by
  obtain ⟨c, e, h⟩ := equalRanks_estimate hφ.isProjection
  obtain ⟨c', e', h'⟩ := equalRanks_estimate hφ'
  obtain ⟨N, hN⟩ := equalRanks_sandwich hφ hφ'
  have hF : ∀ k, lengthBoundsCount τ k = lengthBoundsCount σ k :=
    equalRanks_count_congr (equalRanks_card_eq hφ' hφ.isProjection)
  apply lengthBounds_le_of_count (σ := σ) (projectionRank D φ) (projectionRank D φ') c c' N e e'
  intro k
  have a1 := (h k).2
  have a2 := hN k
  have a3 := (h' (k + N)).1
  simp only [hF] at a3
  have key : ((projectionRank D φ * lengthBoundsCount σ k : ℕ) : ℕ∞) ≤
      ((projectionRank D φ' * lengthBoundsCount σ (k + N) +
        c' * (lengthBoundsCount σ (k + N) - lengthBoundsCount σ (k + N - e')) +
        c * (lengthBoundsCount σ k - lengthBoundsCount σ (k - e)) : ℕ) : ℕ∞) := by
    rw [Nat.cast_add]
    exact a1.trans (add_le_add (a2.trans a3) le_rfl)
  exact_mod_cast key

theorem projectionRank_eq_of_isReductionProjection (hD : IsClassDD D) {σ τ : Type*} [Fintype σ]
    [Fintype τ] {φ : MvPowerSeries σ (ResidueField D) →+* D}
    {φ' : MvPowerSeries τ (ResidueField D) →+* D} (hφ : IsReductionProjection D φ)
    (hφ' : IsReductionProjection D φ') : projectionRank D φ = projectionRank D φ' :=
  le_antisymm (equalRanks_projectionRank_le hφ hφ'.isProjection)
    (equalRanks_projectionRank_le hφ' hφ.isProjection)

end LocalInvariant

end LargeCharacteristic

end
