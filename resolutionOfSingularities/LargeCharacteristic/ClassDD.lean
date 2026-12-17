import LargeCharacteristic.GenericRank

namespace LargeCharacteristic

open IsLocalRing

variable (D : Type*) [CommRing D] [IsLocalRing D] {σ : Type*}

structure IsProjection (φ : MvPowerSeries σ (ResidueField D) →+* D) : Prop where
  injective : Function.Injective φ
  isLocalHom : IsLocalHom φ
  residue_apply_C : ∀ c : ResidueField D, residue D (φ (MvPowerSeries.C c)) = c
  finite : φ.Finite

def IsTorsionFreeVia (φ : MvPowerSeries σ (ResidueField D) →+* D) : Prop :=
  ∀ v d, φ v * d = 0 → v = 0 ∨ d = 0

noncomputable def projectionIdeal (φ : MvPowerSeries σ (ResidueField D) →+* D) : Ideal D :=
  Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))

structure IsReductionProjection (φ : MvPowerSeries σ (ResidueField D) →+* D) : Prop where
  isProjection : IsProjection D φ
  exists_reduction : ∃ N : ℕ,
    maximalIdeal D ^ (N + 1) = projectionIdeal D φ * maximalIdeal D ^ N

noncomputable def projectionRank (φ : MvPowerSeries σ (ResidueField D) →+* D) : ℕ :=
  letI := φ.toModule
  genericRank (MvPowerSeries σ (ResidueField D)) D

structure IsClassDD : Prop where
  isNoetherianRing : IsNoetherianRing D
  isAdicComplete : IsAdicComplete (maximalIdeal D) D
  infinite_residueField : Infinite (ResidueField D)
  exists_projection : ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D),
    IsProjection D φ ∧ IsTorsionFreeVia D φ

noncomputable def ClassDD.mu : ℕ :=
  sInf {r : ℕ | ∃ (n : ℕ) (φ : MvPowerSeries (Fin n) (ResidueField D) →+* D),
    IsProjection D φ ∧ projectionRank D φ = r}

variable {D}

theorem ClassDD.mu_le {n : ℕ} {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}
    (hφ : IsProjection D φ) : ClassDD.mu D ≤ projectionRank D φ :=
  Nat.sInf_le ⟨n, φ, hφ, rfl⟩

section Field

variable (K : Type*) [Field K]

noncomputable def ClassDD.residueEquivOfField : K ≃+* ResidueField K :=
  RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩

noncomputable def ClassDD.fieldProjection :
    MvPowerSeries (Fin 0) (ResidueField K) →+* K :=
  ((ClassDD.residueEquivOfField K).symm : ResidueField K →+* K).comp MvPowerSeries.constantCoeff

private theorem ClassDD.eq_C_constantCoeff (f : MvPowerSeries (Fin 0) (ResidueField K)) :
    f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
  ext μ
  have hμ : μ = 0 := by ext i; exact i.elim0
  subst hμ
  simp

theorem ClassDD.isReductionProjection_fieldProjection : IsReductionProjection K (ClassDD.fieldProjection K) where
  isProjection :=
    { injective := by
        intro f g h
        rw [ClassDD.eq_C_constantCoeff K f, ClassDD.eq_C_constantCoeff K g]
        congr 1
        simpa [ClassDD.fieldProjection] using h
      isLocalHom := ⟨fun f hf => by
        rw [MvPowerSeries.isUnit_iff_constantCoeff]
        refine isUnit_iff_ne_zero.mpr fun h0 => ?_
        simp [ClassDD.fieldProjection, h0] at hf⟩
      residue_apply_C := fun c => by
        simp only [ClassDD.fieldProjection, RingHom.comp_apply, MvPowerSeries.constantCoeff_C,
          RingEquiv.coe_toRingHom]
        exact (ClassDD.residueEquivOfField K).apply_symm_apply c
      finite := RingHom.Finite.of_surjective _ fun x =>
        ⟨MvPowerSeries.C (ClassDD.residueEquivOfField K x), by
          simp [ClassDD.fieldProjection]⟩ }
  exists_reduction := ⟨0, by
    simp [maximalIdeal_eq_bot, projectionIdeal, Set.range_eq_empty]⟩

theorem ClassDD.isClassDD_of_field [Infinite K] : IsClassDD K where
  isNoetherianRing := inferInstance
  isAdicComplete := by rw [maximalIdeal_eq_bot]; infer_instance
  infinite_residueField := Infinite.of_injective _ (ClassDD.residueEquivOfField K).injective
  exists_projection := ⟨0, ClassDD.fieldProjection K,
    (ClassDD.isReductionProjection_fieldProjection K).isProjection, fun v d h => by
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl ((ClassDD.isReductionProjection_fieldProjection K).isProjection.injective
          (h.trans (map_zero _).symm))
      · exact Or.inr h⟩

end Field

end LargeCharacteristic
