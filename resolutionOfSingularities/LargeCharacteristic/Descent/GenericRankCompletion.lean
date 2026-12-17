import LargeCharacteristic.Descent.GenericRankReduction

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing

universe u

variable {B : Type u} [CommRing B] [IsNoetherianRing B] (D : GenericData B)

theorem genericRankRees_algebraMap_completion (z : Ideal B) [z.IsPrime] (b : B) :
    algebraMap B (Completion (Localization.AtPrime z)) b = toCompletion z b :=
  IsScalarTower.algebraMap_apply B (Localization.AtPrime z) (Completion (Localization.AtPrime z)) b

theorem genericRankRees_completion_flat (z : Ideal B) [z.IsPrime] :
    Module.Flat B (Completion (Localization.AtPrime z)) :=
  Module.Flat.trans B (Localization.AtPrime z) (Completion (Localization.AtPrime z))

def genericRankRees_renameEquiv (z : Ideal B) [z.IsPrime] {n f : ℕ} (σ : Fin n ≃ Fin D.e ⊕ Fin f) :
    MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) ≃+*
      MvPowerSeries (Fin n) (ResidueField (Completion (Localization.AtPrime z))) :=
  (MvPowerSeries.renameEquiv (R := ResidueField (Completion (Localization.AtPrime z)))
    (σ := Fin D.e ⊕ Fin f) (τ := Fin n) σ.symm).toRingEquiv

theorem genericRankRees_renameEquiv_X (z : Ideal B) [z.IsPrime] {n f : ℕ}
    (σ : Fin n ≃ Fin D.e ⊕ Fin f) (s : Fin D.e ⊕ Fin f) :
    D.genericRankRees_renameEquiv z σ (MvPowerSeries.X s) = MvPowerSeries.X (σ.symm s) := by
  change MvPowerSeries.rename _ _ = _
  exact MvPowerSeries.rename_X _ s

def genericRankRees_ofWeighted (z : Ideal B) [z.IsPrime] (f : ℕ)
    (F : WeightedProjection (Completion (Localization.AtPrime z)))
    (σ : Fin F.n ≃ Fin D.e ⊕ Fin f) (uz : Fin f → Completion (Localization.AtPrime z))
    (hφ : ∀ s, F.φ (MvPowerSeries.X s) = Sum.elim (fun j => toCompletion z (D.Y j)) uz (σ s))
    (hm : F.m = D.m) (hx : ∀ i : Fin D.m, F.x (Fin.cast hm.symm i) = toCompletion z (D.x i)) :
    FiniteProjection D (Completion (Localization.AtPrime z))
      (ResidueField (Completion (Localization.AtPrime z))) f where
  ψ := F.φ.comp (D.genericRankRees_renameEquiv z σ).toRingHom
  injective := F.isProjection.injective.comp (D.genericRankRees_renameEquiv z σ).injective
  finite := F.isProjection.finite.comp
    (RingHom.Finite.of_surjective _ (D.genericRankRees_renameEquiv z σ).surjective)
  map_X := fun j => by
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      genericRankRees_renameEquiv_X, hφ, Equiv.apply_symm_apply,
      genericRankRees_algebraMap_completion]
    rfl
  surjective := fun d => by
    obtain ⟨p, rfl⟩ := F.surjective_eval d
    refine ⟨MvPolynomial.rename (Fin.cast hm)
      (p.map (D.genericRankRees_renameEquiv z σ).symm.toRingHom), ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename, MvPolynomial.eval₂_map,
      MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext v
      simp
    · funext i
      simp only [Function.comp_apply]
      rw [genericRankRees_algebraMap_completion, ← hx (Fin.cast hm i)]
      simp

theorem genericRankRees_projectionRank [D.P.IsPrime] (z : Ideal B) [z.IsPrime] (f : ℕ)
    (F : WeightedProjection (Completion (Localization.AtPrime z)))
    (σ : Fin F.n ≃ Fin D.e ⊕ Fin f) (uz : Fin f → Completion (Localization.AtPrime z))
    (hφ : ∀ s, F.φ (MvPowerSeries.X s) = Sum.elim (fun j => toCompletion z (D.Y j)) uz (σ s))
    (hx : ∃ hm : F.m = D.m, ∀ i : Fin D.m, F.x (Fin.cast hm.symm i) = toCompletion z (D.x i)) :
    projectionRank (Completion (Localization.AtPrime z)) F.φ = D.rank := by
  have := genericRankRees_completion_flat (B := B) z
  obtain ⟨hm, hx⟩ := hx
  have h1 := (D.genericRankRees_ofWeighted z f F σ uz hφ hm hx).rank_eq_rank
  let _ := F.φ.toAlgebra
  let _ := (D.genericRankRees_ofWeighted z f F σ uz hφ hm hx).ψ.toAlgebra
  unfold projectionRank
  rw [← h1, finiteAlgebraRank_genericRank_eq_finrank, finiteAlgebraRank_genericRank_eq_finrank]
  exact (Algebra.finrank_eq_of_equiv_equiv (D.genericRankRees_renameEquiv z σ) (RingEquiv.refl _)
    (RingHom.ext fun _ => rfl)).symm

end GenericData

end Descent

end LargeCharacteristic

end
