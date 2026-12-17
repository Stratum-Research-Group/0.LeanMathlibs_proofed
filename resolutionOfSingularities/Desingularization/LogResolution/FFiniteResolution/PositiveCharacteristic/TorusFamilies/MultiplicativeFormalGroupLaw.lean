import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorusPresentationUniqueness
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {K : Type u} [Field K]

noncomputable def multiplicativeFormalGroupLaw (N : ℕ) : Fin N → MvPowerSeries (Fin N ⊕ Fin N) K :=
  fun i => X (Sum.inl i) + X (Sum.inr i) + C 1 * X (Sum.inl i) * X (Sum.inr i)

lemma hasSubst_multiplicativeFormalGroupLaw (N : ℕ) : HasSubst (multiplicativeFormalGroupLaw (K := K) N) :=
  ⟨fun i => by simp [multiplicativeFormalGroupLaw], fun _ => Set.toFinite _⟩

lemma subst_multiplicativeFormalGroupLaw_prodOneAddXPow {N : ℕ} (m : Fin N → ℕ) :
    substAlgHom (hasSubst_multiplicativeFormalGroupLaw (K := K) N) (prodOneAddXPow K m) =
      rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N) (prodOneAddXPow K m) *
        rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (prodOneAddXPow K m) := by
  simp only [prodOneAddXPow, map_prod, map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [map_add, map_add, map_add, map_one, map_one, map_one, substAlgHom_X,
    rename_X, rename_X]
  simp only [multiplicativeFormalGroupLaw, map_one, Function.Embedding.inl_apply, Function.Embedding.inr_apply]
  ring

lemma subst_multiplicativeFormalGroupLaw_character {N : ℕ} (L : Fin N → ℤ) :
    substAlgHom (hasSubst_multiplicativeFormalGroupLaw (K := K) N) (character K L) =
      rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N) (character K L) *
        rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (character K L) := by
  set S := substAlgHom (R := K) (hasSubst_multiplicativeFormalGroupLaw (K := K) N)
  have e := character_mul_prodOneAddXPow K L
  have e1 := congrArg S e
  rw [map_mul, subst_multiplicativeFormalGroupLaw_prodOneAddXPow, subst_multiplicativeFormalGroupLaw_prodOneAddXPow, ← e, map_mul, map_mul] at e1
  have hu : IsUnit (rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N)
      (prodOneAddXPow K fun i => (-L i).toNat) *
      rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (prodOneAddXPow K fun i => (-L i).toNat)) :=
    ((isUnit_prodOneAddXPow K _).map _).mul ((isUnit_prodOneAddXPow K _).map _)
  refine hu.mul_right_cancel ?_
  rw [e1]; ring

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma compExpansion_of_expansion_eq_character {N : ℕ} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K) (L : Fin N → ℤ) (f : K)
    (hf : τ f = C f * character K L) :
    compExpansion τ τ f = C f * (rename (Function.Embedding.inl : Fin N ↪ Fin N ⊕ Fin N) (character K L) *
      rename (Function.Embedding.inr : Fin N ↪ Fin N ⊕ Fin N) (character K L)) := by
  ext d
  rw [coeff_C_mul, coeff_rename_inl_mul_rename_inr]
  change coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
    (τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ f))) = _
  rw [hf, coeff_C_mul, coeff_character, map_mul, map_intCast, hf, ← map_intCast (C (σ := Fin N) (R := K)),
    coeff_mul_C, coeff_C_mul, coeff_character]
  ring

theorem isGroupLaw_of_isTorusPresentation (hA : PowerSeriesMapProperties k) {j : ℕ} {G : TorusGrading k K j} {p : LocalPresentation k K} (hp : IsTorusPresentation G p) :
    p.IsGroupLaw := by
  obtain ⟨hN, hτ⟩ := expansion_eq_of_isTorusPresentation hp
  obtain ⟨hT, hε, -, -⟩ := hp
  obtain ⟨D, hD⟩ := hA.exists_powerSeriesHom_compose p.τ p.τ
  have ha := hasSubst_multiplicativeFormalGroupLaw (K := K) p.N
  have hlaw : (fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K)) =
      multiplicativeFormalGroupLaw p.N := by
    funext i; simp [hε i, hT, multiplicativeFormalGroupLaw]
  have hC : ∀ c : K, substAlgHom ha (C c) = C c := fun c => (substAlgHom ha).commutes c
  have hE : D = ((substAlgHom (R := K) ha).restrictScalars (⊥ : Subfield k)).comp p.τ :=
    algHom_ext_primeField_of_eqOn_component G _ _ (fun l f hf => by
      rw [hD, compExpansion_of_expansion_eq_character p.τ _ f (hτ l f hf), AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        hτ l f hf, map_mul, hC, subst_multiplicativeFormalGroupLaw_character])
  intro f
  rw [hlaw, ← hD, hE, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TorusPresentationProperties
