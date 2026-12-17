import Desingularization.KummerCovers.ToricChart

open Polynomial

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem isUnit_root_kummerCover {A : Type u} [CommRing A] {d : ℕ} (hd0 : 0 < d) (u : Aˣ) :
    IsUnit (AdjoinRoot.root (X ^ d - C (u : A))) := by
  have h : AdjoinRoot.root (X ^ d - C (u : A)) ^ d = AdjoinRoot.of _ (u : A) := by
    have := AdjoinRoot.eval₂_root (X ^ d - C (u : A))
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have hu : IsUnit (AdjoinRoot.root (X ^ d - C (u : A)) ^ d) := h ▸ (u.isUnit.map _)
  exact (isUnit_pow_iff hd0.ne').1 hu

theorem etale_kummerCover {A : Type u} [CommRing A] {d : ℕ} (hd0 : 0 < d) (hd : IsUnit (d : A)) (u : Aˣ) :
    Algebra.Etale A (KummerCover d u) := by
  let f : A[X] := X ^ d - C (u : A)
  have hf : f.Monic := monic_X_pow_sub_C _ hd0.ne'
  have hcond : ∃ p₁ p₂ n, derivative f * p₁ + f * p₂ = (X : A[X]) ^ n := by
    refine ⟨C ((hd.unit⁻¹ : Aˣ) : A) * X, 0, d, ?_⟩
    simp only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero, mul_zero, add_zero]
    have : (C (d : A) : A[X]) * C ((hd.unit⁻¹ : Aˣ) : A) = 1 := by
      rw [← C_mul, IsUnit.mul_val_inv, C_1]
    calc C (d : A) * X ^ (d - 1) * (C ((hd.unit⁻¹ : Aˣ) : A) * X)
        = (C (d : A) * C ((hd.unit⁻¹ : Aˣ) : A)) * (X ^ (d - 1) * X) := by ring
      _ = X ^ d := by rw [this, one_mul, ← pow_succ, Nat.sub_add_cancel hd0]
  let P : StandardEtalePair A := ⟨f, hf, X, hcond⟩
  have hX : IsUnit (AdjoinRoot.mk P.f P.g) := by
    show IsUnit (AdjoinRoot.mk f X)
    rw [AdjoinRoot.mk_X]; exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isUnit_root_kummerCover hd0 u
  have : IsLocalization.Away (AdjoinRoot.mk P.f P.g) (AdjoinRoot f) :=
    IsLocalization.away_of_isUnit_of_bijective _ hX Function.bijective_id
  let e₂ : Localization.Away (AdjoinRoot.mk P.f P.g) ≃ₐ[A] AdjoinRoot f :=
    (IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g))
      (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot f)).restrictScalars A
  have : Algebra.IsStandardEtale A (AdjoinRoot f) := .of_equiv (P.equivAwayAdjoinRoot.trans e₂)
  infer_instance

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
