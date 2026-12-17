import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.RelativeDerivation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [Field P] {n : ℕ}

theorem subst_injective {u : Fin n → MvPowerSeries (Fin n) P} (hu0 : ∀ m, constantCoeff (u m) = 0)
    (hdet : (linearMap u).det ≠ 0) {S : MvPowerSeries (Fin n) P} (hS : subst u S = 0) : S = 0 := by
  obtain ⟨G, hG0, -, hGu, -⟩ := inv_eq u (linearMap u) (linearMap u)⁻¹ hu0 (fun m l => rfl)
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet))
  have key := subst_comp_subst_apply (hasSubst_zero hu0) (hasSubst_zero hG0) S
  have hX : (fun s => subst G (u s)) = fun s => (X s : MvPowerSeries (Fin n) P) := funext hGu
  rw [hX, subst_self, hS, ← substAlgHom_apply (hasSubst_zero hG0), map_zero] at key
  exact key.symm

theorem algebraicIndependent_of_linearIndependent {B : IntermediateField k L} (Φ : L →+* MvPowerSeries (Fin n) P)
    (hcst : ∀ b ∈ B, Φ b = C (constantCoeff (Φ b))) (x : Fin n → L)
    (hlin : (linearMap fun b => Φ (x b)).det ≠ 0) : AlgebraicIndependent B x := by
  classical
  set ηB : B →+* P := ((constantCoeff).comp Φ).comp (algebraMap B L) with hηB
  set c : Fin n → P := fun b => constantCoeff (Φ (x b)) with hc
  set u : Fin n → MvPowerSeries (Fin n) P := fun b => Φ (x b) - C (c b) with hu
  have hu0 : ∀ b, constantCoeff (u b) = 0 := fun b => by simp [hu, hc]
  have hlu : linearMap u = linearMap fun b => Φ (x b) := by
    ext l m; simp only [linearMap, Matrix.of_apply, hu, map_sub, coeff_C]
    rw [if_neg, sub_zero]; intro h; have := congrArg (fun J => J m) h; simp at this
  rw [algebraicIndependent_iff]
  intro Q hQ
  have h1 : Φ (MvPolynomial.aeval x Q) = MvPolynomial.aeval (fun b => Φ (x b)) (Q.map ηB) := by
    have hcomp : Φ.comp (algebraMap B L) = (algebraMap P (MvPowerSeries (Fin n) P)).comp ηB := by
      ext1 b
      simp only [RingHom.comp_apply, hηB]
      show Φ (b : L) = algebraMap P (MvPowerSeries (Fin n) P) (constantCoeff (Φ (b : L)))
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact hcst _ b.2
    rw [MvPolynomial.map_aeval, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def,
      MvPolynomial.eval₂_map, hcomp]
  rw [hQ, map_zero] at h1
  set R := Q.map ηB with hR
  set S := MvPolynomial.bind₁ (fun b => MvPolynomial.C (c b) + MvPolynomial.X b) R with hS
  have h2 : MvPolynomial.aeval u S = 0 := by
    rw [hS, MvPolynomial.aeval_bind₁]
    have : (fun i => MvPolynomial.aeval u (MvPolynomial.C (c i) + MvPolynomial.X i)) =
        fun b => Φ (x b) := by
      funext b
      simp only [map_add, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hu,
        MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [this]; exact h1.symm
  have h3 : (S : MvPowerSeries (Fin n) P) = 0 := by
    apply subst_injective hu0 (by rw [hlu]; exact hlin)
    rw [subst_coe]; exact h2
  have h4 : S = 0 := MvPolynomial.coe_injective (R := P) (σ := Fin n) (by rw [h3]; rfl)
  have h5 : R = 0 := by
    have : MvPolynomial.bind₁ (fun b => MvPolynomial.X b - MvPolynomial.C (c b)) S = R := by
      rw [hS, MvPolynomial.bind₁_bind₁]
      have hX : (fun i => MvPolynomial.bind₁ (fun b => MvPolynomial.X b - MvPolynomial.C (c b))
          (MvPolynomial.C (c i) + MvPolynomial.X i)) =
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) P) := by
        funext b; simp [MvPolynomial.bind₁_X_right]
      rw [hX, MvPolynomial.bind₁_X_left]; rfl
    rw [← this, h4, map_zero]
  exact MvPolynomial.map_injective ηB ηB.injective (by rw [← hR, h5, map_zero])

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation
