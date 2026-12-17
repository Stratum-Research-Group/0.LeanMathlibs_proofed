import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.ResolutionByBlowupDefs
open MvPolynomial
universe u
namespace Desingularization.LogResolution.JacobianResolution.IntermediateLocalization

section
variable {R : Type u} [CommRing R]

theorem Derivation.apply_one (d : IntDerivation R) : d.1 1 = 0 := by
  have := d.2 1 1
  rw [one_mul, one_mul] at this
  exact (add_eq_left.1 this.symm)

noncomputable def toTrivSqZeroExt {S : Type u} [CommRing S] (f : R →+* S) (d : IntDerivation R) : R →+* TrivSqZeroExt S S where
  toFun r := TrivSqZeroExt.inl (f r) + TrivSqZeroExt.inr (f (d.1 r))
  map_one' := by ext <;> simp [Derivation.apply_one]
  map_mul' a b := by ext <;> simp [d.2, mul_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

def zeroDerivation : IntDerivation R := ⟨0, by simp⟩

variable {σ : Type}
noncomputable def mvPolynomialExtensionHom (d : IntDerivation R) (x : σ → MvPolynomial σ R) :
    MvPolynomial σ R →+* TrivSqZeroExt (MvPolynomial σ R) (MvPolynomial σ R) :=
  eval₂Hom (toTrivSqZeroExt C d) fun k => TrivSqZeroExt.inl (X k) + TrivSqZeroExt.inr (x k)

theorem mvPolynomialExtensionHom_fst (d : IntDerivation R) (x : σ → MvPolynomial σ R) (G : MvPolynomial σ R) : (mvPolynomialExtensionHom d x G).fst = G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialExtensionHom, toTrivSqZeroExt]
  | add f g hf hg => simp [hf, hg]
  | mul_X f k hf => rw [map_mul, TrivSqZeroExt.fst_mul, hf]; simp [mvPolynomialExtensionHom]

noncomputable def mvPolynomialExtension (d : IntDerivation R) (x : σ → MvPolynomial σ R) : IntDerivation (MvPolynomial σ R) :=
  ⟨{ toFun := fun G => (mvPolynomialExtensionHom d x G).snd, map_zero' := by simp, map_add' := by simp }, fun a b => by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, mvPolynomialExtensionHom_fst]
    simp [mul_comm]⟩

theorem mvPolynomialExtension_C (d : IntDerivation R) (x : σ → MvPolynomial σ R) (r : R) : (mvPolynomialExtension d x).1 (C r) = C (d.1 r) := by
  simp [mvPolynomialExtension, mvPolynomialExtensionHom, toTrivSqZeroExt]
theorem mvPolynomialExtension_X (d : IntDerivation R) (x : σ → MvPolynomial σ R) (k : σ) : (mvPolynomialExtension d x).1 (X k) = x k := by
  simp [mvPolynomialExtension, mvPolynomialExtensionHom]

def Derivation.mapRingEquiv {S : Type u} [CommRing S] (e : R ≃+* S) (d : IntDerivation R) : IntDerivation S :=
  ⟨(e : R →+* S).toAddMonoidHom.comp (d.1.comp (e.symm : S →+* R).toAddMonoidHom), fun a b => by simp [d.2]⟩

theorem jacobianDet_mapRingEquiv {S : Type u} [CommRing S] (e : R ≃+* S) {l : ℕ} (D : Fin l → IntDerivation R) (F : Fin l → R) :
    jacobianDet (fun j => Derivation.mapRingEquiv e (D j)) (fun i => e (F i)) = e (jacobianDet D F) := by
  unfold jacobianDet
  rw [show (e : R → S) = (e : R →+* S) from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp [Derivation.mapRingEquiv]

theorem jacobianDet_append {l r : ℕ} (D : Fin l → IntDerivation R) (F : Fin l → R) (c y : Fin r → R) :
    jacobianDet (Fin.append (fun j => mvPolynomialExtension (D j) (0 : Fin r → MvPolynomial (Fin r) R)) fun k => mvPolynomialExtension zeroDerivation (Pi.single k 1))
      (Fin.append (fun i => C (F i)) fun k => C (c k) * X k - C (y k)) = C (jacobianDet D F * ∏ k, c k) := by
  classical
  unfold jacobianDet
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have : (Matrix.of fun i j => ((Fin.append (fun j => mvPolynomialExtension (D j) (0 : Fin r → MvPolynomial (Fin r) R))
      (fun k => mvPolynomialExtension zeroDerivation (Pi.single k 1)) : Fin (l + r) → _) j).1
      ((Fin.append (fun i => C (F i)) (fun k => C (c k) * X k - C (y k)) : Fin (l + r) → _) i)).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks ((Matrix.of fun i j => (D j).1 (F i)).map C) 0
        (Matrix.of fun i j => (mvPolynomialExtension (D j) (0 : Fin r → MvPolynomial (Fin r) R)).1 (C (c i) * X i - C (y i)))
        (Matrix.diagonal fun k => C (c k)) := by
    ext1 i j
    rcases i with i | i <;> rcases j with j | j
    · simp [mvPolynomialExtension_C]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.of_apply,
        Fin.append_right, Fin.append_left, Matrix.fromBlocks_apply₁₂, mvPolynomialExtension_C]
      simp [zeroDerivation]
    · simp
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.of_apply, Fin.append_right,
        Matrix.fromBlocks_apply₂₂, map_sub, (mvPolynomialExtension zeroDerivation _).2, mvPolynomialExtension_C, mvPolynomialExtension_X, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp [zeroDerivation]
      · simp [zeroDerivation, h]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, map_mul, map_prod, RingHom.map_det]
  rfl
end

noncomputable def mvPolynomialPolynomialRingEquiv (κ : Type u) [Field κ] (m N r : ℕ) : MvPolynomial (Fin r) (PolynomialRingOverPowerSeries κ m N) ≃+* PolynomialRingOverPowerSeries κ m (r + N) :=
  ((sumAlgEquiv (PowerSeriesRing κ m) (Fin r) (Fin N)).symm.trans (renameEquiv (PowerSeriesRing κ m) finSumFinEquiv)).toRingEquiv

theorem mvPolynomialPolynomialRingEquiv_C_parameter (κ : Type u) [Field κ] (m N r : ℕ) (i : Fin m) : mvPolynomialPolynomialRingEquiv κ m N r (C (parameter κ N i)) = parameter κ (r + N) i := by
  have := ((sumAlgEquiv (PowerSeriesRing κ m) (Fin r) (Fin N)).symm.trans (renameEquiv (PowerSeriesRing κ m) finSumFinEquiv)).commutes
    (MvPowerSeries.X i)
  exact this

end Desingularization.LogResolution.JacobianResolution.IntermediateLocalization
