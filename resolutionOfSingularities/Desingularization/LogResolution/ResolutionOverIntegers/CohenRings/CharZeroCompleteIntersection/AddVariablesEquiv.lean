import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianDerivations

section
variable {R : Type u} [CommRing R]

def Derivation.mapRingEquiv {S : Type u} [CommRing S] (e : R ≃+* S) (d : IntDerivation R) : IntDerivation S :=
  ⟨(e : R →+* S).toAddMonoidHom.comp (d.1.comp (e.symm : S →+* R).toAddMonoidHom), fun a b => by simp [d.2]⟩

theorem jacobianDet_map_ringEquiv {S : Type u} [CommRing S] (e : R ≃+* S) {l : ℕ} (D : Fin l → IntDerivation R) (D' : Fin l → IntDerivation S)
    (hD : ∀ j x, (D' j).1 (e x) = e ((D j).1 x)) (F : Fin l → R) :
    jacobianDet D' (fun i => e (F i)) = e (jacobianDet D F) := by
  unfold jacobianDet
  rw [show (e : R → S) = (e : R →+* S) from rfl, RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, RingEquiv.coe_toRingHom]
  exact hD j (F i)

theorem intDerivation_mvPolynomial_apply_eq_of_eq {σ : Type} (d₁ d₂ : IntDerivation (MvPolynomial σ R)) (hC : ∀ a, d₁.1 (C a) = d₂.1 (C a))
    (hX : ∀ k, d₁.1 (X k) = d₂.1 (X k)) (G : MvPolynomial σ R) : d₁.1 G = d₂.1 G := by
  induction G using MvPolynomial.induction_on with
  | C a => exact hC a
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f k hf => rw [d₁.2, d₂.2, hf, hX]

theorem jacobianDet_append {l r : ℕ} (D : Fin l → IntDerivation R) (F : Fin l → R) (c y : Fin r → R) :
    jacobianDet (Fin.append (fun j => extendDerMvPolynomial (D j) (0 : Fin r → MvPolynomial (Fin r) R)) fun k => extendDerMvPolynomial zeroDer (Pi.single k 1))
      (Fin.append (fun i => C (F i)) fun k => C (c k) * X k - C (y k)) = C (jacobianDet D F * ∏ k, c k) := by
  classical
  unfold jacobianDet
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv]
  have : (Matrix.of fun i j => ((Fin.append (fun j => extendDerMvPolynomial (D j) (0 : Fin r → MvPolynomial (Fin r) R))
      (fun k => extendDerMvPolynomial zeroDer (Pi.single k 1)) : Fin (l + r) → _) j).1
      ((Fin.append (fun i => C (F i)) (fun k => C (c k) * X k - C (y k)) : Fin (l + r) → _) i)).submatrix
      finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks ((Matrix.of fun i j => (D j).1 (F i)).map C) 0
        (Matrix.of fun i j => (extendDerMvPolynomial (D j) (0 : Fin r → MvPolynomial (Fin r) R)).1 (C (c i) * X i - C (y i)))
        (Matrix.diagonal fun k => C (c k)) := by
    ext1 i j
    rcases i with i | i <;> rcases j with j | j
    · simp [extendDerMvPolynomial_C]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Matrix.of_apply,
        Fin.append_right, Fin.append_left, Matrix.fromBlocks_apply₁₂, extendDerMvPolynomial_C]
      simp [zeroDer]
    · simp
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.of_apply, Fin.append_right,
        Matrix.fromBlocks_apply₂₂, map_sub, (extendDerMvPolynomial zeroDer _).2, extendDerMvPolynomial_C, extendDerMvPolynomial_X, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp [zeroDer]
      · simp [zeroDer, h]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, map_mul, map_prod, RingHom.map_det]
  rfl
end

noncomputable def mvPolynomialEquivAddVars (κ : Type u) [Field κ] (m N r : ℕ) : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N) ≃+* MvPolynomialOverPowerSeries κ m (r + N) :=
  ((sumAlgEquiv (FormalPowerSeriesRing κ m) (Fin r) (Fin N)).symm.trans (renameEquiv (FormalPowerSeriesRing κ m) finSumFinEquiv)).toRingEquiv

theorem mvPolynomialEquivAddVars_C_tVarOverPowerSeries (κ : Type u) [Field κ] (m N r : ℕ) (i : Fin m) : mvPolynomialEquivAddVars κ m N r (C (tVarOverPowerSeries κ N i)) = tVarOverPowerSeries κ (r + N) i := by
  have := ((sumAlgEquiv (FormalPowerSeriesRing κ m) (Fin r) (Fin N)).symm.trans (renameEquiv (FormalPowerSeriesRing κ m) finSumFinEquiv)).commutes
    (MvPowerSeries.X i)
  exact this

theorem mvPolynomialEquivAddVars_C_C (κ : Type u) [Field κ] (m N r : ℕ) (a : FormalPowerSeriesRing κ m) : mvPolynomialEquivAddVars κ m N r (C (C a)) = C a := by
  have := ((sumAlgEquiv (FormalPowerSeriesRing κ m) (Fin r) (Fin N)).symm.trans (renameEquiv (FormalPowerSeriesRing κ m) finSumFinEquiv)).commutes a
  exact this

theorem mvPolynomialEquivAddVars_X (κ : Type u) [Field κ] (m N r : ℕ) (k : Fin r) : mvPolynomialEquivAddVars κ m N r (X k) = X (Fin.castAdd N k) := by
  show renameEquiv (FormalPowerSeriesRing κ m) finSumFinEquiv ((sumAlgEquiv (FormalPowerSeriesRing κ m) (Fin r) (Fin N)).symm (X k)) = _
  rw [sumAlgEquiv_symm_X, renameEquiv_apply, rename_X, finSumFinEquiv_apply_left]

theorem mvPolynomialEquivAddVars_C_X (κ : Type u) [Field κ] (m N r : ℕ) (j : Fin N) : mvPolynomialEquivAddVars κ m N r (C (X j)) = X (Fin.natAdd r j) := by
  show renameEquiv (FormalPowerSeriesRing κ m) finSumFinEquiv ((sumAlgEquiv (FormalPowerSeriesRing κ m) (Fin r) (Fin N)).symm (C (X j))) = _
  rw [sumAlgEquiv_symm_C_X, renameEquiv_apply, rename_X, finSumFinEquiv_apply_right]

theorem zeroDer_apply {R : Type u} [CommRing R] (x : R) : (zeroDer : IntDerivation R).1 x = 0 := rfl

theorem castAdd_ne_natAdd {r N : ℕ} (k : Fin r) (j : Fin N) : Fin.castAdd N k ≠ Fin.natAdd r j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem der_mapRingEquiv_apply {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (d : IntDerivation R) (x : R) :
    (Derivation.mapRingEquiv e d).1 (e x) = e (d.1 x) := by
  simp [Derivation.mapRingEquiv]

theorem pderivOverPowerSeries_natAdd_mvPolynomialEquivAddVars (κ : Type u) [Field κ] (m N r : ℕ) (j : Fin m ⊕ Fin N) (G : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) :
    (pderivOverPowerSeries κ m (r + N) (Sum.map id (Fin.natAdd r) j)).1 (mvPolynomialEquivAddVars κ m N r G) =
      mvPolynomialEquivAddVars κ m N r ((extendDerMvPolynomial (pderivOverPowerSeries κ m N j) 0).1 G) := by
  rw [← der_mapRingEquiv_apply]
  refine intDerivation_mvPolynomial_apply_eq_of_eq _ _ (fun a => ?_) (fun k => ?_) _
  · conv_rhs => rw [← mvPolynomialEquivAddVars_C_C κ m N r a]
    rw [der_mapRingEquiv_apply]
    rcases j with i | j
    · simp [pderivOverPowerSeries, extendDerMvPolynomial_C, mvPolynomialEquivAddVars_C_C]
    · simp [pderivOverPowerSeries, extendDerMvPolynomial_C, zeroDer_apply]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · conv_rhs => rw [← mvPolynomialEquivAddVars_X κ m N r k]
      rw [der_mapRingEquiv_apply]
      rcases j with i | j
      · simp [pderivOverPowerSeries, extendDerMvPolynomial_X]
      · simp [pderivOverPowerSeries, extendDerMvPolynomial_X, Pi.single_apply, castAdd_ne_natAdd]
    · conv_rhs => rw [← mvPolynomialEquivAddVars_C_X κ m N r k]
      rw [der_mapRingEquiv_apply]
      rcases j with i | j
      · simp [pderivOverPowerSeries, extendDerMvPolynomial_C, extendDerMvPolynomial_X]
      · by_cases h : k = j
        · subst h; simp [pderivOverPowerSeries, extendDerMvPolynomial_C, extendDerMvPolynomial_X]
        · have h' : Fin.natAdd r k ≠ Fin.natAdd r j := fun h2 => h ((Fin.natAdd_inj r).1 h2)
          simp [pderivOverPowerSeries, extendDerMvPolynomial_C, extendDerMvPolynomial_X, Pi.single_apply, h, h']

theorem pderivOverPowerSeries_castAdd_mvPolynomialEquivAddVars (κ : Type u) [Field κ] (m N r : ℕ) (k : Fin r) (G : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) :
    (pderivOverPowerSeries κ m (r + N) (Sum.inr (Fin.castAdd N k))).1 (mvPolynomialEquivAddVars κ m N r G) =
      mvPolynomialEquivAddVars κ m N r ((extendDerMvPolynomial zeroDer (Pi.single k 1)).1 G) := by
  rw [← der_mapRingEquiv_apply]
  refine intDerivation_mvPolynomial_apply_eq_of_eq _ _ (fun a => ?_) (fun k' => ?_) _
  · conv_rhs => rw [← mvPolynomialEquivAddVars_C_C κ m N r a]
    rw [der_mapRingEquiv_apply]
    simp [pderivOverPowerSeries, extendDerMvPolynomial_C, zeroDer_apply]
  · refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k'
    · conv_rhs => rw [← mvPolynomialEquivAddVars_X κ m N r k']
      rw [der_mapRingEquiv_apply]
      by_cases h : k' = k
      · subst h; simp [pderivOverPowerSeries, extendDerMvPolynomial_X]
      · have h' : Fin.castAdd N k' ≠ Fin.castAdd N k := fun h2 => h (Fin.ext (by simpa using congrArg Fin.val h2))
        simp [pderivOverPowerSeries, extendDerMvPolynomial_X, Pi.single_apply, h, h']
    · conv_rhs => rw [← mvPolynomialEquivAddVars_C_X κ m N r k']
      rw [der_mapRingEquiv_apply]
      simp [pderivOverPowerSeries, extendDerMvPolynomial_C, extendDerMvPolynomial_X, zeroDer_apply, Pi.single_apply, castAdd_ne_natAdd]

theorem resolvesBlowupsCenteredOnZeroLocus_quotient_of_ringEquiv (hCompleteIntersectionResolves : CompleteIntersectionResolvesCharZero.{u}) (hI : CenteredResolutionOfRingEquivAssociated.{u}) (κ : Type u) [Field κ] [CharZero κ]
    (m N : ℕ) {S : Type u} [CommRing S] (e : S ≃+* MvPolynomialOverPowerSeries κ m N) (t : Fin m → S)
    (ht : ∀ i, e (t i) = tVarOverPowerSeries κ N i) {l : ℕ} (F : Fin l → S) (D : Fin l → IntDerivation S) (s : Fin l → Fin m ⊕ Fin N)
    (hD : ∀ j x, (pderivOverPowerSeries κ m N (s j)).1 (e x) = e ((D j).1 x)) (π : S) (M : ℕ)
    (h1 : ∀ i, t i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (h2 : π ^ M ∈ Ideal.span {jacobianDet D F} ⊔ Ideal.span (Set.range F)) :
    ResolvesBlowupsCenteredOnZeroLocus (S ⧸ Ideal.span (Set.range F)) (Ideal.Quotient.mk _ π) := by
  have hm : (Ideal.span (Set.range F)).map (e : S →+* MvPolynomialOverPowerSeries κ m N) = Ideal.span (Set.range fun i => e (F i)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have hs : ∀ x z : S, z ∈ Ideal.span {x} ⊔ Ideal.span (Set.range F) →
      e z ∈ Ideal.span {e x} ⊔ Ideal.span (Set.range fun i => e (F i)) := fun x z hz => by
    have := Ideal.mem_map_of_mem (e : S →+* MvPolynomialOverPowerSeries κ m N) hz
    rwa [Ideal.map_sup, hm, Ideal.map_span, Set.image_singleton] at this
  have hj : jacobianDet (pderivOverPowerSeries κ m N ∘ s) (fun i => e (F i)) = e (jacobianDet D F) := jacobianDet_map_ringEquiv e D (pderivOverPowerSeries κ m N ∘ s) hD F
  have h := hCompleteIntersectionResolves κ m N l (fun i => e (F i)) s (e π) M
    (fun i => ht i ▸ hs π _ (h1 i)) (by rw [hj, ← map_pow]; exact hs _ _ h2)
  refine hI _ _ (Ideal.quotientEquiv _ _ e hm.symm).symm _ _ ?_ h
  rw [Ideal.quotientEquiv_symm_mk, RingEquiv.symm_apply_apply]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianDerivations
