import Foliation.AllRanks.Global.Stages.PresentationsZigzag

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

section perm

variable {A B : Type v} [CommRing A] [CommRing B] [Algebra A B] {ρ : ℕ}
  {δ : Fin ρ → IntDerivation A} {cT : Fin ρ → Fin ρ → Fin ρ → A}
  {T : Type u} [CommRing T]

def derivationBasisPerm (ρ : ℕ) {m : ℕ} (e : Fin m ≃ Fin m) : Equiv.Perm (Fin (ρ + m)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin ρ)) e)).trans finSumFinEquiv

@[simp] theorem derivationBasisPerm_castAdd {m : ℕ} (e : Fin m ≃ Fin m) (a : Fin ρ) :
    derivationBasisPerm ρ e (Fin.castAdd m a) = Fin.castAdd m a := by
  simp [derivationBasisPerm]

@[simp] theorem derivationBasisPerm_natAdd {m : ℕ} (e : Fin m ≃ Fin m) (j : Fin m) :
    derivationBasisPerm ρ e (Fin.natAdd ρ j) = Fin.natAdd ρ (e j) := by
  simp [derivationBasisPerm]

theorem p0_perm {m : ℕ} (b : Fin m → B) (e : Fin m ≃ Fin m) :
    presentationKer (A := A) (b ∘ e) = (presentationKer (A := A) b).map (rename e.symm) := by
  apply le_antisymm
  · intro f hf
    have hf' : MvPolynomial.aeval (b ∘ e) f = 0 := hf
    have h1 : rename e.symm (rename e f) = f := by
      rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
    rw [← h1]
    apply Ideal.mem_map_of_mem
    show MvPolynomial.aeval b (rename e f) = 0
    rw [aeval_rename]; exact hf'
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hx' : MvPolynomial.aeval b x = 0 := hx
    show MvPolynomial.aeval (b ∘ e) (rename e.symm x) = 0
    rw [aeval_rename]
    have : (b ∘ e) ∘ e.symm = b := by funext i; simp
    rw [this]; exact hx'

theorem isBaseChangeMove_presentationPointedDatum_perm {m : ℕ} {D D' : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A)}
    (hD : IsPresentationAction δ D) (hD' : IsPresentationAction δ D') (b : Fin m → B) (e : Fin m ≃ Fin m)
    (τ : B →+* T) : IsBaseChangeMove (presentationPointedDatum cT D b τ) (presentationPointedDatum cT D' (b ∘ e) τ) := by
  refine ⟨(rename e.symm).toRingHom, rfl, (1 : Matrix (Fin (ρ + m)) (Fin (ρ + m)) _).submatrix (derivationBasisPerm ρ e) id,
    ?_, ?_, p0_perm b e, ?_, rfl⟩
  · have hdet : IsUnit ((1 : Matrix (Fin (ρ + m)) (Fin (ρ + m)) (MvPolynomial (Fin m) A)).submatrix
        (derivationBasisPerm ρ e) id).det := by
      rw [Matrix.det_permute, Matrix.det_one, mul_one]
      exact IsUnit.map (Int.castRingHom _) (Units.isUnit _)
    exact hdet
  · intro i f
    simp only [Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Fin.cast_eq_self]
    show D' i (rename e.symm f) = rename e.symm (D (derivationBasisPerm ρ e i) f)
    induction i using Fin.addCases with
    | left a =>
      rw [derivationBasisPerm_castAdd]
      have := derivation_mvPolynomial_ext_along (rename e.symm).toRingHom (D' (Fin.castAdd m a)) (D (Fin.castAdd m a)) ?_ ?_ f
      · simpa using this
      · intro x; simp [hD.1, hD'.1]
      · intro j; simp [hD.2.1, hD'.2.1]
    | right j =>
      rw [derivationBasisPerm_natAdd]
      have := derivation_mvPolynomial_ext_along (rename e.symm).toRingHom (D' (Fin.natAdd ρ j)) (D (Fin.natAdd ρ (e j))) ?_ ?_ f
      · simpa using this
      · intro x; simp [hD.2.2.1, hD'.2.2.1]
      · intro k
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, hD.2.2.2, hD'.2.2.2]
        by_cases hk : e j = k
        · subst hk; simp
        · have hk' : j ≠ e.symm k := fun h => hk (by rw [h]; simp)
          simp [hk, hk']
  · apply RingHom.ext
    intro (f : MvPolynomial (Fin m) A)
    show τ (MvPolynomial.aeval (b ∘ e) (rename e.symm f)) = τ (MvPolynomial.aeval b f)
    rw [aeval_rename]
    have : (b ∘ e) ∘ e.symm = b := by funext i; simp
    rw [this]

theorem isBaseChangeMove_presentationPointedDatum_equiv {m m' : ℕ} {D : Fin (ρ + m) → IntDerivation (MvPolynomial (Fin m) A)}
    {D' : Fin (ρ + m') → IntDerivation (MvPolynomial (Fin m') A)}
    (hD : IsPresentationAction δ D) (hD' : IsPresentationAction δ D') (b : Fin m → B) (e : Fin m' ≃ Fin m)
    (τ : B →+* T) : IsBaseChangeMove (presentationPointedDatum cT D b τ) (presentationPointedDatum cT D' (b ∘ e) τ) := by
  obtain rfl : m' = m := by simpa using Fintype.card_congr e
  exact isBaseChangeMove_presentationPointedDatum_perm hD hD' b e τ

theorem isLogDerivationPair_comp_equiv {pi : Ideal A} {m m' : ℕ} {b : Fin m → B} (hP : IsLogDerivationPair δ cT pi b) (e : Fin m' ≃ Fin m) :
    IsLogDerivationPair δ cT pi (b ∘ e) :=
  { hP with
    adjoin_eq_top := by
      rw [eq_top_iff, ← hP.adjoin_eq_top]
      apply Algebra.adjoin_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨e.symm j, by simp⟩ }

end perm

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

theorem presentationsZigzagConnected_holds : PresentationsZigzagConnected.{v} := by
  intro A B _ _ _ ρ n n' δ cT pi b b' hP hP' D0 D0' hD hD' y _
  have e1 : D0 = canonicalPresentationAction δ := isPresentationAction_unique hD (isPresentationAction_canonicalPresentationAction δ)
  have e2 : D0' = canonicalPresentationAction δ := isPresentationAction_unique hD' (isPresentationAction_canonicalPresentationAction δ)
  subst e1 e2
  have Z1 := zigzag_presentationPointedDatum_append hP (algebraMap B (Localization.AtPrime y)) n' b'
  have Z2 := zigzag_presentationPointedDatum_append hP' (algebraMap B (Localization.AtPrime y)) n b
  have hfun : Fin.append b' b = Fin.append b b' ∘ finAddFlip := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  have hm := isBaseChangeMove_presentationPointedDatum_equiv (cT := cT) (isPresentationAction_canonicalPresentationAction (n := n + n') δ) (isPresentationAction_canonicalPresentationAction (n := n' + n) δ)
    (Fin.append b b') finAddFlip (algebraMap B (Localization.AtPrime y))
  rw [← hfun] at hm
  have Z3 := zigzag_of_isMove (presentationPointedDatum_ok (isLogDerivationPair_append hP b') (isPresentationAction_canonicalPresentationAction δ) _)
    (presentationPointedDatum_ok (isLogDerivationPair_append hP' b) (isPresentationAction_canonicalPresentationAction δ) _) (Or.inl hm)
  exact zigzag_trans Z1 (zigzag_trans Z3 (zigzag_symm Z2))

end Foliation.AllRanks.Global.Stages

end
