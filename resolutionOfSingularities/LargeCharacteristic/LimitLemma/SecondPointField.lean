import LargeCharacteristic.LimitLemma.Projection

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

universe u

namespace SecondPointField

def Copy (K : Type u) : Type u := K

instance instFieldCopy (K : Type u) [h : Field K] : Field (Copy K) := h

instance instIsSepClosedCopy (K : Type u) [Field K] [h : IsSepClosed K] : IsSepClosed (Copy K) :=
  h

variable {p n : ℕ} {S₀ S : Setting.{u} p n}

theorem exists_ringEquiv (D : S₀.GenericChangeData S) (c : Matrix (Fin n) (Fin n) S₀.k)
    (hc : IsUnit c.det) :
    ∃ io : S.k ≃+* S.k, (∀ a, io (D.j a) = D.j a) ∧
      ∀ i l, io (D.gg i l) = (D.gg * c.map D.j) i l := by
  classical
  let _ : Algebra S₀.k S.k := D.j.toAlgebra
  have hj : ∀ a, algebraMap S₀.k S.k a = D.j a := fun _ => rfl
  let x : Fin n × Fin n → S.k := fun ij => D.gg ij.1 ij.2
  have hx : AlgebraicIndependent S₀.k x := D.gg_indep
  let ax : MvPolynomial (Fin n × Fin n) S₀.k →ₐ[S₀.k] S.k := MvPolynomial.aeval x
  have hax : Function.Injective ax := hx
  let ψx : FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) →+* S.k := IsFractionRing.lift hax
  have hψx : ∀ q, ψx (algebraMap _ (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) q) = ax q :=
    fun q => IsFractionRing.lift_algebraMap hax q
  let sub : Matrix (Fin n) (Fin n) S₀.k →
      (MvPolynomial (Fin n × Fin n) S₀.k →ₐ[S₀.k] MvPolynomial (Fin n × Fin n) S₀.k) :=
    fun m => MvPolynomial.aeval fun il =>
      ∑ r, MvPolynomial.X (il.1, r) * MvPolynomial.C (m r il.2)
  have hsubX : ∀ m il, sub m (MvPolynomial.X il) =
      ∑ r, MvPolynomial.X (il.1, r) * MvPolynomial.C (m r il.2) := fun m il => by
    simp [sub]
  have hsub : ∀ m m', (sub m).comp (sub m') = sub (m * m') := by
    intro m m'
    apply MvPolynomial.algHom_ext
    intro il
    rw [AlgHom.comp_apply, hsubX, hsubX, map_sum]
    simp only [map_mul, MvPolynomial.algHom_C, hsubX, Matrix.mul_apply, map_sum,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [MvPolynomial.algebraMap_eq]
    ring
  have hsub1 : sub 1 = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro il
    rw [hsubX, AlgHom.id_apply]
    simp [Matrix.one_apply]
  let Λ : MvPolynomial (Fin n × Fin n) S₀.k ≃ₐ[S₀.k] MvPolynomial (Fin n × Fin n) S₀.k :=
    AlgEquiv.ofAlgHom (sub c) (sub c⁻¹)
      (by rw [hsub, Matrix.mul_nonsing_inv _ hc, hsub1])
      (by rw [hsub, Matrix.nonsing_inv_mul _ hc, hsub1])
  let θ : FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) ≃+*
      FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) :=
    IsFractionRing.ringEquivOfRingEquiv (Λ : MvPolynomial (Fin n × Fin n) S₀.k ≃+*
      MvPolynomial (Fin n × Fin n) S₀.k)
  have hθ : ∀ q, θ (algebraMap _ (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) q) =
      algebraMap _ _ (Λ q) := fun q =>
    IsFractionRing.ringEquivOfRingEquiv_algebraMap _ q
  let ψy : FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) →+* S.k := ψx.comp θ.toRingHom

  have hpoly : ∀ q, ax q ∈ Subfield.closure (Set.range D.j ∪ Set.range x) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a =>
        rw [MvPolynomial.aeval_C, hj]
        exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    | add q1 q2 h1 h2 =>
        rw [map_add]
        exact add_mem h1 h2
    | mul_X q ij h =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact mul_mem h (Subfield.subset_closure (Or.inr ⟨ij, rfl⟩))
  have hrange : ψx.fieldRange = Subfield.closure (Set.range D.j ∪ Set.range x) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective
        (A := MvPolynomial (Fin n × Fin n) S₀.k) f
      rw [map_div₀, hψx, hψx]
      exact div_mem (hpoly a) (hpoly b)
    · rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨ij, rfl⟩)
      · exact ⟨algebraMap _ _ (MvPolynomial.C a), by rw [hψx, MvPolynomial.aeval_C, hj]⟩
      · exact ⟨algebraMap _ _ (MvPolynomial.X ij), by rw [hψx, MvPolynomial.aeval_X]⟩
  have hsep0 : Algebra.IsSeparable (Subfield.closure (Set.range D.j ∪ Set.range x)) S.k :=
    ⟨D.isSeparable⟩
  let alg1 : Algebra (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) S.k := ψx.toAlgebra
  let e₁ : Subfield.closure (Set.range D.j ∪ Set.range x) ≃+*
      FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) :=
    ((ψx.rangeRestrictFieldEquiv).trans (RingEquiv.subfieldCongr hrange)).symm
  have hsep1 : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) S.k := by
    refine Algebra.IsSeparable.of_equiv_equiv e₁ (RingEquiv.refl S.k) ?_
    ext f
    show ψx (e₁ f) = f
    simp only [e₁, RingEquiv.symm_trans_apply]
    rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
    rfl
  have hcl1 : IsSepClosure (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) S.k :=
    ⟨inferInstance, hsep1⟩
  let alg2 : Algebra (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) (Copy S.k) :=
    (ψy : FractionRing (MvPolynomial (Fin n × Fin n) S₀.k) →+* Copy S.k).toAlgebra
  have hsep2 : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) (Copy S.k) := by
    refine Algebra.IsSeparable.of_equiv_equiv θ.symm (RingEquiv.refl S.k : S.k ≃+* Copy S.k) ?_
    ext f
    show ψx (θ (θ.symm f)) = ψx f
    rw [RingEquiv.apply_symm_apply]
  have hcl2 : IsSepClosure (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) (Copy S.k) :=
    ⟨instIsSepClosedCopy S.k, hsep2⟩
  let e := IsSepClosure.equiv (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) S.k (Copy S.k)
  have he : ∀ q, e (ax q) = ax (Λ q) := by
    intro q
    have h1 := e.commutes (algebraMap _ _ q)
    have h2 : algebraMap (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) S.k
        (algebraMap _ _ q) = ax q := hψx q
    have h3 : algebraMap (FractionRing (MvPolynomial (Fin n × Fin n) S₀.k)) (Copy S.k)
        (algebraMap _ _ q) = ax (Λ q) := by
      show ψx (θ (algebraMap _ _ q)) = ax (Λ q)
      rw [hθ, hψx]
    rw [h2, h3] at h1
    exact h1
  refine ⟨(e.toRingEquiv : S.k ≃+* Copy S.k), fun a => ?_, fun i l => ?_⟩
  · have hC : ∀ b : S₀.k, ax (MvPolynomial.C b) = D.j b := fun b => by
      show MvPolynomial.aeval x (MvPolynomial.C b) = _
      rw [MvPolynomial.aeval_C]
      rfl
    have h2 : Λ (MvPolynomial.C a) = MvPolynomial.C a := Λ.commutes a
    have := he (MvPolynomial.C a)
    rw [h2, hC] at this
    exact this
  · have := he (MvPolynomial.X (i, l))
    rw [MvPolynomial.aeval_X] at this
    show e (x (i, l)) = _
    rw [this]
    simp only [Λ, AlgEquiv.ofAlgHom_apply, hsubX, map_sum, map_mul, Matrix.mul_apply,
      Matrix.map_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    show MvPolynomial.aeval x (MvPolynomial.X (i, r)) * MvPolynomial.aeval x (MvPolynomial.C (c r l)) = _
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rfl

end SecondPointField

end LimitLemma

end LargeCharacteristic

end
