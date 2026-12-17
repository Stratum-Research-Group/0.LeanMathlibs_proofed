import Mathlib

namespace Foliation.AllRanks.Global.LocalGoodness

open TensorProduct

theorem exists_prime_tensorProduct_lying_over {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (p : Ideal R) [p.IsPrime] (m : Ideal A) [m.IsMaximal] (hm : m.comap (algebraMap R A) = p)
    (Q : Ideal B) [Q.IsPrime] (hQ : Q.comap (algebraMap R B) = p) :
    ∃ M : Ideal (A ⊗[R] B), M.IsPrime ∧
      M.comap (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom = m := by
  classical
  letI ikm : Algebra p.ResidueField m.ResidueField :=
    (Ideal.ResidueField.map p m (algebraMap R A) hm.symm).toAlgebra
  letI ikQ : Algebra p.ResidueField Q.ResidueField :=
    (Ideal.ResidueField.map p Q (algebraMap R B) hQ.symm).toAlgebra
  haveI : SMulCommClass p.ResidueField R m.ResidueField := ⟨fun a r x => by
    rw [_root_.Algebra.smul_def, _root_.Algebra.smul_def, _root_.Algebra.smul_def, _root_.Algebra.smul_def, mul_left_comm]⟩
  haveI hnt : Nontrivial (m.ResidueField ⊗[p.ResidueField] Q.ResidueField) := inferInstance
  have hmR : ∀ r : R, algebraMap R m.ResidueField r =
      algebraMap p.ResidueField m.ResidueField (algebraMap R p.ResidueField r) := fun r => by
    rw [show algebraMap p.ResidueField m.ResidueField (algebraMap R p.ResidueField r) =
      Ideal.ResidueField.map p m (algebraMap R A) hm.symm (algebraMap R p.ResidueField r) from rfl,
      Ideal.ResidueField.map_algebraMap, IsScalarTower.algebraMap_apply R A m.ResidueField]
  have hQR : ∀ r : R, algebraMap B Q.ResidueField (algebraMap R B r) =
      algebraMap p.ResidueField Q.ResidueField (algebraMap R p.ResidueField r) := fun r => by
    rw [show algebraMap p.ResidueField Q.ResidueField (algebraMap R p.ResidueField r) =
      Ideal.ResidueField.map p Q (algebraMap R B) hQ.symm (algebraMap R p.ResidueField r) from rfl,
      Ideal.ResidueField.map_algebraMap]
  let f : A →ₐ[R] m.ResidueField ⊗[p.ResidueField] Q.ResidueField :=
    { toRingHom := Algebra.TensorProduct.includeLeftRingHom.comp (algebraMap A m.ResidueField)
      commutes' := fun r => by
        show (algebraMap A m.ResidueField (algebraMap R A r)) ⊗ₜ[p.ResidueField] (1 : Q.ResidueField) =
          (algebraMap R m.ResidueField r) ⊗ₜ[p.ResidueField] (1 : Q.ResidueField)
        rw [← IsScalarTower.algebraMap_apply R A m.ResidueField] }
  let g : B →ₐ[R] m.ResidueField ⊗[p.ResidueField] Q.ResidueField :=
    { toRingHom := (Algebra.TensorProduct.includeRight : Q.ResidueField →ₐ[p.ResidueField] _).toRingHom.comp
        (algebraMap B Q.ResidueField)
      commutes' := fun r => by
        show (1 : m.ResidueField) ⊗ₜ[p.ResidueField] (algebraMap B Q.ResidueField (algebraMap R B r)) =
          (algebraMap R m.ResidueField r) ⊗ₜ[p.ResidueField] (1 : Q.ResidueField)
        rw [hQR, hmR, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
        congr 1
        exact (Algebra.algebraMap_eq_smul_one _).symm }
  let φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  obtain ⟨N, hN⟩ := Ideal.exists_maximal (m.ResidueField ⊗[p.ResidueField] Q.ResidueField)
  refine ⟨N.comap φ.toRingHom, Ideal.comap_isPrime _ _, ?_⟩
  rw [Ideal.comap_comap]
  have hc : φ.toRingHom.comp (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B).toRingHom = f.toRingHom := by
    ext a; simp [φ]
  rw [hc]
  symm
  apply Ideal.IsMaximal.eq_of_le inferInstance
  · intro h
    rw [Ideal.eq_top_iff_one, Ideal.mem_comap, _root_.map_one] at h
    exact hN.ne_top ((Ideal.eq_top_iff_one _).2 h)
  · intro a ha
    rw [Ideal.mem_comap]
    have h0 : algebraMap A m.ResidueField a = 0 := by
      rw [← Ideal.ker_algebraMap_residueField m] at ha
      exact ha
    show (algebraMap A m.ResidueField a) ⊗ₜ[p.ResidueField] (1 : Q.ResidueField) ∈ N
    rw [h0, TensorProduct.zero_tmul]
    exact N.zero_mem

end Foliation.AllRanks.Global.LocalGoodness
