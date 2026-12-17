import Foliation.AllRanks.Global.InvariantIdeals.AutomorphismTransport

universe u

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification InvariantIdeals

theorem free_finite_finrank_of_semilinearEquiv {R R' M M' : Type u} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] (i : R ≃+* R') (j : M ≃+ M') (hc : ∀ (r : R) (m : M), j (r • m) = i r • j m) :
    (Module.Free R M → Module.Free R' M') ∧ (Module.Finite R M → Module.Finite R' M') ∧
      Module.finrank R M = Module.finrank R' M' := by
  refine ⟨fun hfree => ?_, fun hfin => ?_, congrArg Cardinal.toNat (rank_eq_of_equiv_equiv i j i.bijective hc)⟩
  · letI : Module R M' := Module.compHom M' i.toRingHom
    let jl : M ≃ₗ[R] M' := { j with map_smul' := fun r m => by simp only [RingHom.id_apply]; exact hc r m }
    haveI : Module.Free R M' := Module.Free.of_equiv jl
    exact Module.Free.of_basis ((Module.Free.chooseBasis R M').mapCoeffs i (fun _ _ => rfl))
  · letI : Module R M' := Module.compHom M' i.toRingHom
    let jl : M ≃ₗ[R] M' := { j with map_smul' := fun r m => by simp only [RingHom.id_apply]; exact hc r m }
    haveI : Module.Finite R M' := Module.Finite.equiv jl
    letI : Algebra R R' := i.toRingHom.toAlgebra
    haveI : IsScalarTower R R' M' := ⟨fun r r' m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    exact Module.Finite.of_restrictScalars_finite R R' M'

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem coe_subalgebraMap_apply (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (c : C) : ((σ.subalgebraMap C c : C.map σ.toAlgHom) : E) = σ c :=
  rfl

theorem coe_subalgebraMap_symm_apply (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (y : C.map σ.toAlgHom) :
    (((σ.subalgebraMap C).symm y : C) : E) = σ.symm y := by
  have h := congrArg Subtype.val ((σ.subalgebraMap C).apply_symm_apply y)
  rw [coe_subalgebraMap_apply] at h
  rw [← h, σ.symm_apply_apply]

def conjSubalgebraDerivation (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (δ : Derivation k C C) :
    Derivation k (C.map σ.toAlgHom) (C.map σ.toAlgHom) where
  toFun y := σ.subalgebraMap C (δ ((σ.subalgebraMap C).symm y))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show σ.subalgebraMap C (δ ((σ.subalgebraMap C).symm (x * y))) =
      x • σ.subalgebraMap C (δ ((σ.subalgebraMap C).symm y)) + y • σ.subalgebraMap C (δ ((σ.subalgebraMap C).symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

def conjSubalgebraDerivationInv (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (δ : Derivation k (C.map σ.toAlgHom) (C.map σ.toAlgHom)) :
    Derivation k C C where
  toFun x := (σ.subalgebraMap C).symm (δ (σ.subalgebraMap C x))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    show (σ.subalgebraMap C).symm (δ (σ.subalgebraMap C (x * y))) =
      x • (σ.subalgebraMap C).symm (δ (σ.subalgebraMap C y)) + y • (σ.subalgebraMap C).symm (δ (σ.subalgebraMap C x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]

theorem conjSubalgebraDerivation_apply (σ : E ≃ₐ[k] E) (C : Subalgebra k E) (δ : Derivation k C C) (y : C.map σ.toAlgHom) :
    ((conjSubalgebraDerivation σ C δ y : C.map σ.toAlgHom) : E) = σ (δ ((σ.subalgebraMap C).symm y)) := rfl

theorem conjSubalgebraDerivationInv_apply (σ : E ≃ₐ[k] E) (C : Subalgebra k E)
    (δ : Derivation k (C.map σ.toAlgHom) (C.map σ.toAlgHom)) (x : C) :
    ((conjSubalgebraDerivationInv σ C δ x : C) : E) = σ.symm (δ (σ.subalgebraMap C x)) := by
  show (((σ.subalgebraMap C).symm (δ (σ.subalgebraMap C x)) : C) : E) = _
  rw [coe_subalgebraMap_symm_apply]

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K))

theorem conjSubalgebraDerivation_mem (σ : E ≃ₐ[k] E) (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E)
    (δ : Derivation k C C) (hδ : δ ∈ foliationLogDerivations K F C P) : conjSubalgebraDerivation σ C δ ∈ foliationLogDerivations K F (C.map σ.toAlgHom) (σ '' P) := by
  obtain ⟨⟨θ, hθ, hθδ⟩, hπ⟩ := hδ
  refine ⟨⟨conjDerivation σ θ, conjDerivation_mem_extendedFoliation K F σ hσK θ hθ, fun y => ?_⟩, fun y hy => ?_⟩
  · rw [conjDerivation_apply, conjSubalgebraDerivation_apply, ← coe_subalgebraMap_symm_apply, hθδ]
  · rw [conjSubalgebraDerivation_apply]
    have h1 : (((σ.subalgebraMap C).symm y : C) : E) ∈ spanIn C P := by
      rw [coe_subalgebraMap_symm_apply]; exact symm_mem_spanIn_of_mem_spanIn_map σ C P hy
    exact map_mem_spanIn_map σ C P (hπ _ h1)

theorem conjSubalgebraDerivationInv_mem (σ : E ≃ₐ[k] E) (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E)
    (δ : Derivation k (C.map σ.toAlgHom) (C.map σ.toAlgHom)) (hδ : δ ∈ foliationLogDerivations K F (C.map σ.toAlgHom) (σ '' P)) :
    conjSubalgebraDerivationInv σ C δ ∈ foliationLogDerivations K F C P := by
  obtain ⟨⟨θ, hθ, hθδ⟩, hπ⟩ := hδ
  have hσsK : ∀ a ∈ K, σ.symm a = a := fun a ha => by
    rw [AlgEquiv.symm_apply_eq]; exact (hσK a ha).symm
  refine ⟨⟨conjDerivation σ.symm θ, conjDerivation_mem_extendedFoliation K F σ.symm hσsK θ hθ, fun x => ?_⟩, fun x hx => ?_⟩
  · rw [conjDerivation_apply, conjSubalgebraDerivationInv_apply, AlgEquiv.symm_symm, ← coe_subalgebraMap_apply, hθδ]
  · rw [conjSubalgebraDerivationInv_apply]
    have h1 : ((σ.subalgebraMap C x : C.map σ.toAlgHom) : E) ∈ spanIn (C.map σ.toAlgHom) (σ '' P) := by
      rw [coe_subalgebraMap_apply]; exact map_mem_spanIn_map σ C P hx
    exact symm_mem_spanIn_of_mem_spanIn_map σ C P (hπ _ h1)

def foliationLogDerivationsMapEquiv (σ : E ≃ₐ[k] E) (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E) :
    foliationLogDerivations K F C P ≃+ foliationLogDerivations K F (C.map σ.toAlgHom) (σ '' P) where
  toFun δ := ⟨conjSubalgebraDerivation σ C δ, conjSubalgebraDerivation_mem K F σ hσK C P δ δ.2⟩
  invFun δ := ⟨conjSubalgebraDerivationInv σ C δ, conjSubalgebraDerivationInv_mem K F σ hσK C P δ δ.2⟩
  left_inv δ := by
    apply Subtype.ext; apply Derivation.ext; intro x
    apply Subtype.ext
    rw [conjSubalgebraDerivationInv_apply]
    show σ.symm ((conjSubalgebraDerivation σ C (δ : Derivation k C C) (σ.subalgebraMap C x) : C.map σ.toAlgHom) : E) = _
    rw [conjSubalgebraDerivation_apply, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  right_inv δ := by
    apply Subtype.ext; apply Derivation.ext; intro y
    apply Subtype.ext
    show ((conjSubalgebraDerivation σ C (conjSubalgebraDerivationInv σ C (δ : Derivation k (C.map σ.toAlgHom) (C.map σ.toAlgHom))) y :
      C.map σ.toAlgHom) : E) = _
    rw [conjSubalgebraDerivation_apply, conjSubalgebraDerivationInv_apply, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  map_add' δ η := by
    apply Subtype.ext; apply Derivation.ext; intro y
    apply Subtype.ext
    show σ (((δ : Derivation k C C) + η) ((σ.subalgebraMap C).symm y) : E) = _
    rw [Derivation.add_apply, Subalgebra.coe_add, map_add]
    rfl

theorem foliationLogDerivationsMapEquiv_smul (σ : E ≃ₐ[k] E) (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E)
    (c : C) (δ : foliationLogDerivations K F C P) :
    foliationLogDerivationsMapEquiv K F σ hσK C P (c • δ) = (σ.subalgebraMap C).toRingEquiv c • foliationLogDerivationsMapEquiv K F σ hσK C P δ := by
  apply Subtype.ext; apply Derivation.ext; intro y
  apply Subtype.ext
  show σ (((c • (δ : Derivation k C C)) ((σ.subalgebraMap C).symm y) : C) : E) =
    σ c * σ ((δ : Derivation k C C) ((σ.subalgebraMap C).symm y))
  rw [Derivation.smul_apply, smul_eq_mul, Subalgebra.coe_mul, map_mul]

theorem logDerivationsFreeOfRank_map (σ : E ≃ₐ[k] E) (hσK : ∀ a ∈ K, σ a = a) (C : Subalgebra k E) (P : Set E)
    (h : LogDerivationsFreeOfRank K F C P) : LogDerivationsFreeOfRank K F (C.map σ.toAlgHom) (σ '' P) := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨t1, t2, t3⟩ := free_finite_finrank_of_semilinearEquiv (σ.subalgebraMap C).toRingEquiv (foliationLogDerivationsMapEquiv K F σ hσK C P)
    (foliationLogDerivationsMapEquiv_smul K F σ hσK C P)
  exact ⟨t1 h1, t2 h2, t3.symm.trans h3⟩

end Foliation.AllRanks.Global.InvariantIdeals
