import Mathlib

namespace LargeCharacteristic

open scoped TensorProduct

section GenericRank

variable (R : Type*) [CommRing R] [IsDomain R] (E : Type*)

noncomputable def genericRank [AddCommGroup E] [Module R E] : ℕ :=
  Module.finrank (FractionRing R) (FractionRing R ⊗[R] E)

theorem genericRank_eq_finrank [AddCommGroup E] [Module R E] [Module.Free R E]
    [Module.Finite R E] : genericRank R E = Module.finrank R E :=
  Module.finrank_baseChange

theorem genericRank_fin_fun (n : ℕ) : genericRank R (Fin n → R) = n := by
  rw [genericRank_eq_finrank, Module.finrank_fin_fun]

instance genericRank_free [AddCommGroup E] [Module R E] :
    Module.Free (FractionRing R) (FractionRing R ⊗[R] E) :=
  Module.Free.of_divisionRing _ _

noncomputable def genericCharpoly [CommRing E] [Algebra R E] [Module.Finite R E] (x : E) :
    Polynomial (FractionRing R) :=
  LinearMap.charpoly (Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E) (1 ⊗ₜ x))

variable {R E} [CommRing E] [Algebra R E] [Module.Finite R E]

theorem genericCharpoly_monic (x : E) : (genericCharpoly R E x).Monic :=
  LinearMap.charpoly_monic _

theorem genericCharpoly_natDegree (x : E) :
    (genericCharpoly R E x).natDegree = genericRank R E :=
  LinearMap.charpoly_natDegree _

theorem aeval_genericCharpoly (x : E) :
    Polynomial.aeval ((1 : FractionRing R) ⊗ₜ[R] x) (genericCharpoly R E x) = 0 := by
  apply Algebra.lmul_injective (R := FractionRing R)
  rw [map_zero, ← Polynomial.aeval_algHom_apply]
  exact LinearMap.aeval_self_charpoly _

end GenericRank

section GeometricPoint

variable (R : Type*) [CommRing R] [IsDomain R] (E : Type*) [CommRing E] [Algebra R E]

abbrev GeometricPoint : Type _ :=
  E →ₐ[R] AlgebraicClosure (FractionRing R)

variable {R E}

noncomputable def GeometricPoint.self : GeometricPoint R R :=
  Algebra.ofId R _

theorem GeometricPoint.aeval_genericCharpoly [Module.Finite R E] (g : GeometricPoint R E) (x : E) :
    Polynomial.aeval (g x) (genericCharpoly R E x) = 0 := by
  let g' : FractionRing R ⊗[R] E →ₐ[FractionRing R] AlgebraicClosure (FractionRing R) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g (fun _ _ => Commute.all _ _)
  have h : g' ((1 : FractionRing R) ⊗ₜ[R] x) = g x := by
    simp [g']
  rw [← h, Polynomial.aeval_algHom_apply, LargeCharacteristic.aeval_genericCharpoly, map_zero]

end GeometricPoint

end LargeCharacteristic
