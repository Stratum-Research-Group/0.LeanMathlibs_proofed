import LargeCharacteristic.Descent.VertexRees

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

section R

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {m e f : ℕ}
  (x : Fin m → O) (Y : Fin e → O) (u : Fin f → O) (N : ℕ) (n : Fin e → ℕ)

def vertexDegree : ℤ →+ (Fin 1 → ℤ) where
  toFun k := fun _ => k
  map_zero' := rfl
  map_add' _ _ := rfl

def vertexReesMap
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O) :
    LaurentPolynomial (MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) →+*
      Laurent (Completion O) 1 :=
  (AddMonoidAlgebra.mapDomainRingHom (Completion O) vertexDegree).comp
    (AddMonoidAlgebra.mapRingHom ℤ φ)

theorem vertexReesMap_single
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (k : ℤ) (a : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O))) :
    vertexReesMap φ (AddMonoidAlgebra.single k a) = AddMonoidAlgebra.single (fun _ => k) (φ a) := by
  change AddMonoidAlgebra.mapDomain vertexDegree
    (AddMonoidAlgebra.map (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+
      Completion O) (AddMonoidAlgebra.single k a)) = _
  rw [AddMonoidAlgebra.map_single, AddMonoidAlgebra.mapDomain_single]
  rfl

theorem vertexReesMap_mem
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (r : weightedReesRing (ResidueField (Completion O)) (Fin f) n) :
    vertexReesMap φ (r : LaurentPolynomial _) ∈ vertexAlgebraE x Y N n := by
  obtain ⟨r, hr⟩ := r
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    apply Algebra.subset_adjoin
    rcases hg with hg | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      left; left
      rw [Set.mem_singleton_iff]
      change vertexReesMap φ (AddMonoidAlgebra.single 1 1) = _
      rw [vertexReesMap_single, map_one]
      simp only [Laurent.tau, Laurent.monomial]
      congr 1
      funext i
      fin_cases i
      rfl
    · right
      refine ⟨s, ?_⟩
      change _ = vertexReesMap φ
        (LaurentPolynomial.C (MvPowerSeries.X (Sum.inl s)) * LaurentPolynomial.T (-(n s : ℤ)))
      rw [← LaurentPolynomial.single_eq_C_mul_T, vertexReesMap_single, hY]
      rfl
  | algebraMap r =>
    have : vertexReesMap φ (algebraMap _ (LaurentPolynomial _) r) =
        algebraMap (Completion O) (Laurent (Completion O) 1) (φ r) := by
      change vertexReesMap φ (AddMonoidAlgebra.single 0 r) = _
      rw [vertexReesMap_single]
      rfl
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact mul_mem ha hb

def vertexRToE
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j)) :
    weightedReesRing (ResidueField (Completion O)) (Fin f) n →+* vertexAlgebraE x Y N n :=
  ((vertexReesMap φ).comp (weightedReesRing (ResidueField (Completion O)) (Fin f) n).val.toRingHom).codRestrict
    (vertexAlgebraE x Y N n) fun r => vertexReesMap_mem x Y N n φ hY r

theorem vertexRToE_apply
    (φ : MvPowerSeries (Fin e ⊕ Fin f) (ResidueField (Completion O)) →+* Completion O)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) = algebraMap O (Completion O) (Y j))
    (r : weightedReesRing (ResidueField (Completion O)) (Fin f) n) :
    ((vertexRToE x Y N n φ hY r : vertexAlgebraE x Y N n) : Laurent (Completion O) 1) =
      vertexReesMap φ (r : LaurentPolynomial _) :=
  rfl

end R

end Descent

end LargeCharacteristic

end
