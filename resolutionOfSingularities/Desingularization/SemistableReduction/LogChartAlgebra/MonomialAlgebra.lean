import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

abbrev MonomialExponents {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c d : ℕ) : Type := ↥Q × ((Fin c ⊕ Fin d) →₀ ℕ)

section
variable {r c d : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {B : Type*} [CommRing B]

noncomputable def monomialHom (m : Multiplicative ↥Q →* B) (z : Fin c ⊕ Fin d → B) : Multiplicative (MonomialExponents Q c d) →* B where
  toFun t := m (Multiplicative.ofAdd t.toAdd.1) * t.toAdd.2.prod fun i n => z i ^ n
  map_one' := by simp
  map_mul' := by
    intro s t
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ofAdd_add, map_mul]
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    ring

lemma monomialHom_apply (m : Multiplicative ↥Q →* B) (z : Fin c ⊕ Fin d → B) (t : MonomialExponents Q c d) :
    monomialHom m z (Multiplicative.ofAdd t) = m (Multiplicative.ofAdd t.1) * t.2.prod fun i n => z i ^ n := rfl

end

section
variable {K : Type u} [Field K] {r : ℕ}

lemma laurentMonomial_add (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

lemma laurentMonomial_zero (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

noncomputable def laurentMonomialHom (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Multiplicative ↥Q →* K where
  toFun q := laurentMonomial e (q.toAdd : Fin r → ℤ)
  map_one' := by simp [laurentMonomial_zero]
  map_mul' := by intro a b; simp [laurentMonomial_add]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)

noncomputable def evalMonomialAlgebra : AddMonoidAlgebra k (MonomialExponents Q c d) →ₐ[k] K :=
  AddMonoidAlgebra.lift k K (MonomialExponents Q c d) (monomialHom (laurentMonomialHom e Q) (Sum.elim y W))

variable {e Q y W}

lemma evalMonomialAlgebra_single (t : MonomialExponents Q c d) (b : k) :
    evalMonomialAlgebra (k := k) e Q y W (AddMonoidAlgebra.single t b) =
      b • (laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n) := by
  rw [evalMonomialAlgebra, AddMonoidAlgebra.lift_single]; rfl

lemma evalMonomialAlgebra_injective (h : MonomialsLinearIndependent (k := k) e Q y W) : Function.Injective (evalMonomialAlgebra (k := k) e Q y W) := by
  intro f g hfg
  apply AddMonoidAlgebra.coeff_injective
  apply h
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  rw [evalMonomialAlgebra, AddMonoidAlgebra.lift_apply, AddMonoidAlgebra.lift_apply] at hfg
  exact hfg

lemma laurentMonomial_mul_prod_mem_monomialSubalgebra (t : MonomialExponents Q c d) :
    (laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n) ∈ monomialSubalgebra (k := k) e Q y W := by
  refine Subalgebra.mul_mem _ (Algebra.subset_adjoin ?_) ?_
  · exact Or.inl (Or.inl ⟨t.1, t.1.2, rfl⟩)
  · refine Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _
    rcases i with i | i
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, rfl⟩

lemma evalMonomialAlgebra_range : (evalMonomialAlgebra (k := k) e Q y W).range = monomialSubalgebra (k := k) e Q y W := by
  apply le_antisymm
  · rintro _ ⟨f, rfl⟩
    change evalMonomialAlgebra (k := k) e Q y W f ∈ _
    rw [evalMonomialAlgebra, AddMonoidAlgebra.lift_apply]
    exact Subalgebra.sum_mem _ fun t _ => Subalgebra.smul_mem _ (laurentMonomial_mul_prod_mem_monomialSubalgebra t) _
  · refine Algebra.adjoin_le ?_
    rintro x ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨AddMonoidAlgebra.single (⟨a, ha⟩, 0) 1, ?_⟩
      change evalMonomialAlgebra (k := k) e Q y W _ = _
      rw [evalMonomialAlgebra_single]; simp
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inl i) 1) 1, ?_⟩
      change evalMonomialAlgebra (k := k) e Q y W _ = _
      rw [evalMonomialAlgebra_single]; simp [laurentMonomial_zero]
    · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single (Sum.inr i) 1) 1, ?_⟩
      change evalMonomialAlgebra (k := k) e Q y W _ = _
      rw [evalMonomialAlgebra_single]; simp [laurentMonomial_zero]

noncomputable def monomialAlgebraEquiv (h : MonomialsLinearIndependent (k := k) e Q y W) :
    AddMonoidAlgebra k (MonomialExponents Q c d) ≃ₐ[k] monomialSubalgebra (k := k) e Q y W :=
  (AlgEquiv.ofInjective _ (evalMonomialAlgebra_injective h)).trans (Subalgebra.equivOfEq _ _ evalMonomialAlgebra_range)

lemma monomialAlgebraEquiv_apply (h : MonomialsLinearIndependent (k := k) e Q y W) (f : AddMonoidAlgebra k (MonomialExponents Q c d)) :
    (monomialAlgebraEquiv h f : K) = evalMonomialAlgebra (k := k) e Q y W f := rfl

end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
