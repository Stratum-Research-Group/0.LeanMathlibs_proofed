import Desingularization.SemistableReduction.SeriesFamilies.IntegralElementsEtale
import Desingularization.SemistableReduction.SeriesFamilies.MonoidAlgebraCharacters
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]

theorem monomialSubalgebra_fg {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K)
    (hfg : Q.FG) : (monomialSubalgebra (k := k) e Q y W).FG := by
  obtain ⟨s, hs, -⟩ := hfg.exists_minimal_closure_eq
  rw [Subalgebra.fg_def]
  refine ⟨laurentMonomial e '' (s : Set (Fin r → ℤ)) ∪ Set.range y ∪ Set.range W,
    ((s.finite_toSet.image _).union (Set.finite_range y)).union (Set.finite_range W), le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_le
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ?_, rfl⟩))
      rw [← hs]
      exact AddSubmonoid.subset_closure ha
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · rw [← hs] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem b hb => exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))
      | zero =>
        rw [laurentMonomial_zero]
        exact one_mem _
      | add b b' _ _ h1 h2 =>
        rw [laurentMonomial_add]
        exact mul_mem h1 h2
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

theorem isChart_and_isEtaleInclusion_of_formallyUnramified (hUE : EtaleOfFormallyUnramifiedOverNormalDomain.{u}) (P A : Subalgebra k K) (h : P ≤ A) [IsIntegrallyClosed P] (hPfg : P.FG)
    (hAfg : A.FG) (hfrac : SpansFractionField A) (hU : (Subalgebra.inclusion h).toRingHom.FormallyUnramified) :
    Desingularization.LogRegularModels.IsAffineChart A ∧ IsEtaleInclusion P A h := by
  let _ : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).mp hAfg
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType k P A
  have : Algebra.FiniteType k P := (Subalgebra.fg_iff_finiteType P).mp hPfg
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have : Algebra.FormallyUnramified P A := hU
  have hE : Algebra.Etale P A := hUE P A (Subalgebra.inclusion_injective h) hU
  refine ⟨⟨hAfg, hfrac, fun x hx => ?_⟩, hE⟩
  have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨b, hb⟩ := exists_eq_algebraMap_of_isIntegral_of_etale (P := P) (B := A) (K := K) Subtype.val_injective (fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩) x hx
  rw [hb]
  exact b.2

end Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood
