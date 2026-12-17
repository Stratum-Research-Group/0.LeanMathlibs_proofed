import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalChartPresentations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ResidueTranscendenceBases
open IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.exists_transcendence_basis_residue {Λ A Rl : Type u} [CommRing Λ] (M : Submonoid ℤ) [IsLocalization M Λ] [CommRing A] [Algebra Λ A]
    [Algebra.FiniteType Λ A] (q : Ideal A) [q.IsPrime] [CommRing Rl] [Algebra A Rl] [IsLocalization.AtPrime Rl q]
    [IsLocalRing Rl] (p : ℕ) [Fact p.Prime] (hpq : ((p : ℕ) : A) ∈ q) :
    ∃ (d : ℕ) (b t : Fin d → A) (ht : ∀ j, t j ∉ q), ∀ (_ : Algebra (ZMod p) (ResidueField Rl)),
      AlgebraicIndependent (ZMod p) (fun j => residue Rl (IsLocalization.mk' Rl (b j) (⟨t j, ht j⟩ : q.primeCompl))) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (ZMod p)
        (Set.range fun j => residue Rl (IsLocalization.mk' Rl (b j) (⟨t j, ht j⟩ : q.primeCompl)))) (ResidueField Rl) := by
  classical
  have hmaxRl : q.map (algebraMap A Rl) = maximalIdeal Rl := IsLocalization.AtPrime.map_eq_maximalIdeal q Rl
  have hpκ : ((p : ℕ) : ResidueField Rl) = 0 := by
    rw [← map_natCast (residue Rl), residue_eq_zero_iff, ← hmaxRl, ← map_natCast (algebraMap A Rl)]
    exact Ideal.mem_map_of_mem _ hpq
  have : CharP (ResidueField Rl) p := (CharP.charP_iff_prime_eq_zero (Fact.out)).2 hpκ
  letI inst0 : Algebra (ZMod p) (ResidueField Rl) := ZMod.algebra _ p
  have : Algebra.EssFiniteType ℤ Λ := Algebra.EssFiniteType.of_isLocalization Λ M
  have : IsScalarTower ℤ Λ A := IsScalarTower.of_algebraMap_eq (fun z => by simp)
  have : Algebra.EssFiniteType ℤ A := Algebra.EssFiniteType.comp ℤ Λ A
  have : Algebra.EssFiniteType A Rl := Algebra.EssFiniteType.of_isLocalization Rl q.primeCompl
  have : IsScalarTower ℤ A Rl := IsScalarTower.of_algebraMap_eq (fun z => by simp)
  have : Algebra.EssFiniteType ℤ Rl := Algebra.EssFiniteType.comp ℤ A Rl
  have hEκ : Algebra.EssFiniteType ℤ (ResidueField Rl) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom ℤ Rl (ResidueField Rl)) residue_surjective
  have := IsScalarTower.of_algebraMap_eq (R := ℤ) (S := ZMod p) (A := ResidueField Rl) (fun z => by simp)
  have : Algebra.EssFiniteType (ZMod p) (ResidueField Rl) := Algebra.EssFiniteType.of_comp ℤ (ZMod p) _
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) (ResidueField Rl)
  let e := s.equivFin
  choose r hr using fun j : Fin s.card => residue_surjective (R := Rl) ((e.symm j : ResidueField Rl))
  choose bt hbt using fun j : Fin s.card => IsLocalization.mk'_surjective q.primeCompl (r j)
  refine ⟨s.card, fun j => (bt j).1, fun j => (bt j).2.1, fun j => (bt j).2.2, fun inst => ?_⟩
  have hinst : inst = inst0 := Algebra.algebra_ext _ _ fun c => by
    have : (@algebraMap (ZMod p) (ResidueField Rl) _ _ inst) = (@algebraMap (ZMod p) (ResidueField Rl) _ _ inst0) :=
      Subsingleton.elim _ _
    exact DFunLike.congr_fun this c
  subst hinst
  have hfun : (fun j => residue Rl (IsLocalization.mk' Rl (bt j).1 (⟨(bt j).2.1, (bt j).2.2⟩ : q.primeCompl))) =
      (fun j => ((e.symm j : s) : ResidueField Rl)) := by
    funext j
    rw [← hr j, ← hbt j]
  rw [hfun]
  refine ⟨hs.1.comp _ e.symm.injective, ?_⟩
  have hrng : Set.range (fun j => ((e.symm j : s) : ResidueField Rl)) = (s : Set (ResidueField Rl)) := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (e.symm j).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp⟩
  rw [hrng]
  exact hsep

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ResidueTranscendenceBases
