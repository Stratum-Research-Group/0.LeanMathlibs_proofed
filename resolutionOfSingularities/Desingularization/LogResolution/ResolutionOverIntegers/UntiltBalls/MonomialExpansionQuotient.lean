import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialDegreeIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal

variable {L : Type*} [CommRing L] [IsRegularLocalRing L] (F : L) {k : ℕ} (y : Fin k → L)
  (hf : ∀ j, (Fin.cases F y : Fin (k + 1) → L) j ∈ maximalIdeal L)
  (hli : LinearIndependent (ResidueField L)
    (fun j => (maximalIdeal L).toCotangent ⟨(Fin.cases F y : Fin (k + 1) → L) j, hf j⟩))
include hf hli

theorem mk_mem_monomialDegreeIdeal_iff_mem_span (S' : Finset (Fin k)) (g : L) :
    Ideal.Quotient.mk (Ideal.span {F}) g ∈ monomialDegreeIdeal (fun i => Ideal.Quotient.mk (Ideal.span {F}) (y i)) S' 1 ↔
      g ∈ Ideal.span ((Fin.cases F y : Fin (k + 1) → L) '' (insert 0 (Fin.succ '' (S' : Set (Fin k))))) := by
  have e1 : (fun i => Ideal.Quotient.mk (Ideal.span {F}) (y i)) '' (S' : Set (Fin k)) =
      Ideal.Quotient.mk (Ideal.span {F}) '' (y '' (S' : Set (Fin k))) := by rw [Set.image_image]
  have e2 : (Fin.cases F y : Fin (k + 1) → L) '' (insert 0 (Fin.succ '' (S' : Set (Fin k)))) =
      insert F (y '' (S' : Set (Fin k))) := by
    rw [Set.image_insert_eq, Set.image_image]; simp
  rw [monomialDegreeIdeal_one, e1, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup, e2, Ideal.span_insert, sup_comm]

theorem nonZeroDivisorCondition_mk_span_singleton :
    NonZeroDivisorCondition (fun i => Ideal.Quotient.mk (Ideal.span {F}) (y i)) ⊥ Finset.univ := by
  intro S' _ i _ hiS g hg
  obtain ⟨g', rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [bot_sup_eq, ← map_mul, mk_mem_monomialDegreeIdeal_iff_mem_span F y hf hli] at hg
  rw [bot_sup_eq, mk_mem_monomialDegreeIdeal_iff_mem_span F y hf hli]
  have hp := isPrime_span_image_of_isRegularLocalRing _ hf hli inferInstance (insert 0 (Fin.succ '' (S' : Set (Fin k))))
  rcases hp.mem_or_mem hg with h | h
  · exfalso
    refine notMem_span_image_of_notMem _ hf hli (S := insert 0 (Fin.succ '' (S' : Set (Fin k))))
      (i := i.succ) ?_ (by simpa using h)
    simp [Fin.succ_ne_zero, hiS]
  · exact h

theorem exists_monomial_expansion_mk_span_singleton (g : L) :
    ∃ (T : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → L ⧸ Ideal.span {F}),
      Ideal.Quotient.mk (Ideal.span {F}) g =
        ∑ a ∈ T, monomial (fun i => Ideal.Quotient.mk (Ideal.span {F}) (y i)) a * c a ∧
      ∀ a ∈ T, c a ∉ monomialDegreeIdeal (fun i => Ideal.Quotient.mk (Ideal.span {F}) (y i)) Finset.univ 1 := by
  have hF : F ∈ maximalIdeal L := by simpa using hf 0
  have hne : Ideal.span {F} ≠ ⊤ := by
    intro h
    exact (maximalIdeal.isMaximal L).ne_top (top_le_iff.mp (h ▸ (Ideal.span_le.mpr (by simpa using hF))))
  have : Nontrivial (L ⧸ Ideal.span {F}) := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing (L ⧸ Ideal.span {F}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {F})) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hx : ∀ i, Ideal.Quotient.mk (Ideal.span {F}) (y i) ∈ maximalIdeal (L ⧸ Ideal.span {F}) := by
    intro i
    have : y i ∈ maximalIdeal L := by simpa using hf i.succ
    exact map_nonunit _ _ this
  exact exists_sum_monomial_mul_not_mem_monomialDegreeIdeal _ hx (isQuasiRegular_of_nonZeroDivisorCondition _ Finset.univ ⊥ (nonZeroDivisorCondition_mk_span_singleton F y hf hli)) _

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal
