import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
import Mathlib.RingTheory.Unramified.Locus
import Mathlib.Algebra.MonoidAlgebra.Basic

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedFormallyUnramifiedAfterInverting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

def IsHomogeneousDecomposition (G : TorusGrading k K j) {A : Subalgebra k K} (c : AddMonoidAlgebra A (Fin j → ℤ)) : Prop :=
  ∀ n, ((c.coeff n : A) : K) ∈ G.pc n

noncomputable def evalOne (A : Subalgebra k K) (j : ℕ) : AddMonoidAlgebra A (Fin j → ℤ) →ₐ[A] A :=
  AddMonoidAlgebra.lift A A (Fin j → ℤ) 1

variable {A : Subalgebra k K} (G : TorusGrading k K j)

lemma evalOne_single (l : Fin j → ℤ) (a : A) : evalOne A j (AddMonoidAlgebra.single l a) = a := by
  simp [evalOne]

lemma coe_evalOne (c : AddMonoidAlgebra A (Fin j → ℤ)) :
    ((evalOne A j c : A) : K) = c.coeff.sum (fun _ a => (a : K)) := by
  rw [evalOne, AddMonoidAlgebra.lift_apply]
  simp [Finsupp.sum]

lemma isHomogeneousDecomposition_zero : IsHomogeneousDecomposition G (0 : AddMonoidAlgebra A (Fin j → ℤ)) := fun n => by simp

lemma isHomogeneousDecomposition_add {c c' : AddMonoidAlgebra A (Fin j → ℤ)} (hc : IsHomogeneousDecomposition G c) (hc' : IsHomogeneousDecomposition G c') : IsHomogeneousDecomposition G (c + c') :=
  fun n => by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Subalgebra.coe_add]
    exact (G.pc n).add_mem (hc n) (hc' n)

lemma isHomogeneousDecomposition_single {l : Fin j → ℤ} {a : A} (ha : (a : K) ∈ G.pc l) :
    IsHomogeneousDecomposition G (AddMonoidAlgebra.single l a) := fun n => by
  classical
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ ha
  · simp

lemma isHomogeneousDecomposition_sum {ι : Type*} (s : Finset ι) (f : ι → AddMonoidAlgebra A (Fin j → ℤ)) (hf : ∀ i ∈ s, IsHomogeneousDecomposition G (f i)) :
    IsHomogeneousDecomposition G (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneousDecomposition_zero G
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isHomogeneousDecomposition_add G (hf i (Finset.mem_insert_self _ _)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma eq_sum_single (c : AddMonoidAlgebra A (Fin j → ℤ)) :
    c = ∑ n ∈ c.coeff.support, AddMonoidAlgebra.single n (c.coeff n) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single c]
  rfl

lemma isHomogeneousDecomposition_mul {c c' : AddMonoidAlgebra A (Fin j → ℤ)} (hc : IsHomogeneousDecomposition G c) (hc' : IsHomogeneousDecomposition G c') : IsHomogeneousDecomposition G (c * c') := by
  rw [eq_sum_single c, eq_sum_single c', Finset.sum_mul_sum]
  refine isHomogeneousDecomposition_sum G _ _ fun n _ => isHomogeneousDecomposition_sum G _ _ fun n' _ => ?_
  rw [AddMonoidAlgebra.single_mul_single]
  apply isHomogeneousDecomposition_single
  simpa using G.mul _ _ _ _ (hc n) (hc' n')

lemma eq_of_evalOne_eq {c c' : AddMonoidAlgebra A (Fin j → ℤ)} (hc : IsHomogeneousDecomposition G c) (hc' : IsHomogeneousDecomposition G c') (h : evalOne A j c = evalOne A j c') :
    c = c' := by
  classical
  have key := (iSupIndep_iff_finsetSum_eq_imp_eq G.pc).mp G.indep (c.coeff.support ∪ c'.coeff.support)
    (fun n => ((c.coeff n : A) : K)) (fun n => ((c'.coeff n : A) : K)) (fun n _ => ⟨hc n, hc' n⟩) (by
      have h1 := coe_evalOne c
      have h2 := coe_evalOne c'
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (by simp)] at h1
      rw [Finsupp.sum_of_support_subset _ Finset.subset_union_right _ (by simp)] at h2
      rw [← h1, ← h2, h])
  ext n
  by_cases hn : n ∈ c.coeff.support ∪ c'.coeff.support
  · exact key n hn
  · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hn
    rw [hn.1, hn.2]

lemma exists_isHomogeneousDecomposition (hI : G.IsGradedSubalgebra A) (a : A) : ∃ c : AddMonoidAlgebra A (Fin j → ℤ), IsHomogeneousDecomposition G c ∧ evalOne A j c = a := by
  classical
  have ha : (a : K) ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hI a.2
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp ha
  refine ⟨∑ l ∈ f.support, AddMonoidAlgebra.single l ⟨f l, (hf l).2⟩,
    isHomogeneousDecomposition_sum G _ _ fun l _ => isHomogeneousDecomposition_single G (hf l).1, ?_⟩
  apply Subtype.ext
  rw [map_sum]
  simp only [evalOne_single]
  rw [← hs, Finsupp.sum]
  exact AddSubmonoidClass.coe_finsetSum _ _

noncomputable def degreeDecomposition (hI : G.IsGradedSubalgebra A) (a : A) : AddMonoidAlgebra A (Fin j → ℤ) :=
  Classical.choose (exists_isHomogeneousDecomposition G hI a)

lemma isHomogeneousDecomposition_degreeDecomposition (hI : G.IsGradedSubalgebra A) (a : A) : IsHomogeneousDecomposition G (degreeDecomposition G hI a) := (Classical.choose_spec (exists_isHomogeneousDecomposition G hI a)).1

lemma evalOne_degreeDecomposition (hI : G.IsGradedSubalgebra A) (a : A) : evalOne A j (degreeDecomposition G hI a) = a := (Classical.choose_spec (exists_isHomogeneousDecomposition G hI a)).2

lemma degreeDecomposition_eq_of_isHomogeneousDecomposition (hI : G.IsGradedSubalgebra A) {a : A} {c : AddMonoidAlgebra A (Fin j → ℤ)} (hc : IsHomogeneousDecomposition G c) (h : evalOne A j c = a) :
    degreeDecomposition G hI a = c :=
  eq_of_evalOne_eq G (isHomogeneousDecomposition_degreeDecomposition G hI a) hc (by rw [evalOne_degreeDecomposition, h])

lemma degreeDecomposition_of_mem_component (hI : G.IsGradedSubalgebra A) {l : Fin j → ℤ} {a : A} (ha : (a : K) ∈ G.pc l) :
    degreeDecomposition G hI a = AddMonoidAlgebra.single l a :=
  degreeDecomposition_eq_of_isHomogeneousDecomposition G hI (isHomogeneousDecomposition_single G ha) (evalOne_single l a)

noncomputable def coaction (hI : G.IsGradedSubalgebra A) : A →+* AddMonoidAlgebra A (Fin j → ℤ) where
  toFun := degreeDecomposition G hI
  map_one' := degreeDecomposition_of_mem_component G hI (l := 0) (by simpa using G.one)
  map_mul' a b := degreeDecomposition_eq_of_isHomogeneousDecomposition G hI (isHomogeneousDecomposition_mul G (isHomogeneousDecomposition_degreeDecomposition G hI a) (isHomogeneousDecomposition_degreeDecomposition G hI b)) (by rw [map_mul, evalOne_degreeDecomposition, evalOne_degreeDecomposition])
  map_zero' := degreeDecomposition_eq_of_isHomogeneousDecomposition G hI (isHomogeneousDecomposition_zero G) (map_zero _)
  map_add' a b := degreeDecomposition_eq_of_isHomogeneousDecomposition G hI (isHomogeneousDecomposition_add G (isHomogeneousDecomposition_degreeDecomposition G hI a) (isHomogeneousDecomposition_degreeDecomposition G hI b)) (by rw [map_add, evalOne_degreeDecomposition, evalOne_degreeDecomposition])

lemma coaction_apply (hI : G.IsGradedSubalgebra A) (a : A) : coaction G hI a = degreeDecomposition G hI a := rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedFormallyUnramifiedAfterInverting
