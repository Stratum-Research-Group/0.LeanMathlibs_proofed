import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.GradedAlgebra.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

section

variable {B : Type*} [CommRing B] {G : Type*} [AddCommGroup G] [DecidableEq G]

noncomputable def counit : AddMonoidAlgebra B G →+* B :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id B) (1 : Multiplicative G →* B) (fun _ _ => Commute.all _ _)

@[simp] theorem counit_single (l : G) (b : B) : counit (single l b : AddMonoidAlgebra B G) = b := by
  simp [counit]

theorem counit_eq_sum (f : AddMonoidAlgebra B G) : counit f = f.coeff.sum (fun _ b => b) := by
  conv_lhs => rw [← sum_coeff_single f]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  simp

def weightPiece (ρ : B →+* AddMonoidAlgebra B G) (l : G) : AddSubgroup B where
  carrier := {b | ρ b = single l b}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, single_add]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [map_neg, ha, single_neg]

theorem mem_weightPiece_iff {ρ : B →+* AddMonoidAlgebra B G} {l : G} {b : B} : b ∈ weightPiece ρ l ↔ ρ b = single l b := Iff.rfl

theorem one_mem_weightPiece (ρ : B →+* AddMonoidAlgebra B G) : (1 : B) ∈ weightPiece ρ 0 := by
  rw [mem_weightPiece_iff, map_one]; rfl

theorem mul_mem_weightPiece (ρ : B →+* AddMonoidAlgebra B G) {l l' : G} {a b : B} (ha : a ∈ weightPiece ρ l)
    (hb : b ∈ weightPiece ρ l') : a * b ∈ weightPiece ρ (l + l') := by
  rw [mem_weightPiece_iff] at *
  rw [map_mul, ha, hb, single_mul_single]

variable (ρ : B →+* AddMonoidAlgebra B G)

def IsCounital : Prop := ∀ b, counit (ρ b) = b

def IsCoassociative : Prop := ∀ b l k, (ρ ((ρ b).coeff l)).coeff k = if k = l then (ρ b).coeff l else 0

variable {ρ}

theorem coeff_mem_weightPiece (hco : IsCoassociative ρ) (b : B) (l : G) : (ρ b).coeff l ∈ weightPiece ρ l := by
  rw [mem_weightPiece_iff]
  ext k
  rw [hco b l k, coeff_single, Finsupp.single_apply]
  by_cases h : l = k
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem sum_coeff_eq_of_isCounital (hε : IsCounital ρ) (b : B) : (ρ b).coeff.sum (fun _ c => c) = b := by
  rw [← counit_eq_sum, hε b]

theorem coeff_of_mem_weightPiece {l : G} {b : B} (hb : b ∈ weightPiece ρ l) (k : G) :
    (ρ b).coeff k = if l = k then b else 0 := by
  rw [mem_weightPiece_iff.1 hb, coeff_single, Finsupp.single_apply]

theorem coeff_apply_coeAddMonoidHom (x : DirectSum G fun l => weightPiece ρ l) (k : G) :
    (ρ (DirectSum.coeAddMonoidHom (fun l => weightPiece ρ l) x)).coeff k = (x k : B) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of l y =>
    rw [DirectSum.coeAddMonoidHom_of, coeff_of_mem_weightPiece y.2 k, DirectSum.of_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  | add x y hx hy =>
    rw [map_add, map_add, coeff_add, Finsupp.add_apply, hx, hy, DirectSum.add_apply, AddSubgroup.coe_add]

theorem isInternal_weightPiece (hε : IsCounital ρ) (hco : IsCoassociative ρ) : DirectSum.IsInternal (fun l => weightPiece ρ l) := by
  constructor
  · intro x y hxy
    ext k
    have h1 := coeff_apply_coeAddMonoidHom x k
    have h2 := coeff_apply_coeAddMonoidHom y k
    rw [hxy] at h1
    rw [← h1, h2]
  · intro b
    refine ⟨∑ l ∈ (ρ b).coeff.support, DirectSum.of (fun l => weightPiece ρ l) l ⟨(ρ b).coeff l, coeff_mem_weightPiece hco b l⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of]
    conv_rhs => rw [← sum_coeff_eq_of_isCounital hε b]
    rfl

noncomputable def gradedRingOfCoaction (hε : IsCounital ρ) (hco : IsCoassociative ρ) : GradedRing (fun l => weightPiece ρ l) :=
  { (isInternal_weightPiece hε hco).chooseDecomposition with
    one_mem := one_mem_weightPiece ρ
    mul_mem := fun _ _ _ _ ha hb => mul_mem_weightPiece ρ ha hb }

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
