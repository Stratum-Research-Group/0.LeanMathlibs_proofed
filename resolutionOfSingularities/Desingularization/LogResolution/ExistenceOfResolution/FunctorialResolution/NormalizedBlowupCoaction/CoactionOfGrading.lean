import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.Coaction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOfGrading
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_single_eq_ite {R : Type u} [CommRing R] (m l : ℤ) (a : R) :
    (AddMonoidAlgebra.single m a : LaurentPolynomial R).coeff l = if m = l then a else 0 := by
  classical
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_apply

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_sum_single {R : Type u} [CommRing R] (S : Finset ℤ) (y : ℤ → R) (l : ℤ) :
    (∑ m ∈ S, (AddMonoidAlgebra.single m (y m) : LaurentPolynomial R)).coeff l = if l ∈ S then y l else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_single_eq_ite]
    by_cases h : l = a
    · subst h
      simp [ha]
    · rw [if_neg (Ne.symm h)]
      simp [Finset.mem_insert, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.eq_sum_coeff_of_counit {A : Type u} [CommRing A] (ρA : A →+* LaurentPolynomial A)
    (hcu : ∀ a, (ρA a).coeff.sum (fun _ x => x) = a) (a : A) :
    a = ∑ m ∈ (ρA a).coeff.support, (ρA a).coeff m := by
  conv_lhs => rw [← hcu a]
  rfl

section
variable {W : Scheme.{u}} (gW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading W) (hg : gW.IsGradedCover)

@[reducible] noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading {U : W.affineOpens} (hU : U ∈ gW.St) : GradedRing (gW.wt U) :=
  { (hg.2.2.1 U hU).2, (hg.2.2.1 U hU).1.chooseDecomposition with }

open Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap (U : W.affineOpens) : Γ(W, U.1) →+* LaurentPolynomial Γ(W, U.1) :=
  if hU : U ∈ gW.St then @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction _ _ (gW.wt U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading gW hg hU) else LaurentPolynomial.C

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W := ⟨gW.St, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg⟩

variable {gW}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_eq {U : W.affineOpens} (hU : U ∈ gW.St) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg U = @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction _ _ (gW.wt U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading gW hg hU) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap
  rw [dif_pos hU]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_of_mem {U : W.affineOpens} (hU : U ∈ gW.St) {f : Γ(W, U.1)} {l : ℤ} (hf : f ∈ gW.wt U l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg U f = AddMonoidAlgebra.single l f := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_eq hg hU]
  exact @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_of_mem _ _ (gW.wt U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading gW hg hU) f l hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_of_coactionMap_eq_single {U : W.affineOpens} (hU : U ∈ gW.St) {f : Γ(W, U.1)} {l : ℤ}
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg U f = AddMonoidAlgebra.single l f) : f ∈ gW.wt U l := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_eq hg hU] at hf
  exact @_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.mem_of_coaction _ _ (gW.wt U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading gW hg hU) f l hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_mem {U : W.affineOpens} (hU : U ∈ gW.St) (f : Γ(W, U.1)) (l : ℤ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg U f).coeff l ∈ gW.wt U l := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading gW hg hU
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_eq hg hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_coeff]
  exact (DirectSum.decompose (gW.wt U) f l).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_counit {U : W.affineOpens} (hU : U ∈ gW.St) (f : Γ(W, U.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg U f).coeff.sum (fun _ a => a) = f := by
  letI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.gradedRingOfGrading gW hg hU
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_eq hg hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coaction_apply]
  have key : ∀ x : DirectSum ℤ (fun i => gW.wt U i),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum (gW.wt U) x).coeff.sum (fun _ a => a) = (DirectSum.decompose (gW.wt U)).symm x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.coactionOfDirectSum, DirectSum.toSemiring_of, DirectSum.decompose_symm_of]
      show (AddMonoidAlgebra.single i (y : Γ(W, U.1))).coeff.sum (fun _ a => a) = _
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index rfl]
    | add x y hx hy =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hy,
        DirectSum.decompose_symm_add]
  rw [key, Equiv.symm_apply_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_transfer {A : Type u} [CommRing A] (ρA : A →+* LaurentPolynomial A)
    (hcu : ∀ a, (ρA a).coeff.sum (fun _ x => x) = a)
    (hca : ∀ a l, ρA ((ρA a).coeff l) = AddMonoidAlgebra.single l ((ρA a).coeff l))
    {V : W.affineOpens} (hV : V ∈ gW.St) (ψ : A →+ Γ(W, V.1))
    (hψ : ∀ a m, ρA a = AddMonoidAlgebra.single m a → ψ a ∈ gW.wt V m) (a : A) (l : ℤ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg V (ψ a)).coeff l = ψ ((ρA a).coeff l) := by
  classical
  conv_lhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.eq_sum_coeff_of_counit ρA hcu a, map_sum, map_sum]
  rw [Finset.sum_congr rfl (fun m _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_of_mem hg hV (hψ _ m (hca a m))), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_sum_single]
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOfGrading
