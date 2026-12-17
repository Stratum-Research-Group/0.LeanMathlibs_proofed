import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.WeightGermRelations
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.restrict_decompose {Y : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hok : g.IsGradedCover) {U W : Y.affineOpens} (hU : U ∈ g.St)
    (hW : W ∈ g.St) (hWU : W.1 ≤ U.1) [DirectSum.Decomposition (g.wt U)] [DirectSum.Decomposition (g.wt W)]
    (m : ℤ) (a : Γ(Y, U.1)) :
    Y.presheaf.map (homOfLE hWU).op (DirectSum.decompose (g.wt U) a m : Γ(Y, U.1)) =
      (DirectSum.decompose (g.wt W) (Y.presheaf.map (homOfLE hWU).op a) m : Γ(Y, W.1)) := by
  classical
  obtain ⟨-, -, -, hres, -⟩ := hok
  refine DirectSum.Decomposition.inductionOn (g.wt U) (motive := fun a => Y.presheaf.map (homOfLE hWU).op
    (DirectSum.decompose (g.wt U) a m : Γ(Y, U.1)) =
    (DirectSum.decompose (g.wt W) (Y.presheaf.map (homOfLE hWU).op a) m : Γ(Y, W.1))) ?_ ?_ ?_ a
  · simp
  · intro i b
    have hb' : Y.presheaf.map (homOfLE hWU).op (b : Γ(Y, U.1)) ∈ g.wt W i := hres U hU W hW hWU i b b.2
    by_cases him : i = m
    · subst him
      rw [DirectSum.decompose_of_mem_same _ b.2, DirectSum.decompose_of_mem_same _ hb']
    · rw [DirectSum.decompose_of_mem_ne _ b.2 him, DirectSum.decompose_of_mem_ne _ hb' him, map_zero]
  · intro a b ha hb
    simp only [DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add, ha, hb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.exists_common_denominator_relation {Y : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hok : g.IsGradedCover) {U0 : Y.affineOpens} (hU0 : U0 ∈ g.St)
    (hdom : IsDomain Γ(Y, U0.1)) {U' : Y.affineOpens} (hU' : U' ∈ g.St) (y : Y) (h0 : y ∈ U0.1) (h1 : y ∈ U'.1)
    (s : Γ(Y, U'.1)) :
    ∃ W ∈ g.St, y ∈ W.1 ∧ ∃ (hWU0 : W.1 ≤ U0.1) (hWU' : W.1 ≤ U'.1) (H A' : Γ(Y, U0.1)), H ≠ 0 ∧
      Y.presheaf.map (homOfLE hWU0).op H * Y.presheaf.map (homOfLE hWU').op s =
        Y.presheaf.map (homOfLE hWU0).op A' := by
  obtain ⟨-, hcov, -, -, -⟩ := hok
  obtain ⟨W, hW, hyW, hWU0, hWU'⟩ := hcov U0 hU0 U' hU' y h0 h1
  obtain ⟨h, hDW, hyD⟩ := U0.2.exists_basicOpen_le (V := W.1) ⟨y, hyW⟩ h0
  have hDU : Y.basicOpen h ≤ U0.1 := Y.basicOpen_le h
  have := U0.2.isLocalization_basicOpen h
  obtain ⟨⟨a0, ⟨_, n, rfl⟩⟩, ha0⟩ := IsLocalization.mk'_surjective (Submonoid.powers h)
    (Y.presheaf.map (homOfLE hDW).op (Y.presheaf.map (homOfLE hWU').op s))
  have hmk : Y.presheaf.map (homOfLE hDU).op (h ^ n) *
      Y.presheaf.map (homOfLE hDW).op (Y.presheaf.map (homOfLE hWU').op s) =
      Y.presheaf.map (homOfLE hDU).op a0 := by
    rw [← ha0]
    exact IsLocalization.mk'_spec' (M := Submonoid.powers h) (S := Γ(Y, Y.basicOpen h)) a0 ⟨h ^ n, n, rfl⟩
  obtain ⟨m, hm⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen Y W.2
    (Y.presheaf.map (homOfLE hWU0).op (h ^ n) * Y.presheaf.map (homOfLE hWU').op s -
      Y.presheaf.map (homOfLE hWU0).op a0) (Y.presheaf.map (homOfLE hWU0).op h) (by
    apply TopCat.Presheaf.section_ext Y.sheaf
    intro q hq
    have hqD : q ∈ Y.basicOpen h := by
      have e := Y.basicOpen_res h (homOfLE hWU0).op
      have hq' : q ∈ Y.basicOpen (Y.presheaf.map (homOfLE hWU0).op h) := hq
      rw [e] at hq'
      exact hq'.2
    have hg := congrArg (Y.presheaf.germ (Y.basicOpen h) q hqD) hmk
    simp only [map_mul, TopCat.Presheaf.germ_res_apply] at hg
    show Y.presheaf.germ _ q hq (Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op _) = Y.presheaf.germ _ q hq 0
    simp only [map_zero, map_sub, map_mul, TopCat.Presheaf.germ_res_apply]
    rw [hg, sub_self])
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Scheme.basicOpen_zero] at hyD
    exact hyD
  refine ⟨W, hW, hyW, hWU0, hWU', h ^ m * h ^ n, h ^ m * a0, mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ hh), ?_⟩
  rw [mul_sub, sub_eq_zero] at hm
  simp only [map_mul, map_pow] at hm ⊢
  rw [mul_assoc, hm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.exists_weight_germ_relation {Y : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hok : g.IsGradedCover) {U0 : Y.affineOpens} (hU0 : U0 ∈ g.St)
    (hdom : IsDomain Γ(Y, U0.1)) {U' : Y.affineOpens} (hU' : U' ∈ g.St) (y : Y) (h0 : y ∈ U0.1) (h1 : y ∈ U'.1)
    (l : ℤ) (s : Γ(Y, U'.1)) (hs : s ∈ g.wt U' l) :
    ∃ (d : ℤ) (a b : Γ(Y, U0.1)), a ∈ g.wt U0 (l + d) ∧ b ∈ g.wt U0 d ∧ b ≠ 0 ∧
      Y.presheaf.germ U'.1 y h1 s * Y.presheaf.germ U0.1 y h0 b = Y.presheaf.germ U0.1 y h0 a := by
  classical
  obtain ⟨W, hW, hyW, hWU0, hWU', H, A', hH, hrel⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.exists_common_denominator_relation g hok hU0 hdom hU' y h0 h1 s
  have hgr := hok.2.2.1
  have hres := hok.2.2.2.1
  letI : DirectSum.Decomposition (g.wt U0) := (hgr U0 hU0).1.chooseDecomposition
  letI : GradedRing (g.wt W) := { (hgr W hW).2, (hgr W hW).1.chooseDecomposition with }
  have hsW : Y.presheaf.map (homOfLE hWU').op s ∈ g.wt W l := hres U' hU' W hW hWU' l s hs
  obtain ⟨e, he⟩ : ∃ e, (DirectSum.decompose (g.wt U0) H e : Γ(Y, U0.1)) ≠ 0 := by
    by_contra hne
    push_neg at hne
    apply hH
    rw [← DirectSum.sum_support_decompose (g.wt U0) H]
    exact Finset.sum_eq_zero (fun i _ => hne i)
  refine ⟨e, (DirectSum.decompose (g.wt U0) A' (l + e) : Γ(Y, U0.1)),
    (DirectSum.decompose (g.wt U0) H e : Γ(Y, U0.1)), (DirectSum.decompose (g.wt U0) A' (l + e)).2,
    (DirectSum.decompose (g.wt U0) H e).2, he, ?_⟩
  have key : Y.presheaf.map (homOfLE hWU').op s *
      Y.presheaf.map (homOfLE hWU0).op (DirectSum.decompose (g.wt U0) H e : Γ(Y, U0.1)) =
      Y.presheaf.map (homOfLE hWU0).op (DirectSum.decompose (g.wt U0) A' (l + e) : Γ(Y, U0.1)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.restrict_decompose g hok hU0 hW hWU0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.restrict_decompose g hok hU0 hW hWU0, ← hrel,
      mul_comm (Y.presheaf.map (homOfLE hWU0).op H), DirectSum.coe_decompose_mul_add_of_left_mem (g.wt W) hsW]
  have hg := congrArg (Y.presheaf.germ W.1 y hyW) key
  simp only [map_mul, TopCat.Presheaf.germ_res_apply] at hg
  exact hg

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightedBlowupComparison.WeightGermRelations
