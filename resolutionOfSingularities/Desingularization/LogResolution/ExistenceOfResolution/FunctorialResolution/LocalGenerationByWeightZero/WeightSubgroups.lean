import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightZeroNeighborhoods
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightSubgroups
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DirectSum

universe u

section

section
variable {Y : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (P : Y.Opens)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup (l : ℤ) : AddSubgroup Γ(Y, P) where
  carrier := {t | ∀ U ∈ g.St, ∀ h : U.1 ≤ P, Y.presheaf.map (homOfLE h).op t ∈ g.wt U l}
  zero_mem' := fun U _ h => by rw [map_zero]; exact zero_mem _
  add_mem' := fun ha hb U hU h => by rw [map_add]; exact add_mem (ha U hU h) (hb U hU h)
  neg_mem' := fun ha U hU h => by rw [map_neg]; exact neg_mem (ha U hU h)

variable {g P}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup_gradedMonoid (hg : g.IsGradedCover) : SetLike.GradedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P) where
  one_mem := fun U hU h => by
    have := (hg.2.2.1 U hU).2
    rw [map_one]; exact SetLike.one_mem_graded _
  mul_mem := fun i j a b ha hb U hU h => by
    have := (hg.2.2.1 U hU).2
    rw [map_mul]; exact SetLike.mul_mem_graded (ha U hU h) (hb U hU h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup_isInternal (hg : g.IsGradedCover) (hP : IsAffineOpen P)
    (hcov : ∀ y ∈ P, ∃ U ∈ g.St, ∃ _ : U.1 ≤ P, y ∈ U.1)
    (hgen : ∀ t : Γ(Y, P), ∃ (n : ℕ) (c : Fin n → Γ(Y, P)) (d : Fin n → ℤ),
      (∀ k, c k ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P (d k)) ∧ t = ∑ k, c k) :
    DirectSum.IsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P) := by
  classical
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine DFinsupp.ext fun i => Subtype.ext ?_
    show ((x i : Γ(Y, P))) = 0
    rw [← Ideal.mem_bot, hP.mem_ideal_iff]
    intro y hy
    rw [Ideal.map_bot, Ideal.mem_bot]
    obtain ⟨U, hU, hUP, hyU⟩ := hcov y hy
    let ρ := (Y.presheaf.map (homOfLE hUP).op).hom
    have hint := (hg.2.2.1 U hU).1
    let f : ∀ l, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P l →+ g.wt U l := fun l =>
      { toFun := fun a => ⟨ρ a, a.2 U hU hUP⟩
        map_zero' := by ext; simp
        map_add' := by intros; ext; simp }
    have hcomm : ∀ z, DirectSum.coeAddMonoidHom (g.wt U) (DirectSum.map f z) =
        ρ (DirectSum.coeAddMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P) z) := by
      intro z
      induction z using DirectSum.induction_on with
      | zero => simp
      | of l a => simp [DirectSum.map_of, f]
      | add a b ha hb => simp only [map_add, ha, hb]
    have h0 : DirectSum.map f x = 0 := hint.1 (by rw [hcomm, hx, map_zero, map_zero])
    have h1 := congrArg (fun z => ((z i : g.wt U i) : Γ(Y, U.1))) h0
    simp only [DirectSum.map_apply, DirectSum.zero_apply, ZeroMemClass.coe_zero] at h1
    have h1' : Y.presheaf.map (homOfLE hUP).op (x i : Γ(Y, P)) = 0 := h1
    rw [← Y.presheaf.germ_res_apply (homOfLE hUP) y hyU, h1', map_zero]
  · intro t
    obtain ⟨n, c, d, hc, rfl⟩ := hgen t
    exact ⟨∑ k, DirectSum.of (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P l) (d k) ⟨c k, hc k⟩, by simp [map_sum]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.exists_homogeneous_basicOpen_le (hg : g.IsGradedCover) (hP : IsAffineOpen P) (hInt : DirectSum.IsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P)) (W : Y.affineOpens)
    (hW : W ∈ g.St) (hWP : W.1 ≤ P) (y : Y) (hy : y ∈ W.1) :
    ∃ (l : ℤ) (s : Γ(Y, P)), s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P l ∧ y ∈ Y.basicOpen s ∧ Y.basicOpen s ≤ W.1 := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P) hInt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup_gradedMonoid hg)
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt W) (hg.2.2.1 W hW).1 (hg.2.2.1 W hW).2
  have hρ : ∀ m a, a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P m → (Y.presheaf.map (homOfLE hWP).op).hom a ∈ g.wt W m :=
    fun m a ha => ha W hW hWP
  have hyP : y ∈ P := hWP hy
  let P0 := hP.primeIdealOf ⟨y, hyP⟩
  have hPx : hP.fromSpec P0 = y := hP.fromSpec_primeIdealOf _
  have hImg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage hP W.2 hWP P0).mp (hPx ▸ hy)
  obtain ⟨l, s, hs, hsP, hD⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_in_image (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.weightSubgroup g P) (g.wt W) _ hρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.hasLocalSections_restrict hP W.2 hWP) P0.asIdeal hImg
  refine ⟨l, s, hs, ?_, ?_⟩
  · rw [← hPx]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff hP s P0).mpr hsP
  · intro z hz
    have hzP : z ∈ P := Y.basicOpen_le s hz
    have hPz : hP.fromSpec (hP.primeIdealOf ⟨z, hzP⟩) = z := hP.fromSpec_primeIdealOf ⟨z, hzP⟩
    rw [← hPz] at hz ⊢
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage hP W.2 hWP _).mpr
      (hD _ (PrimeSpectrum.isPrime _) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff hP s _).mp hz))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalGenerationByWeightZero.WeightSubgroups
