import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TransferToModels
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.isHomogeneous_of_ideal_eq_mul {Y : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (A B C : Y.IdealSheafData) (hA : c.IsHomogeneousIdeal A) (hB : c.IsHomogeneousIdeal B)
    (hC : ∀ W : Y.affineOpens, C.ideal W = A.ideal W * B.ideal W) : c.IsHomogeneousIdeal C := by
  intro V hV g hg
  rw [hC] at hg ⊢
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro a ha b hb l
    classical
    rw [map_mul, AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    dsimp only
    split_ifs
    · exact Ideal.mul_mem_mul (hA V hV a ha i) (hB V hV b hb j)
    · exact zero_mem _
  · intro x y hx hy l
    show c.weightProjection V l (x + y) ∈ _
    rw [map_add]
    exact add_mem (hx l) (hy l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_transfers_of_restrict_stable_homogeneous {p : ℕ} [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionRestrictsToOpen.{u}) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionCoverStable.{u} p) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.RunIdealsHomogeneous.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionTransfersToModel.{u} p := by
  intro Tr κ E Er q t U hRH cW hcW hcWu hcWw
  obtain ⟨-, -, -, -, -, -, hRun⟩ := id hRH
  obtain ⟨-, -, -, -, -, -, -, hι, hιD, -, -, hI2, -, -⟩ := hRun
  obtain ⟨cV, hcV, hcVu, hcVI⟩ :=
    hR U.ι hι cW hcW (fun y => hS Tr κ E Er q t U hRH cW hcW hcWu _ ⟨y, rfl⟩)
  have hu : cV.IsWeightedOver Er q U.firstOpenToBase := hcVu p Er q U.firstTowerToBase hcWu
  obtain ⟨hKa, hKb⟩ := hK Tr κ E Er q t U hRH cV hcV hu
  refine ⟨cV, hcV, hu, ⟨?_, ?_, fun m => ?_⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.isHomogeneous_of_ideal_eq_mul cV _ _ _ hKa hKb hI2⟩
  · rw [hιD.1.2.1]
    exact hcVI _ hcWw.1
  · rw [hιD.2.1]
    exact hcVI _ hcWw.2.1
  · obtain ⟨Im, hIm, hsupp⟩ := hcWw.2.2 m
    refine ⟨Im.comap U.ι, hcVI _ hIm, ?_⟩
    rw [Scheme.IdealSheafData.support_comap, hιD.1.2.2 m, ← hsupp]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.TransferToModels
