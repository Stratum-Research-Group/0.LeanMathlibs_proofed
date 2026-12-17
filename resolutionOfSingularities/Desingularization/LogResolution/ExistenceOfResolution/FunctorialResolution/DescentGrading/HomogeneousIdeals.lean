import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_ideal_coeff_mem {Y : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (V : Y.affineOpens) {R : Type u} [CommRing R]
    (φ : R →+* Γ(Y, V.1)) (J : Ideal R) (hJ : ∀ a ∈ J, φ a ∈ c.weight V 0) :
    ∀ z ∈ Ideal.map φ J, ∀ m : ℤ, (c.coaction V z).coeff m ∈ Ideal.map φ J := by
  intro z hz
  refine Submodule.span_induction (p := fun z _ => ∀ m : ℤ, (c.coaction V z).coeff m ∈ Ideal.map φ J) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, ha, rfl⟩ m
    rw [hJ a ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
    split_ifs
    · exact Ideal.mem_map_of_mem φ ha
    · exact zero_mem _
  · intro m; simp
  · intro x y _ _ hx hy m
    show c.weightProjection V m (x + y) ∈ _
    rw [map_add]; exact add_mem (hx m) (hy m)
  · intro a x _ hx m
    classical
    rw [smul_eq_mul, map_mul, AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    dsimp only
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx j)
    · exact zero_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.pow_mul_coeff_mem_of_homogeneous {Y : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (V : Y.affineOpens) (T : Γ(Y, V.1)) (hT : T ∈ c.weight V 1)
    (J : Ideal Γ(Y, V.1)) (hJ : ∀ z ∈ J, ∀ m : ℤ, (c.coaction V z).coeff m ∈ J) (g : Γ(Y, V.1)) (k : ℕ)
    (hk : T ^ k * g ∈ J) (l : ℤ) : T ^ k * (c.coaction V g).coeff l ∈ J := by
  have h1 := hJ _ hk (k + l)
  have hTk : c.coaction V (T ^ k) = AddMonoidAlgebra.single ((k : ℤ) * 1) (T ^ k) := c.pow_mem_weight V hT k
  rw [map_mul, hTk, AddMonoidAlgebra.coeff_single_mul_apply] at h1
  convert h1 using 3
  ring

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.ideal_is_homogeneous_of_comap_affine {p : ℕ} [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.ComapIdealOnAffine.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.IdealHomogeneousUnderCoaction.{u} p := by
  intro Tr κ E Er q t U hH cW hcW hcWu V hV g hg l
  obtain ⟨-, -, hUp, -, -, -, hRun⟩ := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hIf⟩ := hRun
  have hEr : Er.I = E.I.comap q := hUp.1.2.2.2.1
  have hcW' := hcW
  obtain ⟨-, hc2, -, -, hc5, -⟩ := hcW'
  have H : ∀ V₃ ∈ cW.charts, ∀ (A : E.EE.affineOpens) (hA : V₃.1 ≤ U.secondTowerToBase ⁻¹ᵁ (q ⁻¹ᵁ A.1)),
      ∀ h ∈ U.Ifff.ideal V₃, (cW.coaction V₃ h).coeff l ∈ U.Ifff.ideal V₃ := by
    intro V₃ hV₃ A hA h hh
    rw [hIf] at hh ⊢
    obtain ⟨k, hk⟩ := hh
    refine ⟨k, ?_⟩
    have hJ : (Er.I.comap U.secondTowerToBase).ideal V₃ = Ideal.map ((U.secondTowerToBase ≫ q).appLE A.1 V₃.1 hA).hom (E.I.ideal A) := by
      rw [hEr, ← Scheme.IdealSheafData.comap_comp]; exact hC _ _ _ _ _ _ hA
    rw [hJ] at hk ⊢
    obtain ⟨hg0, hT, -⟩ := hcWu.2 A V₃ hV₃ hA
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.pow_mul_coeff_mem_of_homogeneous cW V₃ _ hT _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_ideal_coeff_mem cW V₃ _ _ fun a _ => ?_) h k hk l
    have e : ((U.secondTowerToBase ≫ q).appLE A.1 V₃.1 hA).hom a =
        (U.T2.level κ.L').2.V.presheaf.map (homOfLE hA).op (U.secondTowerToBase.app _ (q.app A.1 a)) := by
      simp [Scheme.Hom.appLE]
    rw [e]; exact hg0 a
  rw [← U.Ifff.ker_subschemeι_app V, RingHom.mem_ker]
  rw [← U.Ifff.ker_subschemeι_app V, RingHom.mem_ker] at hg
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq _ _ 0 fun y hy => ?_
  have hy' : U.Ifff.subschemeι y ∈ V.1 := hy
  obtain ⟨V'', hV'', A, -, hy'', hle''⟩ := hcWu.1 (U.Ifff.subschemeι y)
  obtain ⟨V₃, hV₃, hy3, h3V, h3''⟩ := hc2 V hV V'' hV'' _ hy' hy''
  have hO : U.Ifff.subschemeι ⁻¹ᵁ V₃.1 ≤ U.Ifff.subschemeι ⁻¹ᵁ V.1 := fun x hx => h3V hx
  refine ⟨U.Ifff.subschemeι ⁻¹ᵁ V₃.1, hO, hy3, ?_⟩
  have r := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le U.Ifff.subschemeι h3V hO le_rfl le_rfl x
  simp only [Scheme.Hom.appLE_eq_app] at r
  rw [map_zero, r, ← RingHom.mem_ker, U.Ifff.ker_subschemeι_app V₃, ← hc5 V hV V₃ hV₃ h3V]
  refine H V₃ hV₃ A (h3''.trans hle'') _ ?_
  rw [← U.Ifff.ker_subschemeι_app V₃, RingHom.mem_ker, ← r, hg, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.ComapIdealOnAffine.{u} := by
  intro X Y f I A V h
  exact _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f A V h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.ideal_is_homogeneous {p : ℕ} [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.IdealHomogeneousUnderCoaction.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.ideal_is_homogeneous_of_comap_affine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
