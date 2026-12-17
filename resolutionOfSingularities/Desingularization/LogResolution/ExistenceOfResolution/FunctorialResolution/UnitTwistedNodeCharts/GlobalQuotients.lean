import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NonZeroDivisorGerms
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.GlobalQuotients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.restrict_restrict_of_top {F : Scheme.{u}} {W W' : F.Opens} (h : W' ≤ W) (y : Γ(F, ⊤)) :
    (F.presheaf.map (homOfLE h).op).hom ((F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom y) =
      (F.presheaf.map (homOfLE le_top : W' ⟶ ⊤).op).hom y := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_global_quotient_of_local_quotients {F : Scheme.{u}} (x y : Γ(F, ⊤))
    (hy : ∀ (W : F.Opens) (g : Γ(F, W)), (F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom y * g = 0 → g = 0)
    (hloc : ∀ pt : F, ∃ (W : F.Opens) (_ : pt ∈ W) (c : Γ(F, W)),
      (F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom x = c * (F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom y) :
    ∃ v : Γ(F, ⊤), x = v * y := by
  choose W hW c hc using hloc
  have hcomp : TopCat.Presheaf.IsCompatible F.sheaf.1 W c := by
    intro i j
    have e1 : (F.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op).hom y *
        (F.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op).hom (c i) =
        (F.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op).hom x := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.restrict_restrict_of_top (inf_le_left : W i ⊓ W j ≤ W i) y, ← map_mul, mul_comm _ (c i), ← hc i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.restrict_restrict_of_top]
    have e2 : (F.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op).hom y *
        (F.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op).hom (c j) =
        (F.presheaf.map (homOfLE le_top : W i ⊓ W j ⟶ ⊤).op).hom x := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.restrict_restrict_of_top (inf_le_right : W i ⊓ W j ≤ W j) y, ← map_mul, mul_comm _ (c j), ← hc j, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.restrict_restrict_of_top]
    have key := hy (W i ⊓ W j) ((F.presheaf.map (homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).op).hom (c i) -
      (F.presheaf.map (homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).op).hom (c j)) (by
        rw [mul_sub, e1, e2, sub_self])
    exact sub_eq_zero.mp key
  have hcov : (⊤ : F.Opens) ≤ iSup W := fun pt _ => Opens.mem_iSup.mpr ⟨pt, hW pt⟩
  obtain ⟨v0, hv, -⟩ := F.sheaf.existsUnique_gluing' W ⊤ (fun i => homOfLE le_top) hcov c hcomp
  let v : Γ(F, ⊤) := v0
  refine ⟨v, F.sheaf.eq_of_locally_eq' W ⊤ (fun i => homOfLE le_top) hcov _ _ (fun i => ?_)⟩
  change (F.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op).hom x =
    (F.presheaf.map (homOfLE le_top : W i ⟶ ⊤).op).hom (v * y)
  rw [map_mul, hc i]
  congr 1
  exact (hv i).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.GlobalQuotients
