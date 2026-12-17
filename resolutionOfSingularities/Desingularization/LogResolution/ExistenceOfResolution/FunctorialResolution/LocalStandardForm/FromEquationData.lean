import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.FromEquationData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.mem_maximalIdeal_of_cotangentClass_ne_zero {R : Type*} [CommRing R] [IsLocalRing R] {a : R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a ≠ 0) :
    a ∈ maximalIdeal R := by
  classical
  by_contra ha
  exact h (by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass, ha])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.localData_of_hasTransverseGenerators {V : Scheme.{u}} {ι : Type} {B : ι → Set V} {π I : V.IdealSheafData} {x : V}
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt V B π x) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGenerators V B I x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.HasAdaptedRegularParameters V B I x := by
  obtain ⟨hreg, m, z, hz, hdim, ⟨σ, hσ, hcol⟩, -, -⟩ := hG
  obtain ⟨c, W, e, hx, hI, hli⟩ := hE
  have hli' := hli m z σ ⟨hz, hdim, hσ, hcol⟩
  set w : {n : ι // x ∈ B n} ⊕ Fin c → V.presheaf.stalk x :=
    Sum.elim (fun n => z (σ n)) (fun i => V.presheaf.germ W.1 x hx (e i)) with hw_def
  have hw : ∀ k, w k ∈ maximalIdeal (V.presheaf.stalk x) :=
    fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.mem_maximalIdeal_of_cotangentClass_ne_zero (hli'.ne_zero k)
  have : IsNoetherianRing (V.presheaf.stalk x) := by have := hreg; infer_instance
  obtain ⟨z', ρ, hρ, hz'w, hspan⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.exists_generators_extending_independent z hz w hw hli'
  refine ⟨m, c, z', ρ ∘ Sum.inl, ρ ∘ Sum.inr, hspan, hdim, hρ.comp Sum.inl_injective,
    hρ.comp Sum.inr_injective, fun n i h => Sum.inl_ne_inr (hρ h), ?_, W, e, hx, hI, ?_⟩
  · intro n x' h
    rw [Function.comp_apply, hz'w (Sum.inl n)]
    exact hcol n x' h
  · intro i
    rw [Function.comp_apply, hz'w (Sum.inr i)]
    rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.isGoodAt_of_mem_support {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (x : X.V)
    (hx : x ∈ (X.π.support : Set X.V)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X.V X.B X.π x :=
  X.crs.2.2.2.2.2.2.2.2.2.2 x hx

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.local_standard_form_of_equation_data (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGeneratorsAlongCenters.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.AdaptedRegularParametersAtBoundary.{u} p :=
  fun Tr κ Er U hH x hI hπ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.localData_of_hasTransverseGenerators (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.isGoodAt_of_mem_support _ x hπ) (h Tr κ Er U hH x hI hπ)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.FromEquationData
