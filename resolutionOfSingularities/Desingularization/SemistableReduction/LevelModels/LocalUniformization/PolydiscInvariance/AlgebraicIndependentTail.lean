import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RatFuncLift
open IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
universe u
variable {k K' : Type u} [Field k] [Field K'] [Algebra k K']

theorem algebraicIndependent_tail_adjoin_head {F : Type u} [Field F] [Algebra F K'] {s : ℕ} (v : Fin (s + 1) → K')
    (hv : AlgebraicIndependent F v) :
    AlgebraicIndependent (Algebra.adjoin F (v '' {0})) (fun b : Fin s => v b.succ) := by
  have h1 : AlgebraicIndepOn (Algebra.adjoin F (v '' ({0} : Set (Fin (s + 1))))) v
      ({0} : Set (Fin (s + 1)))ᶜ :=
    ((AlgebraicIndependent.iff_adjoin_image _).1 hv).2
  exact h1.comp
    (fun b : Fin s => (⟨b.succ, Fin.succ_ne_zero b⟩ : (({0} : Set (Fin (s + 1)))ᶜ : Set _)))
    (fun _ _ hab => Fin.succ_injective _ (congrArg Subtype.val hab))

theorem algebraicIndependent_tail_intermediateFieldAdjoin_head {F : Type u} [Field F] [Algebra F K'] {s : ℕ} (v : Fin (s + 1) → K')
    (hv : AlgebraicIndependent F v) :
    AlgebraicIndependent (IntermediateField.adjoin F (v '' {0})) (fun b : Fin s => v b.succ) :=
  IntermediateField.algebraicIndependent_adjoin_iff.2 (algebraicIndependent_tail_adjoin_head v hv)

theorem algebraicIndependent_of_subset_base {F : Type u} [Field F] [Algebra F K'] (L1 : IntermediateField F K')
    (L2 : IntermediateField k K')
    (h : ∀ y ∈ L2, y ∈ L1) {ι : Type} (x : ι → K') (hx : AlgebraicIndependent L1 x) :
    AlgebraicIndependent L2 x := by
  let φ : L2 →+* L1 :=
    { toFun := fun y => ⟨y.1, h y.1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra L2 L1 := φ.toAlgebra
  have : IsScalarTower L2 L1 K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact AlgebraicIndependent.restrictScalars (R := L2) (K := L1) (fun a b hab => by
    have e : (φ a).1 = (φ b).1 := congrArg Subtype.val (show φ a = φ b from hab)
    exact Subtype.ext e) hx

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
