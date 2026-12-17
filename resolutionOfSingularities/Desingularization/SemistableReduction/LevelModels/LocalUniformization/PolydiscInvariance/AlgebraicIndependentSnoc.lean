import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraicIndependentTail
open scoped BigOperators
open IntermediateField
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem algebraicIndependent_snoc {R : Type u} [CommRing R] [Algebra R K'] {j : ℕ} (x : Fin j → K') (u : K')
    (hx : AlgebraicIndependent R x) (hu : Transcendental (Algebra.adjoin R (Set.range x)) u) :
    AlgebraicIndependent R (Fin.snoc (α := fun _ => K') x u) := by
  have h := AlgebraicIndependent.option_iff.2 ⟨hx, hu⟩
  refine (algebraicIndependent_equiv' finSuccEquivLast ?_).2 h
  funext a
  refine Fin.lastCases ?_ (fun b => ?_) a
  · simp [finSuccEquivLast_last]
  · simp [finSuccEquivLast_castSucc]

theorem algebraicIndependent_map (i : K →ₐ[k] K') (K₀ : IntermediateField k K) {j : ℕ} (χ : Fin j → K)
    (hχ : AlgebraicIndependent K₀ χ) : AlgebraicIndependent (K₀.map i) (fun a => i (χ a)) := by
  have h := hχ.ringHom_of_comp_eq (f := ((IntermediateField.equivMap K₀ i : K₀ ≃ₐ[k] K₀.map i) : K₀ →+* K₀.map i))
    (g := (i : K →+* K')) (IntermediateField.equivMap K₀ i).surjective i.toRingHom.injective (by ext y; rfl)
  exact h

theorem transcendental_adjoin_of_le_fieldRange (i : K →ₐ[k] K') (u : K') (hu : Transcendental i.fieldRange u) (K₁ : IntermediateField k K')
    (hK : K₁ ≤ i.fieldRange) (s : Set K') (hs : s ⊆ i.fieldRange) : Transcendental (Algebra.adjoin K₁ s) u := by
  have mem : ∀ y ∈ Algebra.adjoin K₁ s, y ∈ i.fieldRange := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hs hx
    | algebraMap r => exact hK r.2
    | add x y _ _ hx hy => exact i.fieldRange.add_mem hx hy
    | mul x y _ _ hx hy => exact i.fieldRange.mul_mem hx hy
  let f : Algebra.adjoin K₁ s →+* i.fieldRange :=
    { toFun := fun y => ⟨y.1, mem y.1 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  rw [← algebraicIndependent_iff_transcendental] at hu ⊢
  refine AlgebraicIndependent.of_ringHom_of_comp_eq (f := f) (g := RingHom.id K') hu (fun a b hab => ?_) (by ext y; rfl)
  have h : (f a).1 = (f b).1 := congrArg Subtype.val hab
  exact Subtype.ext h

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsRatFuncLiftOfFirstVar
