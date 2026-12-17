import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.InducedChangeOfParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem commuteUpToSubstitution_of_inducesPresentation (hRLev : ResidueMapPreservesLargeFieldOfDefinition vk) (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') (p q : LocalPresentation vk K) (p' q' : LocalPresentation vk K')
    (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K') : Function.Surjective ρ → IsPoint ξ → R ≤ ξ → residueImage ρ R ≤ R' →
    InducesPresentation ξ ρ p p' → InducesPresentation ξ ρ q q' → CommuteUpToSubstitution R p q → CommuteUpToSubstitution R' p' q' := by
  intro hs hpt hR hR' hp hq hc
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  rcases q with ⟨M, υ, j0, U, η, fU⟩
  rcases q' with ⟨M', υ', j0', U', η', fU'⟩
  obtain ⟨hN, -⟩ := id hp
  obtain ⟨hM, -⟩ := id hq
  subst hN hM
  rw [inducesPresentation_mk_iff] at hp hq
  obtain ⟨-, -, hp⟩ := hp
  obtain ⟨-, -, hq⟩ := hq
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  have hgξ : ∀ i, HasCoeffsIn (ξ : Set K) (g i) := fun i d => hR ((hg1 i).2.1 d)
  let gξ : Fin M' → MvPowerSeries (Fin N' ⊕ Fin M') ξ := fun i => liftToSubalgebra (hgξ i)
  have hg0 : ∀ i, constantCoeff (gξ i) = 0 := fun i =>
    constantCoeff_liftToSubalgebra_eq_zero _ (by rw [← coeff_zero_eq_constantCoeff_apply]; exact hg2 i 0 (by simp))
  let S : Fin N' ⊕ Fin M' → MvPowerSeries (Fin N' ⊕ Fin M') ξ := Sum.elim (fun i => X (Sum.inl i)) gξ
  have hS0 : ∀ s, constantCoeff (S s) = 0 := by
    intro s; cases s with
    | inl i => simp [S]
    | inr i => simpa [S] using hg0 i
  have hSv : (fun s => map ξ.val.toRingHom (S s)) = Sum.elim (fun i => X (Sum.inl i)) g := by
    funext s; cases s with
    | inl i => simp [S]
    | inr i => exact map_liftToSubalgebra _
  have hSr : (fun s => map ρ.toRingHom (S s)) =
      Sum.elim (fun i => X (Sum.inl i)) (fun i => map ρ.toRingHom (gξ i)) := by
    funext s; cases s with
    | inl i => simp [S]
    | inr i => rfl
  refine ⟨fun i => map ρ.toRingHom (gξ i), fun i => ⟨hasCoeffsInFieldOfDefinition_map_liftToSubalgebra hRLev (isResidueMap_of_isPoint_of_surjective hpt hs) hpt _ (hg1 i).1,
    hasCoeffsIn_map_liftToSubalgebra ρ hR' _ (hg1 i).2.1, fun d hd => ?_⟩,
    fun i d hd => ?_, fun x => ?_⟩
  · have h : coeff d (gξ i) = coeff d (X (Sum.inr i)) := Subtype.ext (by
      rw [coeff_liftToSubalgebra]
      show coeff d (g i) = ((coeff d (X (Sum.inr i) : MvPowerSeries (Fin N' ⊕ Fin M') ξ) : ξ) : K)
      rw [(hg1 i).2.2 d hd, coeff_X, coeff_X]
      split_ifs <;> simp)
    rw [coeff_map, h, ← coeff_map, map_X]
  · have h : coeff d (gξ i) = 0 := Subtype.ext (by rw [coeff_liftToSubalgebra]; exact hg2 i d hd)
    rw [coeff_map, h, map_zero]
  · obtain ⟨f, rfl⟩ := hs x
    obtain ⟨H1, h11, h12⟩ := (hq.composeExpansions hp).exists_mvPowerSeries_map_eq f
    obtain ⟨H2, h21, h22⟩ := (hp.composeExpansions hq).exists_mvPowerSeries_map_eq f
    have key : (fun d => H1 (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) :
        MvPowerSeries (Fin N' ⊕ Fin M') ξ) = subst S H2 := map_val_injective ξ _ (by
      rw [map_subst _ S hS0, h21, hSv]
      have := hg3 f
      dsimp only at this
      rw [← this, ← h11]
      rfl)
    show (fun d => composeExpansions υ' τ' (ρ f) (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) fun i => map ρ.toRingHom (gξ i)) (composeExpansions τ' υ' (ρ f))
    rw [← h12, ← h22, ← hSr, ← map_subst _ S hS0, ← key]
    rfl

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.InducedPresentationProperties
