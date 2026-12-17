import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RescaledQuotientSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
universe u
variable {k : Type u} [Field k]

section
open IntermediateField
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_sumElim_of_isAlgIndepGenerators (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (hv : IsAlgIndepGenerators i ![T]) (hs : GeneratesOverPthPowers k x) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  unfold GeneratesOverPthPowers at hs ⊢
  refine Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.top_of_adjoin_eq_top i hs hv.2 ?_ ?_
  · rintro _ ⟨a, rfl⟩; exact ⟨Sum.inl a, rfl⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨Sum.inr (), by rw [Fin.fin_one_eq_zero a]; rfl⟩

end

theorem isAlgIndepGenerators_singleton_of_adjoin_eq_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {T : K'}
    (h1 : AlgebraicIndependent i.fieldRange (fun _ : Unit => T))
    (h2 : IntermediateField.adjoin k (Set.range i ∪ Set.range (fun _ : Unit => T)) = ⊤) : IsAlgIndepGenerators i ![T] := by
  have hr : Set.range ![T] = Set.range (fun _ : Unit => T) := by
    ext x; simp [Set.range_const]
  refine ⟨?_, by rw [hr]; exact h2⟩
  have : (![T] : Fin 1 → K') = (fun _ : Unit => T) ∘ (fun _ : Fin 1 => ()) := by
    funext a; fin_cases a; rfl
  rw [this]
  exact h1.comp _ (fun a b _ => Subsingleton.elim a b)

theorem expansion_map_eq_rescaleRenameAlgHom (hB : PowerSeriesHomExtensionLaws k) (hSep : BirationalSubalgebras.LogCharts.LogCoordIsPBasis k) {K K' : Type u} [Field K] [Algebra k K] [Field K']
    [Algebra k K'] (i : K →ₐ[k] K') (T : K') {π : IdealSheaf k K} {y : Subalgebra k K} (hy : BirationalSubalgebras.IsPoint y)
    (C₂ : LogCoordinates y (π y)) (τ₂ : PowerSeriesHom k K (Fin C₂.r ⊕ Fin C₂.c ⊕ Fin C₂.d)) (hm₂ : IsConstantCoeffSection τ₂) (hT₂ : IsLogTaylorTranslation C₂ 1 τ₂)
    (q : LocalPresentation k K') (e₂ : (Fin C₂.r ⊕ Fin C₂.c ⊕ Fin C₂.d) ≃ Fin q.N)
    (he : ∀ a, q.τ (i (C₂.e a)) = C (i (C₂.e a)) * (1 + C T * X (e₂ (Sum.inl a))))
    (hyc : ∀ a, q.τ (i (C₂.y a)) = C (i (C₂.y a)) + C T * X (e₂ (Sum.inr (Sum.inl a))))
    (hW : ∀ a, q.τ (i (C₂.W a)) = C (i (C₂.W a)) + C T * X (e₂ (Sum.inr (Sum.inr a)))) :
    ∀ f, q.τ (i f) = BallTranslations.rescaleRenameAlgHom i T e₂.symm τ₂ f := by
  have hsep : GeneratesOverPthPowers k (coordinates C₂) := by
    apply BallTranslations.generatesOverPthPowers_of_range_eq _ (TaylorSubstitutionOfLogSubmersive.coordinates_separablyGenerate hSep hy C₂)
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  have h := hB.uniq (coordinates C₂) (q.τ.comp (i.restrictScalars (⊥ : Subfield k))) (BallTranslations.rescaleRenameAlgHom i T e₂.symm τ₂) hsep
    (fun f => by rw [AlgHom.comp_apply, q.id0, BallTranslations.constantCoeff_rescaleRenameAlgHom i T e₂.symm τ₂ hm₂]; rfl)
    (fun a => by
      have hx := BallTranslations.rescaleRenameAlgHom_apply_of_translates i T e₂.symm τ₂ (coordinates C₂) (isMonomialCoordinate C₂) (shiftsCoordinates_of_isLogTaylor C₂ τ₂ hT₂) (e₂ a)
      simp only [Equiv.symm_apply_apply] at hx
      rw [AlgHom.comp_apply, hx]
      rcases a with a | a | a
      · simpa [coordinates, isMonomialCoordinate] using he a
      · simpa [coordinates, isMonomialCoordinate] using hyc a
      · simpa [coordinates, isMonomialCoordinate] using hW a)
  intro f
  exact congrArg (fun φ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin q.N) K' => φ f) h

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
