import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
universe u

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem isUnitIn_comap_iff (ι : K →ₐ[Λ] K') (R' : Subalgebra Λ K') (x : K) :
    IsUnitIn (R'.comap ι) x ↔ IsUnitIn R' (ι x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀, ne_eq, map_eq_zero]

noncomputable def restrict (ι : K →ₐ[Λ] K') (P' : UntiltPoint Vp Λ K' t) : UntiltPoint Vp Λ K t where
  ξ := P'.ξ
  dist := P'.dist
  R := P'.R.comap ι
  η := P'.η.comp (AlgHom.codRestrict (ι.comp (P'.R.comap ι).val) P'.R (fun x => x.2)).toRingHom
  ker := by
    intro x
    rw [RingHom.comp_apply, P'.ker, isUnitIn_comap_iff]
    rfl
  adm := fun i => by
    show untiltFieldNorm Vp P'.ξ (P'.η ((AlgHom.codRestrict (ι.comp (P'.R.comap ι).val) P'.R (fun x => x.2))
      (algebraMap Λ _ (t i)))) < 1
    rw [AlgHom.commutes]; exact P'.adm i
  bdd := fun c => by
    show untiltFieldNorm Vp P'.ξ (P'.η ((AlgHom.codRestrict (ι.comp (P'.R.comap ι).val) P'.R (fun x => x.2))
      (algebraMap Λ _ c))) ≤ 1
    rw [AlgHom.commutes]; exact P'.bdd c

theorem untiltRestrictsTo_restrict (ι : K →ₐ[Λ] K') (P' : UntiltPoint Vp Λ K' t) : UntiltRestrictsTo ι P' (restrict ι P') :=
  ⟨rfl, rfl, fun _ _ _ => rfl⟩

theorem restrict_seminorm (ι : K →ₐ[Λ] K') (P' : UntiltPoint Vp Λ K' t) (f : K) : (restrict ι P').seminorm f = P'.seminorm (ι f) := by
  unfold UntiltPoint.seminorm
  by_cases h : f ∈ (restrict ι P').R
  · have h' : ι f ∈ P'.R := h
    rw [dif_pos h, dif_pos h']
    rfl
  · have h' : ι f ∉ P'.R := h
    rw [dif_neg h, dif_neg h']

end

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem restrict_liesOver {P' : UntiltPoint Vp Λ K' t} {w' : LocalSeminorm Λ K'} {w : LocalSeminorm Λ K} (hP : P'.LiesOver w') (hw : w'.RestrictsTo w) :
    (restrict (IsScalarTower.toAlgHom Λ K K') P').LiesOver w := by
  refine ⟨?_, fun f => ?_⟩
  · rw [hw.1, hP.1]; rfl
  · rw [restrict_seminorm, hw.2 f, hP.2]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.BallSeminorm
