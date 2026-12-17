import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PthPowerGenerationSum
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isGroupLaw_ball_expansion (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k K σ) (hv : IsAlgIndepGenerators i ![T]) (hm : IsConstantCoeffSection τ₀) (ht : Translates τ₀ x ε X 1) (hs : GeneratesOverPthPowers k x) :
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  obtain ⟨τ, hτm, hτi, hτv⟩ := hB.ext i ![T] (rescaleRenameAlgHom i T e τ₀) (fun _ => C T) hv.1 hv.2
    (constantCoeff_rescaleRenameAlgHom i T e τ₀ hm) (by intro a; rw [Fin.fin_one_eq_zero a]; simp)
  have hTT : τ T = C T := by simpa using hτv 0
  let p : LocalPresentation k K' := ⟨Fintype.card σ, τ, hτm, T, fun a => ε (e a), hTT⟩
  have htr : Translates p.τ (fun a => i (x (e a))) (fun a => ε (e a)) X T := fun b => by
    show τ (i (x (e b))) = _
    rw [hτi]
    exact rescaleRenameAlgHom_apply_of_translates i T e τ₀ x ε ht b
  refine ⟨p, e, ⟨rfl, htr⟩, fun a => rfl, ?_⟩
  exact hB.grp p (fun a => i (x (e a))) (fun _ : Unit => T)
    (generatesOverPthPowers_of_range_eq (range_sumElim_reindex e (fun a => i (x a)) T).symm (generatesOverPthPowers_sumElim i T x hv hs)) htr (fun _ => hTT)

theorem expansion_comp_eq_rescaleRenameAlgHom (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ) (hm : IsConstantCoeffSection τ₀) (ht : Translates τ₀ x ε X 1)
    (hs : GeneratesOverPthPowers k x) (hb : IsBallTranslation i x ε T p e) : p.τ.comp (i.restrictScalars (⊥ : Subfield k)) = rescaleRenameAlgHom i T e τ₀ := by
  refine hB.uniq x (p.τ.comp (i.restrictScalars (⊥ : Subfield k))) (rescaleRenameAlgHom i T e τ₀) hs (fun f => ?_) (fun a => ?_)
  · rw [AlgHom.comp_apply, p.id0, constantCoeff_rescaleRenameAlgHom i T e τ₀ hm]
    rfl
  · show p.τ (i (x a)) = _
    have h1 := hb.2 (e.symm a)
    have h2 := rescaleRenameAlgHom_apply_of_translates i T e τ₀ x ε ht (e.symm a)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2]

theorem coeff_expansion_eq_pow_degree_mul (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ) (hm : IsConstantCoeffSection τ₀) (ht : Translates τ₀ x ε X 1)
    (hs : GeneratesOverPthPowers k x) (hb : IsBallTranslation i x ε T p e) (f : K) (d : Fin p.N →₀ ℕ) :
    coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have h := expansion_comp_eq_rescaleRenameAlgHom hB i T x ε τ₀ p e hm ht hs hb
  rw [← coeff_rescaleRenameAlgHom i T e τ₀ f d, ← h, AlgHom.comp_apply]
  rfl

theorem isBallPresentation_iff_exists_isBallTranslation (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K) (y : Subalgebra k K) (p : LocalPresentation k K') :
    IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) T p e := by
  constructor
  · rintro ⟨hT, -, c, e', he, hy, hW⟩
    refine ⟨c, e'.symm, hT, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := e'.surjective a
    simp only [Equiv.symm_apply_apply]
    rcases s with j | j | j <;> simp [logCoords, logCoordFlags, he, hy, hW]
  · rintro ⟨c, e, hT, htr⟩
    refine ⟨hT, fun a => ?_, c, e.symm, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · rw [Fin.fin_one_eq_zero a]
      simp only [Matrix.cons_val_zero]
      rw [← hT]
      exact p.apply_radius
    · simpa [logCoords, logCoordFlags] using htr (e.symm (Sum.inl a))
    · simpa [logCoords, logCoordFlags] using htr (e.symm (Sum.inr (Sum.inl a)))
    · simpa [logCoords, logCoordFlags] using htr (e.symm (Sum.inr (Sum.inr a)))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
