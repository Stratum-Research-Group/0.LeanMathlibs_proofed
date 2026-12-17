import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleRename
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem equivMapDomain_symm_equivMapDomain {σ τ : Type} (e : τ ≃ σ) (d : τ →₀ ℕ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e d) = d := by
  ext a
  simp [Finsupp.equivMapDomain_apply]

theorem rescaleRenameMap_C (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (a : K) :
    rescaleRenameMap i T e (C a) = C (i a) := by
  classical
  ext d
  rw [coeff_rescaleRenameMap, coeff_C, coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp
  · have h2 : Finsupp.equivMapDomain e d ≠ 0 := fun h => hd (Finsupp.ext fun a => by
      simpa using DFunLike.congr_fun h (e a))
    simp [hd, h2]

theorem rescaleRenameMap_X (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (s : σ) :
    rescaleRenameMap i T e (X s) = C T * X (e.symm s) := by
  classical
  ext d
  rw [coeff_rescaleRenameMap, coeff_C_mul, coeff_X, coeff_X]
  by_cases hd : d = Finsupp.single (e.symm s) 1
  · subst hd
    simp [Finsupp.equivMapDomain_single, Finsupp.degree_single]
  · have h2 : Finsupp.equivMapDomain e d ≠ Finsupp.single s 1 := fun h => hd (by
      rw [← equivMapDomain_symm_equivMapDomain e d, h, Finsupp.equivMapDomain_single])
    simp [hd, h2]

theorem constantCoeff_rescaleRenameAlgHom (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (τ₀ : PowerSeriesHom k K σ)
    (hm : IsConstantCoeffSection τ₀) (f : K) : constantCoeff (rescaleRenameAlgHom i T e τ₀ f) = i f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaleRenameAlgHom]
  simp [coeff_zero_eq_constantCoeff_apply, hm f]

theorem rescaleRenameAlgHom_apply_of_translates (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (τ₀ : PowerSeriesHom k K σ) (x : σ → K)
    (ε : σ → Bool) (ht : Translates τ₀ x ε X 1) (b : Fin N) :
    rescaleRenameAlgHom i T e τ₀ (x (e b)) = if ε (e b) then C (i (x (e b))) * (1 + C T * X b)
      else C (i (x (e b))) + C T * X b := by
  rw [rescaleRenameAlgHom_apply, ht (e b)]
  split_ifs <;> simp [rescaleRenameMap_C, rescaleRenameMap_X, map_mul, map_add, map_one]

theorem generatesOverPthPowers_of_range_eq {ι ι' : Type} {x : ι → K} {y : ι' → K} (h : Set.range x = Set.range y)
    (hx : GeneratesOverPthPowers k x) : GeneratesOverPthPowers k y := by
  unfold GeneratesOverPthPowers at *
  rw [← h]
  exact hx

theorem range_sumElim_reindex {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (x : σ → K') (T : K') :
    Set.range (Sum.elim (fun a => x (e a)) (fun _ : Unit => T)) = Set.range (Sum.elim x (fun _ : Unit => T)) := by
  ext g
  constructor
  · rintro ⟨a | a, rfl⟩
    · exact ⟨Sum.inl (e a), rfl⟩
    · exact ⟨Sum.inr a, rfl⟩
  · rintro ⟨a | a, rfl⟩
    · exact ⟨Sum.inl (e.symm a), by simp⟩
    · exact ⟨Sum.inr a, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
