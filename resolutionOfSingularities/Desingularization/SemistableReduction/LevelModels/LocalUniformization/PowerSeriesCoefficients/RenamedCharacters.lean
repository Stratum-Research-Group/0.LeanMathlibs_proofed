import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorusGrading
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorusPresentationProperties
universe u

section
variable {n m : ℕ}

lemma rename_characterInt (e : Fin n ↪ Fin m) (l : Fin n → ℤ) (L : Fin m → ℤ)
    (h1 : ∀ a, L (e a) = l a) (h0 : ∀ b ∉ Set.range e, L b = 0) :
    rename e (characterInt l : MvPowerSeries (Fin n) ℤ) = (characterInt L : MvPowerSeries (Fin m) ℤ) := by
  have hu : ∀ a, Units.map (rename (R := ℤ) e).toMonoidHom (oneAddXUnit a) = oneAddXUnit (e a) :=
    fun a => Units.ext (by simp [oneAddXUnit_val, rename_X])
  have key : Units.map (rename (R := ℤ) e).toMonoidHom (characterInt l) = characterInt L := by
    rw [characterInt, characterInt, map_prod]
    simp only [map_zpow, hu]
    exact Fintype.prod_of_injective e e.injective _ _ (fun b hb => by rw [h0 b hb, zpow_zero])
      (fun a => by rw [h1])
  have := congrArg Units.val key
  simpa using this

lemma map_rename_character {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (e : Fin n ↪ Fin m)
    (l : Fin n → ℤ) (L : Fin m → ℤ) (h1 : ∀ a, L (e a) = l a) (h0 : ∀ b ∉ Set.range e, L b = 0) :
    map i (rename e (character R l)) = character S L := by
  ext d
  rw [coeff_map, coeff_character]
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d', rfl⟩ := hd
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, coeff_character, ← rename_characterInt e l L h1 h0,
      coeff_embDomain_rename, map_intCast]
  · rw [coeff_rename_eq_zero _ _ hd, ← rename_characterInt e l L h1 h0, coeff_rename_eq_zero _ _ hd]
    simp

lemma character_single {R : Type*} [CommRing R] (b : Fin n) :
    character R (Pi.single b 1 : Fin n → ℤ) = 1 + X b := by
  classical
  have : characterInt (Pi.single b 1 : Fin n → ℤ) = oneAddXUnit b := by
    rw [characterInt, Fintype.prod_eq_single b (fun c hc => by simp [hc])]
    simp
  rw [character, this, oneAddXUnit_val]
  simp

end

lemma coeff_map_rename_mem_image {σ τ : Type*} {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S) (e : σ ↪ τ)
    (F : MvPowerSeries σ R) (M : Set R) (h0 : (0 : R) ∈ M) (hF : ∀ d, coeff d F ∈ M) (d : τ →₀ ℕ) :
    coeff d (map i (rename e F)) ∈ i '' M := by
  rw [coeff_map]
  by_cases hd : d ∈ Set.range (Finsupp.mapDomain e)
  · obtain ⟨d', rfl⟩ := hd
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename]
    exact ⟨_, hF d', rfl⟩
  · rw [coeff_rename_eq_zero _ _ hd]
    exact ⟨0, h0, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTorusCompat
