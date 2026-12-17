import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.TwistComponents
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations
universe u

section
variable {n m : ℕ}

lemma rename_characterUnitInt (e : Fin n ↪ Fin m) (l : Fin n → ℤ) (L : Fin m → ℤ)
    (h1 : ∀ a, L (e a) = l a) (h0 : ∀ b ∉ Set.range e, L b = 0) :
    rename e (characterUnitInt l : MvPowerSeries (Fin n) ℤ) = (characterUnitInt L : MvPowerSeries (Fin m) ℤ) := by
  have hu : ∀ a, Units.map (rename (R := ℤ) e).toMonoidHom (oneAddXUnit a) = oneAddXUnit (e a) :=
    fun a => Units.ext (by simp [coe_oneAddXUnit, rename_X])
  have key : Units.map (rename (R := ℤ) e).toMonoidHom (characterUnitInt l) = characterUnitInt L := by
    rw [characterUnitInt, characterUnitInt, map_prod]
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
    rw [← Finsupp.embDomain_eq_mapDomain, coeff_embDomain_rename, coeff_character, ← rename_characterUnitInt e l L h1 h0,
      coeff_embDomain_rename, map_intCast]
  · rw [coeff_rename_eq_zero _ _ hd, ← rename_characterUnitInt e l L h1 h0, coeff_rename_eq_zero _ _ hd]
    simp

lemma character_single {R : Type*} [CommRing R] (b : Fin n) :
    character R (Pi.single b 1 : Fin n → ℤ) = 1 + X b := by
  classical
  have : characterUnitInt (Pi.single b 1 : Fin n → ℤ) = oneAddXUnit b := by
    rw [characterUnitInt, Fintype.prod_eq_single b (fun c hc => by simp [hc])]
    simp
  rw [character, this, coe_oneAddXUnit]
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

end Desingularization.SemistableReduction.BallFamilies.CubeTorusCompatible
