import Desingularization.SemistableReduction.GoodModels.GluedChartSchemes.AwaySubalgebra

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
universe u
variable {k Ks : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field Ks] [Algebra k Ks]

noncomputable abbrev specMap {A C : Subalgebra vk.integer Ks} (h : A ≤ C) :
    Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom)

theorem specMap_refl {A : Subalgebra vk.integer Ks} (h : A ≤ A) : specMap h = 𝟙 _ := by
  rw [specMap, show CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom = 𝟙 (CommRingCat.of A) by
    ext x; rfl, Spec.map_id]

theorem specMap_trans {A B C : Subalgebra vk.integer Ks} (h1 : A ≤ B) (h2 : B ≤ C) :
    specMap (h1.trans h2) = specMap h2 ≫ specMap h1 := by
  rw [specMap, specMap, specMap, ← Spec.map_comp]
  congr 1

theorem specMap_apply_asIdeal {A C : Subalgebra vk.integer Ks} (h : A ≤ C) (x : Spec (CommRingCat.of C)) :
    (specMap h x).asIdeal = x.asIdeal.comap (Subalgebra.inclusion h) := rfl

theorem isOpenImmersion_specMap_of_fg {A C : Subalgebra vk.integer Ks} (h : A ≤ C) (hC : C.FG)
    (hloc : ∀ q : Ideal C, q.IsPrime → localizationAt C q ≤ localizationAt A (q.comap (Subalgebra.inclusion h))) :
    IsOpenImmersion (specMap h) := by
  apply IsOpenImmersion.of_forall_source_exists
  · intro x y hxy
    have e : x.asIdeal.comap (Subalgebra.inclusion h) = y.asIdeal.comap (Subalgebra.inclusion h) := by
      rw [← specMap_apply_asIdeal, ← specMap_apply_asIdeal, hxy]
    refine PrimeSpectrum.ext (eq_of_localizationAt_eq x.isPrime y.isPrime ?_)
    have hx := le_antisymm (hloc _ x.isPrime) (localizationAt_comap_le h)
    have hy := le_antisymm (hloc _ y.isPrime) (localizationAt_comap_le h)
    rw [hx, hy, e]
  · intro x
    haveI := x.isPrime
    obtain ⟨s, hs, hsub⟩ := exists_le_away_of_fg (Ideal.comap_isPrime (Subalgebra.inclusion h) x.asIdeal) hC ((_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts.le_localizationAt C _).trans (hloc _ x.isPrime))
    have hs0 : (s : Ks) ≠ 0 := coe_ne_zero_of_not_mem hs
    have hCD := le_away (B := C) (h s.2)
    have hAD := h.trans hCD
    have hinv := inv_mem_away (B := C) (h s.2) hs0
    have hD : ∀ z ∈ away C s (h s.2), ∃ n : ℕ, z * (s : Ks) ^ n ∈ A := fun z hz => by
      rw [away_eq_of_le_of_le_away h s.2 hsub] at hz; exact hz
    letI iC : Algebra C (away C s (h s.2)) := (Subalgebra.inclusion hCD).toRingHom.toAlgebra
    haveI := isLocalization_away (B := C) (h s.2) hs0
    letI iA : Algebra A (away C s (h s.2)) := (Subalgebra.inclusion hAD).toRingHom.toAlgebra
    haveI := isLocalization_away_of_le hAD s.2 hs0 hinv hD
    refine ⟨Spec (CommRingCat.of (away C s (h s.2))), specMap hCD,
      IsOpenImmersion.of_isLocalization (⟨s, h s.2⟩ : C), ?_, ?_⟩
    · show x ∈ Set.range (specMap hCD)
      have := PrimeSpectrum.localization_away_comap_range (away C s (h s.2)) (⟨s, h s.2⟩ : C)
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap C (away C s (h s.2))))
      rw [this]
      exact hs
    · have e : specMap hCD ≫ specMap h = Spec.map (CommRingCat.ofHom (algebraMap A (away C s (h s.2)))) := by
        rw [← Spec.map_comp]; rfl
      rw [e]
      exact IsOpenImmersion.of_isLocalization (⟨s, s.2⟩ : A)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.GluedCharts
