import Foliation.Curves.GlobalStep.StandardValuationFacts
import Foliation.Curves.GlobalStep.IntegralClosureInExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem exists_mul_integral_of_integral_localizationAt (A : Subalgebra k K) (p : Ideal A) [hp : p.IsPrime] {z : L}
    (hz : z ∈ (integralClosureInField (localizationAt A p) : Set L)) :
    ∃ s : A, s ∉ p ∧ algebraMap K L (s : K) * z ∈ (integralClosureInField A : Set L) := by
  rw [integralClosureInField_eq_setOf_isIntegral] at hz ⊢
  let R := localizationAt A p
  let _ : Algebra A R := (Subalgebra.inclusion (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p)).toRingHom.toAlgebra
  have : IsLocalization.AtPrime R p := Localizations.isLocalizationAtPrime_localizationAt hp (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p)
  have : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨⟨s, hs⟩, hsz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl z hz
  have he : (⟨s, hs⟩ : p.primeCompl) • z = algebraMap K L (s : K) * z := by
    rw [Submonoid.smul_def, Algebra.smul_def]; rfl
  rw [he] at hsz
  exact ⟨s, hs, hsz⟩

end

open GlobalStep in
theorem normalisationLocalisationsEssFiniteType : NormalisationLocalisationsEssFiniteType := by
  intro k K L _ _ _ _ _ _ _ _ _ R hR Ot hOt M hM
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  have hOt' : ∀ z : L, z ∈ Ot ↔ z ∈ (integralClosureInField (localizationAt A p) : Set L) := fun z => by
    rw [← SetLike.mem_coe, hOt]; rfl
  have : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq (fun c => IsScalarTower.algebraMap_apply k K L c)
  let A' : Subalgebra k L := (integralClosure A L).restrictScalars k
  have hA'set : (A' : Set L) = integralClosureInField A := by
    rw [integralClosureInField_eq_setOf_isIntegral]; ext x; exact mem_integralClosure_iff _ _
  have hA'chart : IsAffineChart A' := isChart_of_coe_eq_integralClosureInField hA A' hA'set
  have hmemA' : ∀ z : L, z ∈ A' ↔ z ∈ (integralClosureInField A : Set L) := fun z => by
    rw [← SetLike.mem_coe, hA'set]
  have hA'Ot : A' ≤ Ot := by
    intro z hz
    obtain ⟨f, hf, hc, he⟩ := (hmemA' z).1 hz
    exact (hOt' z).2 ⟨f, hf, fun j => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p (hc j), he⟩
  have hMp : M.IsPrime := hM.isPrime
  let ι : A' →+* Ot := (Subalgebra.inclusion hA'Ot).toRingHom
  let q : Ideal A' := M.comap ι
  have hq : q.IsPrime := Ideal.comap_isPrime ι M

  have hsOt : ∀ s : A, s ∉ p → algebraMap K L (s : K) ∈ Ot := fun s _ =>
    (hOt' _).2 (algebraMap_mem_integralClosureInField' (localizationAt A p) (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt A p s.2))
  have hsA' : ∀ s : A, algebraMap K L (s : K) ∈ A' := fun s =>
    (hmemA' _).2 (algebraMap_mem_integralClosureInField' A s.2)
  have hs0 : ∀ s : A, s ∉ p → (s : K) ≠ 0 := fun s hs h =>
    hs ((show s = 0 from Subtype.ext h) ▸ p.zero_mem)
  have hsM : ∀ (s : A) (hs : s ∉ p), (⟨algebraMap K L (s : K), hsOt s hs⟩ : Ot) ∉ M := by
    intro s hs hsm
    have hinv : algebraMap K L ((s : K)⁻¹) ∈ Ot :=
      (hOt' _).2 (algebraMap_mem_integralClosureInField' (localizationAt A p) (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt hs).2.2)
    have h1 : (⟨algebraMap K L ((s : K)⁻¹), hinv⟩ : Ot) * ⟨algebraMap K L (s : K), hsOt s hs⟩ = 1 := by
      apply Subtype.ext
      change algebraMap K L ((s : K)⁻¹) * algebraMap K L (s : K) = 1
      rw [← map_mul, inv_mul_cancel₀ (hs0 s hs), map_one]
    exact hMp.ne_top ((Ideal.eq_top_iff_one M).2 (h1 ▸ M.mul_mem_left _ hsm))

  have hfrac : ∀ z ∈ Ot, ∃ s : A, s ∉ p ∧ algebraMap K L (s : K) * z ∈ A' := by
    intro z hz
    obtain ⟨s, hs, hsz⟩ := exists_mul_integral_of_integral_localizationAt A p ((hOt' z).1 hz)
    exact ⟨s, hs, (hmemA' _).2 hsz⟩
  have heq : localizationAt Ot M = localizationAt A' q := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro z hz
        obtain ⟨s, hs, hsz⟩ := hfrac z hz
        refine (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq).2 ⟨⟨_, hsz⟩, ⟨_, hsA' s⟩, fun h => hsM s hs h, ?_⟩
        change z = algebraMap K L (s : K) * z / algebraMap K L (s : K)
        have : algebraMap K L (s : K) ≠ 0 := (map_ne_zero _).2 (hs0 s hs)
        field_simp
      · rintro x ⟨b, hb, rfl⟩
        obtain ⟨s, hs, hsz⟩ := hfrac b b.2
        have hbs : (⟨_, hsz⟩ : A') ∉ q := by
          intro h
          have h' : (⟨algebraMap K L (s : K), hsOt s hs⟩ : Ot) * b ∈ M := h
          rcases hMp.mem_or_mem h' with h2 | h2
          · exact hsM s hs h2
          · exact hb h2
        refine (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_localizationAt_iff hq).2 ⟨⟨_, hsA' s⟩, ⟨_, hsz⟩, hbs, ?_⟩
        change (b : L)⁻¹ = algebraMap K L (s : K) / (algebraMap K L (s : K) * b)
        have : algebraMap K L (s : K) ≠ 0 := (map_ne_zero _).2 (hs0 s hs)
        have hb0 : (b : L) ≠ 0 := fun h => hb ((show b = 0 from Subtype.ext h) ▸ M.zero_mem)
        field_simp
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro z hz
        exact Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.le_localizationAt Ot M (hA'Ot hz)
      · rintro x ⟨b, hb, rfl⟩
        have hb' : (⟨(b : L), hA'Ot b.2⟩ : Ot) ∉ M := hb
        exact (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt hb').2.2
  have hpt : IsPoint (localizationAt A' q) := ⟨A', hA'chart, q, hq, rfl⟩
  rw [heq]
  exact (Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt).2.2.2.2.2.2

end Foliation.Curves.GlobalStep
