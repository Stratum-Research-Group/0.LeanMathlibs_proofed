import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncAtAway
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem mul_mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {r y : K} (hr : r ∈ R) (hy : y ∈ spanIn R T) :
    r * y ∈ spanIn R T := by
  unfold spanIn at hy ⊢
  have e : r * y = (⟨r, hr⟩ : R) • y := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hy

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {a x : K} (ha : a ∈ O) (hx : x ∈ nonUnitsIn O) :
    a * x ∈ nonUnitsIn O := by
  have hB := chartAxioms_of_isNoetherianRing k
  have hL := (hB.val hO).1
  rw [← hB.nonU_add hL]
  exact mul_mem_spanIn_of_mem ha (Submodule.subset_span hx)

theorem exists_away_forall_not_le_of_not_le {A R O : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A) (h : ¬ R ≤ O) :
    ∃ c ∈ A, IsUnitIn R c ∧ ∀ R' ∈ spec (away A c), ¬ R' ≤ O := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨x, hxR, hxO⟩ := SetLike.not_le_iff_exists.1 h
  obtain ⟨a, haA, c, hcA, hcu, rfl⟩ := (hB.spec_iff.1 hRA).2.2 x hxR
  refine ⟨c, hcA, hcu, fun R' hR' hle => hxO ?_⟩
  rw [(hB.away_chart hA hcA hcu.2.1).2] at hR'
  have hAR' : A ≤ R' := (hB.spec_iff.1 hR'.1).2.1
  rw [div_eq_mul_inv]
  exact O.mul_mem (hle (hAR' haA)) (hle hR'.2.2.2)

theorem exists_finite_center_generators {A R O : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A) (hO : IsValuationSubalgebra O) (hRO : R ≤ O) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ T ⊆ nonUnitsIn O ∧ ∀ R' ∈ spec A,
      (R' ≤ O → ∀ f ∈ R', f ∈ nonUnitsIn O → f ∈ spanIn R' T) ∧ (¬ R' ≤ O → (1 : K) ∈ spanIn R' T) := by
  have hB := chartAxioms_of_isNoetherianRing k
  have hAO : A ≤ O := le_trans (hB.spec_iff.1 hRA).2.1 hRO
  obtain ⟨T, hTS, hTf, hspan⟩ := hB.fin_span (hB.chart hA).1 (S := {x | x ∈ A ∧ x ∈ nonUnitsIn O}) (fun x hx => hx.1)
  have hmem : ∀ R' ∈ spec A, ∀ a ∈ A, a ∈ nonUnitsIn O → a ∈ spanIn R' T := by
    intro R' hR' a haA haO
    have h1 : a ∈ spanIn A T := by
      rw [hspan]
      exact Submodule.subset_span ⟨haA, haO⟩
    exact LogRegularLocus.spanIn_subset_spanIn_of_le (hB.spec_iff.1 hR').2.1 T h1
  refine ⟨T, hTf, fun x hx => (hTS hx).1, fun x hx => (hTS hx).2, fun R' hR' => ⟨fun hle f hfR hfO => ?_, fun hle => ?_⟩⟩
  · obtain ⟨a, haA, b, hbA, hbu, rfl⟩ := (hB.spec_iff.1 hR').2.2 f hfR
    have hb0 := hbu.2.1
    have ha : a = b * (a / b) := by field_simp
    have haO : a ∈ nonUnitsIn O := by
      rw [ha]
      exact mul_mem_nonUnitsIn hO (hle hbu.1) hfO
    have e : a / b = b⁻¹ * a := by rw [div_eq_mul_inv, mul_comm]
    rw [e]
    exact mul_mem_spanIn_of_mem hbu.2.2 (hmem R' hR' a haA haO)
  · obtain ⟨x, hxR, hxO⟩ := SetLike.not_le_iff_exists.1 hle
    obtain ⟨a, haA, c, hcA, hcu, rfl⟩ := (hB.spec_iff.1 hR').2.2 x hxR
    have hc0 := hcu.2.1
    have hcinv : c⁻¹ ∉ O := fun h => hxO (by rw [div_eq_mul_inv]; exact O.mul_mem (hAO haA) h)
    have hcO : c ∈ nonUnitsIn O := ⟨hAO hcA, fun hu => hcinv hu.2.2⟩
    have e : (1 : K) = c⁻¹ * c := by field_simp
    rw [e]
    exact mul_mem_spanIn_of_mem hcu.2.2 (hmem R' hR' c hcA hcO)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization
