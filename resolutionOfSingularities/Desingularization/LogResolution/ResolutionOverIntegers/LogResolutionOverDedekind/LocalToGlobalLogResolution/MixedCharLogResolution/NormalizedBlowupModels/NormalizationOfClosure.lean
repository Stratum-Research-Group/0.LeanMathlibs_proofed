import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ClosureModelPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.Conductor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace NormalizationPreimageSubalgebra

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ConductorOfNormalization

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mul_isIntegral_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ spec A) {x : K} (hx : IsIntegral R x) :
    ∃ m ∈ A, IsUnitIn R m ∧ IsIntegral A (m * x) := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨m, hm, h⟩ := exists_mul_isIntegral_of_isIntegral_localizationAt hp hx
  exact ⟨m, m.2, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen.CenterIntegerSubalgebra.isUnitIn_localizationAt hm, h⟩

theorem setOf_dominates_spec_normalization_eq (B : Subalgebra k K) :
    {R' | ∃ R ∈ spec B, R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization R) ∧ Dominates R' R} = spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization B) := by
  ext R'
  constructor
  · rintro ⟨R, hRB, hR', hd⟩
    have hBR := le_of_mem_spec hRB
    obtain ⟨hL, hle, hloc⟩ := mem_spec_iff.1 hR'
    refine mem_spec_iff.2 ⟨hL, (normalization_mono hBR).trans hle, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
    obtain ⟨s, hs, su, hsa⟩ := exists_mul_isIntegral_of_mem_spec hRB (isIntegral_of_mem_normalization ha)
    obtain ⟨t, ht, tu, htb⟩ := exists_mul_isIntegral_of_mem_spec hRB (isIntegral_of_mem_normalization hb)
    refine ⟨s * a * t, mul_mem (mem_normalization_of_isIntegral hsa) (le_normalization _ ht),
      t * b * s, mul_mem (mem_normalization_of_isIntegral htb) (le_normalization _ hs), ?_, ?_⟩
    · exact IsUnitIn.mul (IsUnitIn.mul (IsUnitIn.mono hd.1 tu) hu) (IsUnitIn.mono hd.1 su)
    · rw [show s * a * t = a * (s * t) by ring, show t * b * s = b * (s * t) by ring,
        mul_div_mul_right _ _ (mul_ne_zero su.2.1 tu.2.1)]
  · intro hR'
    obtain ⟨hL, hle, hloc⟩ := mem_spec_iff.1 hR'
    have hBR' : B ≤ R' := (le_normalization B).trans hle
    obtain ⟨R, ⟨hRB, hd⟩, -⟩ := existsUnique_mem_spec_dominates hL hBR'
    have hBR := le_of_mem_spec hRB
    refine ⟨R, hRB, mem_spec_iff.2 ⟨hL, fun x hx => ?_, fun x hx => ?_⟩, hd⟩
    · obtain ⟨m, -, hu, h⟩ := exists_mul_isIntegral_of_mem_spec hRB (isIntegral_of_mem_normalization hx)
      have hm : m * x ∈ R' := hle (mem_normalization_of_isIntegral h)
      rw [← inv_mul_cancel_left₀ hu.2.1 x]
      exact mul_mem (hd.1 hu.2.2) hm
    · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
      exact ⟨a, normalization_mono hBR ha, b, normalization_mono hBR hb, hu, rfl⟩

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

def preimageSubalgebra (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (S : Subalgebra k KH) : Subalgebra k K := (S.comap ρ).map O.val

theorem mem_preimageSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {S : Subalgebra k KH} {x : K} :
    x ∈ preimageSubalgebra O ρ S ↔ ∃ y : O, ρ y ∈ S ∧ (y : K) = x := by
  simp only [preimageSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]

theorem coe_mem_preimageSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {S : Subalgebra k KH} {y : O} :
    (y : K) ∈ preimageSubalgebra O ρ S ↔ ρ y ∈ S := by
  rw [mem_preimageSubalgebra]
  constructor
  · rintro ⟨y', h, e⟩
    rwa [← Subtype.ext e]
  · exact fun h => ⟨y, h, rfl⟩

theorem preimageSubalgebra_le (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (S : Subalgebra k KH) : preimageSubalgebra O ρ S ≤ O := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_preimageSubalgebra.1 hx
  exact y.2

theorem isUnitIn_preimageSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} (hρ : IsResidueMap O ρ) {S : Subalgebra k KH} {y : O}
    (h : IsUnitIn S (ρ y)) : IsUnitIn (preimageSubalgebra O ρ S) (y : K) := by
  have hu : IsUnitIn O (y : K) := by
    by_contra hn
    exact h.2.1 ((hρ.2 y).2 hn)
  refine ⟨coe_mem_preimageSubalgebra.2 h.1, hu.2.1, ?_⟩
  have e : y * (⟨(y : K)⁻¹, hu.2.2⟩ : O) = 1 := Subtype.ext (mul_inv_cancel₀ hu.2.1)
  have e' : ρ y * ρ (⟨(y : K)⁻¹, hu.2.2⟩ : O) = 1 := by rw [← map_mul, e, map_one]
  refine mem_preimageSubalgebra.2 ⟨⟨(y : K)⁻¹, hu.2.2⟩, ?_, rfl⟩
  rw [eq_inv_of_mul_eq_one_right e']
  exact h.2.2

theorem isUnitIn_of_preimageSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {S : Subalgebra k KH} {y : O}
    (h : IsUnitIn (preimageSubalgebra O ρ S) (y : K)) : IsUnitIn S (ρ y) := by
  obtain ⟨y2, h2, e2⟩ := mem_preimageSubalgebra.1 h.2.2
  have e : y * y2 = 1 := Subtype.ext (by show (y : K) * (y2 : K) = 1; rw [e2, mul_inv_cancel₀ h.2.1])
  have e' : ρ y * ρ y2 = 1 := by rw [← map_mul, e, map_one]
  refine ⟨coe_mem_preimageSubalgebra.1 h.1, left_ne_zero_of_mul_eq_one e', ?_⟩
  rw [← eq_inv_of_mul_eq_one_right e']
  exact h2

theorem isLocalSubalgebra_preimageSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} (hρ : IsResidueMap O ρ) {S : Subalgebra k KH}
    (hS : IsLocalSubalgebra S) : IsLocalSubalgebra (preimageSubalgebra O ρ S) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_preimageSubalgebra.1 hx
  rcases hS _ hy with h | h
  · exact Or.inl (isUnitIn_preimageSubalgebra hρ h)
  · refine Or.inr ?_
    have : IsUnitIn S (ρ (1 - y)) := by rwa [map_sub, map_one]
    exact isUnitIn_preimageSubalgebra hρ this

theorem mem_residueSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {R : Subalgebra k K} {z : KH} :
    z ∈ residueSubalgebra O ρ R ↔ ∃ y : O, (y : K) ∈ R ∧ ρ y = z := by
  simp only [residueSubalgebra, Subalgebra.mem_map, Subalgebra.mem_comap, Subalgebra.coe_val]

end

end NormalizationPreimageSubalgebra

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.NormalizationPreimageSubalgebra Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra in
theorem normalizationClosureEqNormalizedClosure_of_specAxioms (k : Type u) [CommRing k] [IsNoetherianRing k] (_hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k)
    (_hNF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart k) : NormalizationClosureEqNormalizedClosure k := by
  intro K _ _ W _ O _ KH _ _ ρ _
  ext S
  constructor
  · rintro ⟨R, ⟨A, hA, hAW, hAO, hR⟩, hS, hd⟩
    refine ⟨A, hA, hAW, hAO, ?_⟩
    have : S ∈ {R' | ∃ R ∈ spec (residueSubalgebra O ρ A), R' ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization R) ∧ Dominates R' R} := ⟨R, hR, hS, hd⟩
    rw [setOf_dominates_spec_normalization_eq] at this
    exact this
  · rintro ⟨A, hA, hAW, hAO, hS⟩
    have : S ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (residueSubalgebra O ρ A)) := hS
    rw [← setOf_dominates_spec_normalization_eq] at this
    obtain ⟨R, hR, hS', hd⟩ := this
    exact ⟨R, ⟨A, hA, hAW, hAO, hR⟩, hS', hd⟩

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.NormalizationPreimageSubalgebra Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra in
theorem pullbackPullbackAlongEq_of_specAxioms (k : Type u) [CommRing k] [IsNoetherianRing k] (_hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) :
    PullbackPullbackAlongEq k := by
  intro K _ _ W hW O _ KH _ _ ρ hρ I hI S hS
  have hL : IsLocalSubalgebra S := by
    obtain ⟨A, -, -, -, h⟩ := hS
    exact (mem_spec_iff.1 h).1
  show ((Submodule.span S _ : Submodule S KH) : Set KH) = ((Submodule.span S _ : Submodule S KH) : Set KH)
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro f ⟨R, -, hd, hf⟩
    refine Submodule.span_mono ?_ (mem_span_of_le hd.1 hf)
    rintro z ⟨x, RY, hRY, hle, hx, hy, rfl⟩
    exact ⟨x, RY, hRY, hle, hx, fun y h => hd.1 (hy y h), rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro z ⟨x, RY, hRY, hRYO, hx, hy, rfl⟩
    refine Submodule.subset_span ?_
    obtain ⟨⟨s, -, -, hch, hWs⟩, -⟩ := hW
    have hRY' := hRY
    rw [hWs] at hRY'
    obtain ⟨A', hA's, hRYA'⟩ := Set.mem_iUnion₂.1 hRY'
    have hA' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' := hch A' hA's
    have hA'W : spec A' ⊆ W := by
      rw [hWs]; exact Set.subset_iUnion₂ (s := fun A _ => spec A) A' hA's
    obtain ⟨-, hA'RY, hlocRY⟩ := mem_spec_iff.1 hRYA'
    have hA'O : A' ≤ O := hA'RY.trans hRYO
    have hT : IsLocalSubalgebra (preimageSubalgebra O ρ S) := isLocalSubalgebra_preimageSubalgebra hρ hL
    have hRYT : RY ≤ preimageSubalgebra O ρ S := fun a ha => mem_preimageSubalgebra.2 ⟨⟨a, hRYO ha⟩, hy _ ha, rfl⟩
    obtain ⟨RY1, ⟨hRY1, hd1⟩, -⟩ := existsUnique_mem_spec_dominates hT (hA'RY.trans hRYT)
    obtain ⟨-, hA'RY1, hlocRY1⟩ := mem_spec_iff.1 hRY1
    have hRY1O : RY1 ≤ O := hd1.1.trans (preimageSubalgebra_le O ρ S)
    have hle : RY ≤ RY1 := by
      intro a ha
      obtain ⟨c, hc, b, hb, hu, rfl⟩ := hlocRY a ha
      have hub : IsUnitIn RY1 b := by
        by_contra hn
        exact (hd1.2 ⟨hA'RY1 hb, hn⟩).2 (IsUnitIn.mono hRYT hu)
      rw [div_eq_mul_inv]
      exact mul_mem (hA'RY1 hc) hub.2.2
    have hBS : residueSubalgebra O ρ A' ≤ S := by
      intro w hw
      obtain ⟨y, hyA, rfl⟩ := mem_residueSubalgebra.1 hw
      exact hy y (hA'RY hyA)
    obtain ⟨R, ⟨hR, hd⟩, -⟩ := existsUnique_mem_spec_dominates hL hBS
    have hBR := le_of_mem_spec hR
    refine ⟨R, ⟨A', hA', hA'W, hA'O, hR⟩, hd, Submodule.subset_span ?_⟩
    refine ⟨x, RY1, hA'W hRY1, hRY1O, ?_, ?_, rfl⟩
    · obtain ⟨S0, -, -, -, hS0⟩ := hI A' hA' hA'W
      rw [hS0 _ hRY1]
      rw [hS0 _ hRYA'] at hx
      exact mem_span_of_le hle hx
    · intro y hy1
      obtain ⟨c, hc, b, hb, hu, e⟩ := hlocRY1 _ hy1
      have hub : IsUnitIn S (ρ ⟨b, hA'O hb⟩) := isUnitIn_of_preimageSubalgebra (y := ⟨b, hA'O hb⟩) (IsUnitIn.mono hd1.1 hu)
      have hubR : IsUnitIn R (ρ ⟨b, hA'O hb⟩) := by
        by_contra hn
        exact (hd.2 ⟨hBR (mem_residueSubalgebra.2 ⟨⟨b, hA'O hb⟩, hb, rfl⟩), hn⟩).2 hub
      have e1 : y * ⟨b, hA'O hb⟩ = ⟨c, hA'O hc⟩ := Subtype.ext (by
        show (y : K) * b = c
        rw [e, div_mul_cancel₀ _ hu.2.1])
      have e2 : ρ y * ρ ⟨b, hA'O hb⟩ = ρ ⟨c, hA'O hc⟩ := by rw [← map_mul, e1]
      rw [(eq_mul_inv_iff_mul_eq₀ hubR.2.1).2 e2]
      exact mul_mem (hBR (mem_residueSubalgebra.2 ⟨⟨c, hA'O hc⟩, hc, rfl⟩)) hubR.2.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
