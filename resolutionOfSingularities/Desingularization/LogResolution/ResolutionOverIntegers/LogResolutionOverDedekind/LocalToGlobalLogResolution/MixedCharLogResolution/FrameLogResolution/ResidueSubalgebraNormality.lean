import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueSubalgebraLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k K KH : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH]
  [Algebra k KH] {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

theorem exists_eq_div_mem_residueSubalgebra (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O) (hOA : O ∈ spec A) :
    ∀ x : KH, ∃ a ∈ residueSubalgebra O ρ A, ∃ b ∈ residueSubalgebra O ρ A, b ≠ 0 ∧ x = a / b := by
  intro x
  obtain ⟨t, rfl⟩ := hρ.1 x
  obtain ⟨s, hsA, hsU, hst⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.exists_isUnitIn_mul_mem_of_mem_spec hOA le_rfl t t.2
  have hsO : IsUnitIn O (((⟨s, hAO hsA⟩ : O) : K)) := hsU
  have hs0 : ρ ⟨s, hAO hsA⟩ ≠ 0 := fun h0 => ((hρ.2 _).1 h0) hsO
  refine ⟨ρ ⟨s * t, hAO hst⟩, apply_mem_residueSubalgebra hAO hst, ρ ⟨s, hAO hsA⟩, apply_mem_residueSubalgebra hAO hsA, hs0, ?_⟩
  have e : (⟨s * t, hAO hst⟩ : O) = ⟨s, hAO hsA⟩ * t := rfl
  rw [e, map_mul, mul_div_cancel_left₀ _ hs0]

theorem isNormal_residueSubalgebra_of_forall_prime (hρ : IsResidueMap O ρ) {A : Subalgebra k K} (hAO : A ≤ O)
    (hN : ∀ P : Ideal A, P.IsPrime → localizationAt A P ≤ O → IsNormal (residueSubalgebra O ρ (localizationAt A P))) : IsNormal (residueSubalgebra O ρ A) := by
  intro x hx
  by_contra hxB
  let c : Ideal (residueSubalgebra O ρ A) :=
    { carrier := {y | (y : KH) * x ∈ residueSubalgebra O ρ A}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : residueSubalgebra O ρ A) : KH) * x ∈ residueSubalgebra O ρ A
        push_cast; rw [add_mul]; exact add_mem ha hb
      zero_mem' := by show ((0 : residueSubalgebra O ρ A) : KH) * x ∈ residueSubalgebra O ρ A; simp
      smul_mem' := fun a b hb => by
        show ((a * b : residueSubalgebra O ρ A) : KH) * x ∈ residueSubalgebra O ρ A
        push_cast; rw [mul_assoc]; exact mul_mem a.2 hb }
  have hc : c ≠ ⊤ := by
    intro h
    have h1 : (1 : residueSubalgebra O ρ A) ∈ c := h ▸ Submodule.mem_top
    apply hxB
    have : ((1 : residueSubalgebra O ρ A) : KH) * x ∈ residueSubalgebra O ρ A := h1
    simpa using this
  obtain ⟨M, hM, hcM⟩ := Ideal.exists_le_maximal c hc
  let ψ : A →ₐ[k] residueSubalgebra O ρ A :=
    (ρ.comp (Subalgebra.inclusion hAO)).codRestrict _ (fun a => apply_mem_residueSubalgebra hAO a.2)
  let P : Ideal A := M.comap ψ
  have hP : P.IsPrime := Ideal.IsPrime.comap ψ
  have hRO : localizationAt A P ≤ O := by
    intro z hz
    obtain ⟨a, s, hs, rfl⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.mem_localization_iff hP).1 hz
    have hs0 : ρ ⟨s, hAO s.2⟩ ≠ 0 := by
      intro h0; apply hs
      show ψ s ∈ M
      have : ψ s = 0 := Subtype.ext h0
      rw [this]; exact M.zero_mem
    have hsO := isUnitIn_of_apply_ne_zero hρ.2 hs0
    rw [div_eq_mul_inv]; exact mul_mem (hAO a.2) hsO.2.2
  have hAR : residueSubalgebra O ρ A ≤ residueSubalgebra O ρ (localizationAt A P) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
    exact Subalgebra.mem_map.2 ⟨y, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P hy, rfl⟩
  have hxR := hN P hP hRO x (isIntegral_of_le hAR hx)
  obtain ⟨a, s, hs, -, hsO, e⟩ := exists_eq_div_of_mem_residueSubalgebra_localizationAt hAO hP hRO hxR
  apply hs
  show ψ s ∈ M
  apply hcM
  show (ρ ⟨s, hAO s.2⟩) * x ∈ residueSubalgebra O ρ A
  have hs0 : ρ ⟨s, hAO s.2⟩ ≠ 0 := fun h0 => ((hρ.2 _).1 h0) hsO
  rw [e, mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  exact apply_mem_residueSubalgebra hAO a.2

theorem isOpenSubspace_componentPart (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) {W : PointSpace k K} (hW : IsNormalVariety W) (hOW : O ∈ W)
    {V : PointSpace k K} (hV : IsOpenSubspace V W) (hN : ∀ R ∈ V, R ≤ O → IsNormal (residueSubalgebra O ρ R)) :
    IsOpenSubspace (componentPart O ρ V) (normalizedClosure W O ρ) := by
  refine ⟨?_, ?_⟩
  · rintro S ⟨R, hRV, hRO, rfl⟩
    exact residueSubalgebra_mem_normalizedClosure hρ hW (hV.1 hRV) hRO (hN R hRV hRO)
  · rintro S ⟨R, hRV, hRO, rfl⟩
    obtain ⟨A, hA, ⟨P, hP, rfl⟩, hAV⟩ := hV.2 _ hRV
    have hAO : A ≤ O := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P).trans hRO
    have hAW : spec A ⊆ W := hAV.trans hV.1
    have hOA : O ∈ spec A := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop.mem_spec_of_isValuationSubalgebra hW hAW hOW hO hAO
    have hNA : IsNormal (residueSubalgebra O ρ A) := isNormal_residueSubalgebra_of_forall_prime hρ hAO fun P' hP' hRO' => hN _ (hAV ⟨P', hP', rfl⟩) hRO'
    have hAR : residueSubalgebra O ρ A ≤ residueSubalgebra O ρ (localizationAt A P) := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
      exact Subalgebra.mem_map.2 ⟨y, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartDomination.le_localization A P hy, rfl⟩
    obtain ⟨Q, hQ, e⟩ := exists_prime_localizationAt_eq_residueSubalgebra hρ hAO hP hRO le_rfl hAR
    refine ⟨residueSubalgebra O ρ A, ⟨residueSubalgebra_fg hA.1 hAO, exists_eq_div_mem_residueSubalgebra hρ hAO hOA, hNA⟩, ⟨Q, hQ, e.symm⟩, ?_⟩
    intro S' hS'
    obtain ⟨P', hP', hRO', rfl⟩ := exists_prime_of_mem_spec_residueSubalgebra hρ hAO hS'
    exact ⟨_, hAV ⟨P', hP', rfl⟩, hRO', rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
