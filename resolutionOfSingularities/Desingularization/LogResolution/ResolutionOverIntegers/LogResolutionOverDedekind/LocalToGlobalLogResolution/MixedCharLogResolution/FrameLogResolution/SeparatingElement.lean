import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SpanInNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem valuationRing_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) : ValuationRing O :=
  { cond' := fun a b => by
      by_cases ha : (a : K) = 0
      · exact ⟨0, Or.inr (Subtype.ext (by simp [ha]))⟩
      · rcases hO ((b : K) / a) with h | h
        · exact ⟨⟨(b : K) / a, h⟩, Or.inl (Subtype.ext (by push_cast; field_simp))⟩
        · rw [inv_div] at h
          by_cases hb : (b : K) = 0
          · exact ⟨0, Or.inl (Subtype.ext (by simp [hb]))⟩
          · exact ⟨⟨(a : K) / b, h⟩, Or.inr (Subtype.ext (by push_cast; field_simp))⟩ }

theorem eq_of_le_of_isDVRSubalgebra (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {O O' : Subalgebra k K} (hOW : O ∈ W)
    (hO'W : O' ∈ W) (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) (hO' : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O') (hle : O ≤ O') :
    O = O' := by
  obtain ⟨Q, hQ, hQe⟩ := (hV.gen hW hOW).2 ⟨hO'W, hle⟩
  obtain ⟨x, hx⟩ := hO'.2.2
  have hxO : x ∉ O := fun h => hx (hle h)
  have hxi : x⁻¹ ∈ O := (hO.1 x).resolve_left hxO
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O'.zero_mem)
  have hfQ : (⟨x⁻¹, hxi⟩ : O) ∈ Q := by
    by_contra hn
    apply hx; rw [hQe]
    exact Algebra.subset_adjoin (Or.inr ⟨⟨x⁻¹, hxi⟩, hn, (inv_inv x).symm⟩)
  have : ValuationRing O := valuationRing_of_isValuationSubalgebra hO.1
  have : IsNoetherianRing O := hO.2.1
  have : IsPrincipalIdealRing O := inferInstance
  have := hQ
  have hQ0 : Q ≠ ⊥ := by
    intro h; rw [h] at hfQ
    have := (Submodule.mem_bot O).1 hfQ
    exact hx0 (inv_eq_zero.1 (congrArg Subtype.val this))
  have hQm : Q.IsMaximal := IsPrime.to_maximal_ideal hQ0
  have hQmax : Q = IsLocalRing.maximalIdeal O := IsLocalRing.eq_maximalIdeal hQm
  apply le_antisymm hle
  rw [hQe]
  refine Algebra.adjoin_le (Set.union_subset (fun y hy => hy) ?_)
  rintro _ ⟨b, hb, rfl⟩
  rw [hQmax, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hb
  obtain ⟨c, hc⟩ := hb.exists_right_inv
  have hc' : (b : K) * c = 1 := by simpa using congrArg Subtype.val hc
  rw [inv_eq_of_mul_eq_one_right hc']
  exact c.2

theorem exists_separating_element_of_ne (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {R O O' : Subalgebra k K} (hR : R ∈ W)
    (hOW : O ∈ W) (hO'W : O' ∈ W) (hO : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O) (hO' : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O')
    (hne : O ≠ O') (hRO : R ≤ O) (hRO' : R ≤ O') : ∃ e ∈ R, e ∈ nonUnitsIn O' ∧ e ∉ nonUnitsIn O := by
  by_contra hc
  push Not at hc
  obtain ⟨P, hP, hPe⟩ := (hV.gen hW hR).2 ⟨hOW, hRO⟩
  apply hne
  refine eq_of_le_of_isDVRSubalgebra hV hW hOW hO'W hO hO' ?_
  have hbO : ∀ b : R, b ∉ P → ((b : K))⁻¹ ∈ O := fun b hb => by
    rw [hPe]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  rw [hPe]
  refine Algebra.adjoin_le (Set.union_subset hRO' ?_)
  rintro _ ⟨b, hb, rfl⟩
  have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
  have hbU : IsUnitIn O' (b : K) := by
    by_contra hn
    exact (hc b b.2 ⟨hRO' b.2, hn⟩).2 ⟨hRO b.2, hb0, hbO b hb⟩
  exact hbU.2.2

theorem isCoherentIdeal_divisorIdeal_singleton (hI : IdealSheafProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) {O : Subalgebra k K} (hOW : O ∈ W)
    (hO : O ≠ ⊤) : IsCoherentIdeal W (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O}) := by
  have h := (hI.closure hW hOW hO).1
  have e : (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal {O} : IdealSheaf k K) = fun R => {f | f ∈ R ∧ (R ≤ O → f ∈ nonUnitsIn O)} := by
    funext R; ext f; simp [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal]
  rw [e]; exact h

theorem idealMul_idealPow_eq_spanIn_pow {R : Subalgebra k K} {P c : IdealSheaf k K} {g : K} (hP : P R = spanIn R {g})
    (h1 : (1 : K) ∈ c R) (hc : c R ⊆ R) (d : ℕ) : idealMul (idealPow P d) c R = spanIn R {g ^ d} := by
  have hpow : idealPow P d R = spanIn R {g ^ d} := by
    show (((Submodule.span R (P R)) ^ d : Submodule R K) : Set K) = _
    rw [hP]; unfold spanIn; rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
  show spanIn R {f | ∃ a ∈ idealPow P d R, ∃ b ∈ c R, f = a * b} = _
  rw [hpow]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
    have e : (r • g ^ d) * b = (r * ⟨b, hc hb⟩ : R) • g ^ d := by
      show (r : K) * g ^ d * b = ((r : K) * b) * g ^ d; ring
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro _ rfl
    exact Submodule.subset_span ⟨g ^ d, Submodule.subset_span rfl, 1, h1, (mul_one _).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SeparatingIdeal
