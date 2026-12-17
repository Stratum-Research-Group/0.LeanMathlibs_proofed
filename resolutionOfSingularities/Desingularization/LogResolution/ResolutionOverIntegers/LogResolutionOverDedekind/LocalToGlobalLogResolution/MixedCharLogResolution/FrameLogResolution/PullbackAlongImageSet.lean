import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentRestrictionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ResiduePreimage

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem spanIn_subset_of_le {R1 O : Subalgebra k L} (h : R1 ≤ O) {T : Set L} (hT : T ⊆ O) : spanIn R1 T ⊆ O := by
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem (h a.2) hx

theorem spanIn_spanIn (S : Subalgebra k L) (X : Set L) : spanIn S (spanIn S X) = spanIn S X := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem forall_mem_spanIn_exists_pow_mem_spanIn {S : Subalgebra k L} {G Gπ : Set L} (hG : G ⊆ S) (hGπ : Gπ ⊆ S)
    (h : ∀ g ∈ Gπ, ∃ n : ℕ, g ^ n ∈ spanIn S G) : ∀ f ∈ spanIn S Gπ, f ∈ S ∧ ∃ n : ℕ, f ^ n ∈ spanIn S G := by
  intro f hf
  have hfS : f ∈ S := spanIn_subset hGπ hf
  have eq : ∀ X : Set L, X ⊆ S → Subtype.val '' (Subtype.val ⁻¹' X : Set S) = X := fun X hX =>
    Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hX)
  have hmem : ∀ X : Set L, X ⊆ S → ∀ z : S, (z : L) ∈ spanIn S X ↔ z ∈ Ideal.span (Subtype.val ⁻¹' X) := by
    intro X hX z
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_mem_spanIn_iff (Subtype.val ⁻¹' X) z, eq X hX]
  have hle : Ideal.span (Subtype.val ⁻¹' Gπ : Set S) ≤ (Ideal.span (Subtype.val ⁻¹' G : Set S)).radical := by
    rw [Ideal.span_le]
    intro z hz
    obtain ⟨n, hn⟩ := h z hz
    exact ⟨n, (hmem G hG (z ^ n)).1 (by push_cast; exact hn)⟩
  obtain ⟨n, hn⟩ := hle ((hmem Gπ hGπ ⟨f, hfS⟩).1 hf)
  refine ⟨hfS, n, ?_⟩
  have := (hmem G hG _).2 hn
  simpa using this

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

def imageSet (O : Subalgebra k K) (ρ : O →ₐ[k] KH) (T : Set K) : Set KH := {z | ∃ t : O, (t : K) ∈ T ∧ z = ρ t}

theorem map_mem_spanIn_imageSet_of_mem_spanIn {R1 : Subalgebra k K} (hR1O : R1 ≤ O) {S : Subalgebra k KH} (hRS : residueSubalgebra O ρ R1 ≤ S) {T : Set K}
    (hTO : T ⊆ O) {x : K} (hx : x ∈ spanIn R1 T) : ∀ hxO : x ∈ O, ρ ⟨x, hxO⟩ ∈ spanIn S (imageSet O ρ T) := by
  have hx' := hx
  unfold spanIn at hx'
  induction hx' using Submodule.span_induction with
  | mem y hy => intro h; exact Submodule.subset_span ⟨⟨y, h⟩, hy, rfl⟩
  | zero => intro h; rw [show (⟨0, h⟩ : O) = 0 from rfl, map_zero]; exact zero_mem _
  | add y z hy hz ihy ihz =>
    intro h
    have hyO := spanIn_subset_of_le hR1O hTO hy
    have hzO := spanIn_subset_of_le hR1O hTO hz
    rw [show (⟨y + z, h⟩ : O) = ⟨y, hyO⟩ + ⟨z, hzO⟩ from rfl, map_add]
    exact add_mem (ihy hy hyO) (ihz hz hzO)
  | smul a y hy ihy =>
    intro h
    have hyO := spanIn_subset_of_le hR1O hTO hy
    rw [show (⟨a • y, h⟩ : O) = ⟨a, hR1O a.2⟩ * ⟨y, hyO⟩ from rfl, map_mul]
    have ha : ρ ⟨a, hR1O a.2⟩ ∈ S := hRS (apply_mem_residueSubalgebra hR1O a.2)
    exact Submodule.smul_mem (Submodule.span S (imageSet O ρ T)) (⟨_, ha⟩ : S) (ihy hy hyO)

theorem pullbackAlong_eq_spanIn_imageSet (hρ : IsResidueMap O ρ) (hO : IsValuationSubalgebra O) (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.IdealSheafAxioms k) {W : PointSpace k K} (hW : IsNormalVariety W)
    {JW : IdealSheaf k K} (hJW : IsCoherentIdeal W JW) {R1 : Subalgebra k K} (hR1 : R1 ∈ W) (hR1O : R1 ≤ O)
    {S : Subalgebra k KH} (hS : IsLocalSubalgebra S) (hd : Dominates S (residueSubalgebra O ρ R1)) {T : Set K} (hT : JW R1 = spanIn R1 T)
    (hTO : T ⊆ O) : pullbackAlong W O ρ JW S = spanIn S (imageSet O ρ T) := by
  have hlR := isLocalSubalgebra_of_mem hW hR1
  have := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ChartLocalizationAway.isLocalRing_of_isLocalSubalgebra hS
  obtain ⟨V, hV, hVd⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.exists_valuation_subalgebra_dominates S
  apply le_antisymm
  · unfold pullbackAlong spanIn
    apply SetLike.coe_subset_coe.2
    apply Submodule.span_le.2
    rintro z ⟨x, RY, hRY, hRYO, hxJ, hall, rfl⟩
    have hresY : residueSubalgebra O ρ RY ≤ S := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
      exact hall y hy
    have hle : RY ≤ R1 := le_of_residueSubalgebra_le_of_dominates hρ hO hW hRY hR1 hRYO hR1O hlR hV (hresY.trans hVd.1)
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuationDomination.dominates_trans hVd hd)
    have hxR : (x : K) ∈ spanIn R1 T := by
      rw [← hT, hI.gen hW hJW hRY hR1 hle]
      exact Submodule.subset_span hxJ
    exact map_mem_spanIn_imageSet_of_mem_spanIn hR1O hd.1 hTO hxR x.2
  · unfold pullbackAlong spanIn
    apply SetLike.coe_subset_coe.2
    apply Submodule.span_le.2
    rintro z ⟨t, ht, rfl⟩
    have htJ : (t : K) ∈ JW R1 := by
      rw [hT]
      exact Submodule.subset_span ht
    exact Submodule.subset_span ⟨t, R1, hR1, hR1O, htJ, fun y hy => hd.1 (apply_mem_residueSubalgebra hR1O hy), rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift
