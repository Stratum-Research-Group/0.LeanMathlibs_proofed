import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentHypersurfaceData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalizationAtNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BoundaryIdealOnClosure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.PullbackAlongDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem span_eq_span_of_subset_spanIn {S N : Subalgebra k K} (hSN : S ≤ N) {X Y : Set K} (hXY : X ⊆ spanIn S Y)
    (hYX : Y ⊆ spanIn S X) : Submodule.span N X = Submodule.span N Y := by
  apply le_antisymm
  · exact Submodule.span_le.2 fun x hx => NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hSN (hXY hx)
  · exact Submodule.span_le.2 fun x hx => NormalizedBlowupHypotheses.NormalizedBlowupProperties.spanIn_mono hSN (hYX hx)

theorem mul_mem_spanIn_mul {S : Subalgebra k K} {Z T : Set K} {z n : K} (hz : z ∈ Z) (hn : n ∈ spanIn S T) :
    z * n ∈ spanIn S (Z * T) := by
  unfold spanIn at hn ⊢
  rw [SetLike.mem_coe] at hn ⊢
  induction hn using Submodule.span_induction with
  | mem t ht => exact Submodule.subset_span (Set.mul_mem_mul hz ht)
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem mul_mem_spanIn_mul_of_mem_subalgebra {S N : Subalgebra k K} {T Z : Set K} (hN : (N : Set K) ⊆ spanIn S T) (hT : T ⊆ N)
    {n w : K} (hn : n ∈ N) (hw : w ∈ spanIn S (Z * T)) : n * w ∈ spanIn S (Z * T) := by
  unfold spanIn at hw ⊢
  rw [SetLike.mem_coe] at hw ⊢
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨z, hz, t, ht, rfl⟩ := hw
    have e : n * (z * t) = z * (n * t) := by ring
    rw [e]
    exact mul_mem_spanIn_mul hz (hN (N.mul_mem hn (hT ht)))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem mem_spanIn_of_isUnitIn_mul {S : Subalgebra k K} {X : Set K} {s y : K} (hs : IsUnitIn S s) (hy : s * y ∈ spanIn S X) :
    y ∈ spanIn S X := by
  have h := Submodule.smul_mem (Submodule.span S X) (⟨s⁻¹, hs.2.2⟩ : S) hy
  rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel_left₀ hs.2.1] at h
  exact h

theorem spanIn_eq_spanIn_mul_of_subset {S N : Subalgebra k K} (hSN : S ≤ N) {T Z : Set K}
    (hN : (N : Set K) ⊆ spanIn S T) (hT : T ⊆ N) : spanIn N Z = spanIn S (Z * T) := by
  apply Set.Subset.antisymm
  · intro x hx
    unfold spanIn at hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      have h := mul_mem_spanIn_mul (S := S) hz (hN N.one_mem)
      rwa [mul_one] at h
    | zero => exact zero_mem (Submodule.span S (Z * T))
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul n a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact mul_mem_spanIn_mul_of_mem_subalgebra hN hT n.2 ha
  · intro x hx
    unfold spanIn at hx ⊢
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨z, hz, t, ht, rfl⟩ := hw
      have e : z * t = (⟨t, hT ht⟩ : N) • z := by
        rw [Subalgebra.smul_def, smul_eq_mul]; ring
      show z * t ∈ _
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul c a _ ha =>
      have e : c • a = (⟨c, hSN c.2⟩ : N) • a := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rw [e]
      exact Submodule.smul_mem _ _ ha

end

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]
  {O : Subalgebra k K} {ρ : O →ₐ[k] KH}

def residueImageSet (ρ : O →ₐ[k] KH) (X : Set K) : Set KH := {z | ∃ y : O, (y : K) ∈ X ∧ z = ρ y}

theorem residueImageSet_finite {X : Set K} (hX : X.Finite) : (residueImageSet ρ X).Finite := by
  have e : residueImageSet ρ X = (fun y : O => ρ y) '' ((↑) ⁻¹' X) := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  rw [e]
  exact (hX.preimage Subtype.val_injective.injOn).image _

theorem residueMap_mem_spanIn_residueImageSet {R : Subalgebra k K} (hRO : R ≤ O) {X : Set K} (hX : X ⊆ R) {x : K}
    (hx : x ∈ spanIn R X) : ∃ hxO : x ∈ O, ρ ⟨x, hxO⟩ ∈ spanIn (residueSubalgebra O ρ R) (residueImageSet ρ X) := by
  unfold spanIn at hx
  rw [SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hRO (hX hy), Submodule.subset_span ⟨⟨y, hRO (hX hy)⟩, hy, rfl⟩⟩
  | zero =>
    refine ⟨O.zero_mem, ?_⟩
    have e : (⟨0, O.zero_mem⟩ : O) = 0 := rfl
    rw [e, map_zero]
    exact zero_mem (Submodule.span _ _)
  | add a b _ _ ha hb =>
    obtain ⟨ha0, ha1⟩ := ha
    obtain ⟨hb0, hb1⟩ := hb
    refine ⟨O.add_mem ha0 hb0, ?_⟩
    have e : (⟨a + b, O.add_mem ha0 hb0⟩ : O) = ⟨a, ha0⟩ + ⟨b, hb0⟩ := rfl
    rw [e, map_add]
    exact add_mem ha1 hb1
  | smul c a _ ha =>
    obtain ⟨ha0, ha1⟩ := ha
    rw [Subalgebra.smul_def, smul_eq_mul]
    have hc : (c : K) ∈ O := hRO c.2
    refine ⟨O.mul_mem hc ha0, ?_⟩
    have e : (⟨(c : K) * a, O.mul_mem hc ha0⟩ : O) = ⟨c, hc⟩ * ⟨a, ha0⟩ := rfl
    have hcR : ρ ⟨c, hc⟩ ∈ residueSubalgebra O ρ R := Subalgebra.mem_map.2 ⟨⟨c, hc⟩, c.2, rfl⟩
    have h := Submodule.smul_mem (Submodule.span (residueSubalgebra O ρ R) (residueImageSet ρ X)) (⟨_, hcR⟩ : residueSubalgebra O ρ R) ha1
    rw [e, map_mul]
    rw [Subalgebra.smul_def, smul_eq_mul] at h
    exact h

theorem exists_lift_of_mem_spanIn_residueSubalgebra {R : Subalgebra k K} {L : Set K} {z : KH} (hz : z ∈ spanIn (residueSubalgebra O ρ R) (residueImageSet ρ L)) :
    ∃ y ∈ spanIn R L, ∃ hyO : y ∈ O, ρ ⟨y, hyO⟩ = z := by
  unfold spanIn at hz
  rw [SetLike.mem_coe] at hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, hyL, rfl⟩ := hw
    exact ⟨y, Submodule.subset_span hyL, y.2, rfl⟩
  | zero => exact ⟨0, zero_mem (Submodule.span R L), O.zero_mem, map_zero ρ⟩
  | add a b _ _ ha hb =>
    obtain ⟨ya, hya, hyaO, ea⟩ := ha
    obtain ⟨yb, hyb, hybO, eb⟩ := hb
    refine ⟨ya + yb, add_mem hya hyb, O.add_mem hyaO hybO, ?_⟩
    rw [← ea, ← eb, ← map_add]
    rfl
  | smul c a _ ha =>
    obtain ⟨ya, hya, hyaO, ea⟩ := ha
    obtain ⟨y', hy'R, ec⟩ := Subalgebra.mem_map.1 c.2
    have hy'R' : (y' : K) ∈ R := hy'R
    refine ⟨(y' : K) * ya, ?_, O.mul_mem y'.2 hyaO, ?_⟩
    · have h := Submodule.smul_mem (Submodule.span R L) (⟨y', hy'R'⟩ : R) hya
      rw [Subalgebra.smul_def, smul_eq_mul] at h
      exact h
    · have e : (⟨(y' : K) * ya, O.mul_mem y'.2 hyaO⟩ : O) = y' * ⟨ya, hyaO⟩ := rfl
      rw [e, map_mul, ea, Subalgebra.smul_def, smul_eq_mul]
      simp [ec]

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ComponentPreimageGenerators
