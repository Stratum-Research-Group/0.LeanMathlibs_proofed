import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LevelConductorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AdmissibleIdealPullbackToComponent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem levelIdeals_eq_spanIn {T : Subalgebra k K} {I1 I2 I3 : IdealSheaf k K} {X1 X2 X3 : Set K} (r n : ℕ)
    (h1 : I1 T = spanIn T X1) (h2 : I2 T = spanIn T X2) (h3 : I3 T = spanIn T X3) :
    idealAdd (idealPow I1 r) (idealMul (idealPow I2 r) (idealPow I3 n)) T = spanIn T (X1 ^ r ∪ X2 ^ r * X3 ^ n) ∧
    idealMul (idealPow I2 r) (idealPow I3 n) T = spanIn T (X2 ^ r * X3 ^ n) := by
  have hp : ∀ (I : IdealSheaf k K) (X : Set K) (m : ℕ), I T = spanIn T X →
      idealPow I m T = spanIn T (X ^ m) := by
    intro I X m hI
    show ((Submodule.span T (I T) ^ m : Submodule T K) : Set K) = _
    rw [hI]; simp only [spanIn]; rw [Submodule.span_eq, Submodule.span_pow]
  have hm : idealMul (idealPow I2 r) (idealPow I3 n) T = spanIn T (X2 ^ r * X3 ^ n) := by
    show spanIn T {f | ∃ a ∈ idealPow I2 r T, ∃ b ∈ idealPow I3 n T, f = a * b} = _
    rw [hp I2 X2 r h2, hp I3 X3 n h3]
    have e : {f | ∃ a ∈ spanIn T (X2 ^ r), ∃ b ∈ spanIn T (X3 ^ n), f = a * b} =
        ((Submodule.span T (X2 ^ r) : Set K) * (Submodule.span T (X3 ^ n) : Set K)) := by
      ext f
      rw [Set.mem_mul]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [e]; simp only [spanIn]
    rw [← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]
  refine ⟨?_, hm⟩
  show spanIn T (idealPow I1 r T ∪ idealMul (idealPow I2 r) (idealPow I3 n) T) = _
  rw [hp I1 X1 r h1, hm]
  simp only [spanIn]
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem mem_of_mem_span {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) :
    ∀ x ∈ Submodule.span R X, x ∈ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hX h
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

theorem pow_subset_of_subset {O : Subalgebra k K} {X : Set K} (hX : X ⊆ O) (m : ℕ) : X ^ m ⊆ O := by
  induction m with
  | zero => intro x hx; rw [pow_zero, Set.mem_one] at hx; rw [hx]; exact O.one_mem
  | succ m ih =>
    intro x hx; rw [pow_succ] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx; exact O.mul_mem (ih ha) (hX hb)

theorem mul_subset_of_subset {O : Subalgebra k K} {X Y : Set K} (hX : X ⊆ O) (hY : Y ⊆ O) : X * Y ⊆ O := by
  intro x hx; obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx; exact O.mul_mem (hX ha) (hY hb)

variable {KH : Type u} [Field KH] [Algebra k KH] (O : Subalgebra k K) (ρ : O →ₐ[k] KH)

def residueImage (X : Set K) : Set KH := {z | ∃ y : O, (y : K) ∈ X ∧ z = ρ y}

theorem image_union (X Y : Set K) : residueImage O ρ (X ∪ Y) = residueImage O ρ X ∪ residueImage O ρ Y := by
  ext z; constructor
  · rintro ⟨y, hy | hy, rfl⟩
    exacts [Or.inl ⟨y, hy, rfl⟩, Or.inr ⟨y, hy, rfl⟩]
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [⟨y, Or.inl hy, rfl⟩, ⟨y, Or.inr hy, rfl⟩]

theorem image_mul {X Y : Set K} (hX : X ⊆ O) (hY : Y ⊆ O) :
    residueImage O ρ (X * Y) = residueImage O ρ X * residueImage O ρ Y := by
  ext z; constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, e⟩ := Set.mem_mul.1 hy
    refine Set.mem_mul.2 ⟨ρ ⟨a, hX ha⟩, ⟨_, ha, rfl⟩, ρ ⟨b, hY hb⟩, ⟨_, hb, rfl⟩, ?_⟩
    rw [← map_mul]; congr 1; exact Subtype.ext e
  · intro hz
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Set.mem_mul.1 hz
    exact ⟨a * b, Set.mem_mul.2 ⟨a, ha, b, hb, rfl⟩, (map_mul ρ a b).symm⟩

theorem image_pow {X : Set K} (hX : X ⊆ O) (m : ℕ) : residueImage O ρ (X ^ m) = residueImage O ρ X ^ m := by
  induction m with
  | zero =>
    ext z; rw [pow_zero, pow_zero, Set.mem_one]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [show y = 1 from Subtype.ext (Set.mem_one.1 hy), map_one]
    · rintro rfl; exact ⟨1, Set.mem_one.2 rfl, (map_one ρ).symm⟩
  | succ m ih => rw [pow_succ, pow_succ, image_mul O ρ (pow_subset_of_subset hX m) hX, ih]

theorem spanIn_image_spanIn {R : Subalgebra k K} (hRO : R ≤ O) {X : Set K} (hX : X ⊆ R) :
    spanIn (residueSubalgebra O ρ R) (residueImage O ρ (spanIn R X)) = spanIn (residueSubalgebra O ρ R) (residueImage O ρ X) := by
  apply Set.Subset.antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨y, hy, rfl⟩
    have key : ∀ z ∈ Submodule.span R X, ∀ hz : z ∈ O,
        ρ ⟨z, hz⟩ ∈ Submodule.span (residueSubalgebra O ρ R) (residueImage O ρ X) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx => intro hxO; exact Submodule.subset_span ⟨⟨x, hxO⟩, hx, rfl⟩
      | zero =>
        intro h0
        have e : (⟨0, h0⟩ : O) = 0 := rfl
        rw [e, map_zero]; exact Submodule.zero_mem _
      | add x y hx hy ihx ihy =>
        intro hxy
        have hxO : x ∈ O := hRO (mem_of_mem_span hX x hx)
        have hyO : y ∈ O := hRO (mem_of_mem_span hX y hy)
        have e : (⟨x + y, hxy⟩ : O) = ⟨x, hxO⟩ + ⟨y, hyO⟩ := rfl
        rw [e, map_add]; exact Submodule.add_mem _ (ihx hxO) (ihy hyO)
      | smul a x hx ihx =>
        intro hax
        have hxO : x ∈ O := hRO (mem_of_mem_span hX x hx)
        have e : (⟨a • x, hax⟩ : O) = ⟨a, hRO a.2⟩ * ⟨x, hxO⟩ := by
          apply Subtype.ext; show a • x = (a : K) * x; rw [Subalgebra.smul_def, smul_eq_mul]
        rw [e, map_mul]
        have hmem : ρ ⟨a, hRO a.2⟩ ∈ residueSubalgebra O ρ R := ⟨⟨a, hRO a.2⟩, a.2, rfl⟩
        have := Submodule.smul_mem (Submodule.span (residueSubalgebra O ρ R) (residueImage O ρ X))
          (⟨_, hmem⟩ : residueSubalgebra O ρ R) (ihx hxO)
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
    exact key _ hy y.2
  · exact Submodule.span_mono (fun z ⟨y, hy, e⟩ => ⟨y, Submodule.subset_span hy, e⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.LevelOpenPart
