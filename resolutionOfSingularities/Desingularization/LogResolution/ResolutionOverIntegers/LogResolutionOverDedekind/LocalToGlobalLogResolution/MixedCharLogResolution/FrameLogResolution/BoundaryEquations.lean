import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.NormalizedClosureLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem zpow_mem_of_nonneg {O : Subalgebra k K} {x : K} (hx : x ∈ O) {m : ℤ} (hm : 0 ≤ m) : x ^ m ∈ O := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [zpow_natCast]
  exact Subalgebra.pow_mem _ hx n

theorem exists_boundaryEquation_mem_nonUnitsIn {R O : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C) (hRO : R ≤ O)
    (hπ : spanIn R πR ⊆ nonUnitsIn O) : ∃ i, C.boundaryEquation i ∈ nonUnitsIn O := by
  by_contra hc
  push Not at hc
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  have ha₀n : ∀ i, 0 ≤ a₀ i := (hS a₀).1 ha₀
  have hxU : ∀ i, IsUnitIn O (C.boundaryEquation i) := fun i => by
    by_contra h
    exact hc i ⟨hRO (boundaryEquation_mem C hS i), h⟩
  set u : Kˣ := ∏ i, C.e i ^ a₀ i with hu
  have hmem : (u : K) ∈ radicalIn R {(u : K)} :=
    ⟨C.mem a₀ ha₀, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at hmem
  obtain ⟨-, n, hn⟩ := hmem
  have hnO : (u : K) ^ n ∈ nonUnitsIn O := hπ hn
  apply hnO.2
  have hcoe : (u : K) = ∏ i, (C.e i : K) ^ a₀ i := by
    rw [hu, Units.coe_prod]; simp [Units.val_zpow_eq_zpow_val]
  have hinv : ((u : K) ^ n)⁻¹ = (∏ i, ((C.e i : K)⁻¹) ^ a₀ i) ^ n := by
    rw [hcoe, ← inv_pow, ← Finset.prod_inv_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [inv_zpow]
  refine ⟨hnO.1, pow_ne_zero _ (Units.ne_zero u), ?_⟩
  rw [hinv]
  exact Subalgebra.pow_mem _ (Subalgebra.prod_mem _ fun i _ => zpow_mem_of_nonneg (hxU i).2.2 (ha₀n i)) n

theorem mem_span_singleton_of_mem_nonUnitsIn {R O : Subalgebra k K} (hRO : R ≤ O) (hloc : IsLocalizationOf R O)
    (hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) {x : K} (hxR : x ∈ R) (hx0 : x ≠ 0) (hxO : x ∈ nonUnitsIn O)
    (hQ : (Ideal.span {(⟨x, hxR⟩ : R)}).IsPrime) (f : R) (hf : (f : K) ∈ nonUnitsIn O) :
    f ∈ Ideal.span {(⟨x, hxR⟩ : R)} := by
  set Q := Ideal.span {(⟨x, hxR⟩ : R)} with hQdef
  have memQ : ∀ r : R, r ∈ Q ↔ ∃ c : R, (r : K) = c * x := fun r => by
    rw [hQdef, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, by rw [← hc]; rfl⟩
    · rintro ⟨c, hc⟩; exact ⟨c, Subtype.ext (by rw [hc]; rfl)⟩
  have hbQ : ∀ b : R, IsUnitIn O (b : K) → b ∉ Q := by
    intro b hb hbQ
    obtain ⟨c, hc⟩ := (memQ b).1 hbQ
    apply hxO.2
    refine ⟨hxO.1, hx0, ?_⟩
    have hc0 : (c : K) ≠ 0 := by intro h0; apply hb.2.1; rw [hc, h0, zero_mul]
    have : x⁻¹ = (c : K) * (b : K)⁻¹ := by rw [hc]; field_simp
    rw [this]; exact Subalgebra.mul_mem _ (hRO c.2) hb.2.2
  have hprime : ∀ y z : K, y ∈ O → z ∈ O → (∃ w ∈ O, y * z = x * w) →
      (∃ w ∈ O, y = x * w) ∨ (∃ w ∈ O, z = x * w) := by
    rintro y z hy hz ⟨w, hw, hyz⟩
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 y hy
    obtain ⟨c, hc, d, hd, hdU, rfl⟩ := hloc.2 z hz
    obtain ⟨e, he, g, hg, hgU, rfl⟩ := hloc.2 w hw
    have hb0 := hbU.2.1
    have hd0 := hdU.2.1
    have hg0 := hgU.2.1
    have key : a * c * g = x * (e * b * d) := by
      field_simp at hyz
      linear_combination hyz
    have hmem : (⟨a, ha⟩ * ⟨c, hc⟩ * ⟨g, hg⟩ : R) ∈ Q :=
      (memQ _).2 ⟨⟨e, he⟩ * ⟨b, hb⟩ * ⟨d, hd⟩, by
        show a * c * g = e * b * d * x
        rw [key]; ring⟩
    rcases hQ.mem_or_mem hmem with hac | hgQ
    · rcases hQ.mem_or_mem hac with haQ | hcQ
      · obtain ⟨a', ha'⟩ := (memQ _).1 haQ
        refine Or.inl ⟨(a' : K) * (b : K)⁻¹, Subalgebra.mul_mem _ (hRO a'.2) hbU.2.2, ?_⟩
        show a / b = x * ((a' : K) * (b : K)⁻¹)
        rw [show a = (a' : K) * x from ha']; field_simp
      · obtain ⟨c', hc'⟩ := (memQ _).1 hcQ
        refine Or.inr ⟨(c' : K) * (d : K)⁻¹, Subalgebra.mul_mem _ (hRO c'.2) hdU.2.2, ?_⟩
        show c / d = x * ((c' : K) * (d : K)⁻¹)
        rw [show c = (c' : K) * x from hc']; field_simp
    · exact absurd hgQ (hbQ ⟨g, hg⟩ hgU)
  have hsub : ∃ w ∈ O, (f : K) = x * w := by
    by_contra hno
    rcases hval ((f : K) / x) with h | h
    · exact hno ⟨_, h, by field_simp⟩
    · have hf0 : (f : K) ≠ 0 := by
        intro h0; apply hno; exact ⟨0, O.zero_mem, by rw [h0, mul_zero]⟩
      rw [inv_div] at h
      rcases hprime (f : K) (x / f) hf.1 h ⟨1, O.one_mem, by field_simp⟩ with h1 | h1
      · exact hno h1
      · obtain ⟨w, hw, hw'⟩ := h1
        apply hf.2
        refine ⟨hf.1, hf0, ?_⟩
        have : (f : K)⁻¹ = w := by
          have := hw'
          field_simp at this
          field_simp
          linear_combination this
        rw [this]; exact hw
  obtain ⟨w, hw, hfw⟩ := hsub
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc.2 w hw
  have hmem : f * ⟨b, hb⟩ ∈ Q := (memQ _).2 ⟨⟨a, ha⟩, by
    show (f : K) * b = a * x
    rw [hfw]; field_simp [hbU.2.1]⟩
  rcases hQ.mem_or_mem hmem with h | h
  · exact h
  · exact absurd h (hbQ ⟨b, hb⟩ hbU)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
