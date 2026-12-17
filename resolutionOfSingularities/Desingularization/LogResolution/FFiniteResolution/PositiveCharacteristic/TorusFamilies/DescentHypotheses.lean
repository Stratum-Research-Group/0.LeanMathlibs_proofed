import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInRadicalIn
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure DescentHypotheses {σ : Type} (τ : PowerSeriesHom k K σ) (z ξ : Subalgebra k K) (π : IdealSheaf k K) : Prop where
  move : IsConstantCoeffSection τ
  pt : IsPoint z
  keep : Preserves τ z
  gen : IsGenericTranslate τ z ξ
  sub : π z ⊆ z
  ne : ∃ f ∈ π z, f ≠ 0
  ext : π ξ = spanIn ξ (π z)
  hrad : ∀ f ∈ π z, HasCoeffsIn (GlobalPresentations.radicalIn z (π z)) (τ f)

section
variable {σ : Type} {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.isLocalizationOf (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : IsLocalizationOf z ξ :=
  (hB.spec_iff.mp H.gen.1).2

theorem DescentHypotheses.le_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : z ≤ ξ :=
  (H.isLocalizationOf hB).1

theorem DescentHypotheses.isPoint_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : IsPoint ξ := by
  obtain ⟨A, hA, hzA⟩ := H.pt
  exact ⟨A, hA, hB.trans hzA H.gen.1⟩

theorem DescentHypotheses.preserves_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) : Preserves τ ξ :=
  hK.kloc τ H.move H.keep (H.isLocalizationOf hB)

theorem DescentHypotheses.ideal_mono (H : DescentHypotheses τ z ξ π) : π z ⊆ π ξ := by
  rw [H.ext]
  exact subset_spanIn _ _

theorem DescentHypotheses.ideal_subset_localization (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (H : DescentHypotheses τ z ξ π) : π ξ ⊆ ξ := by
  rw [H.ext]
  exact spanIn_subset_of_subset (H.sub.trans (H.le_localization hB))

theorem DescentHypotheses.exists_ne_zero_mem_ideal (H : DescentHypotheses τ z ξ π) : ∃ f ∈ π ξ, f ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := H.ne
  exact ⟨f, H.ideal_mono hf, h0⟩

theorem DescentHypotheses.hasCoeffsIn_radicalIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) :
    ∀ f ∈ π ξ, HasCoeffsIn (radicalIn ξ (π ξ)) (τ f) := by
  have h1 : ∀ f ∈ π z, HasCoeffsIn (spanIn ξ (radicalIn ξ (π ξ))) (τ f) := by
    intro f hf d
    rw [spanIn_radicalIn]
    exact radicalIn_mono (H.le_localization hB) (H.ideal_mono.trans (subset_spanIn _ _)) (H.hrad f hf d)
  intro f hf
  rw [H.ext] at hf
  have := hK.kspan τ (H.preserves_localization hB hK) h1 f hf
  rwa [spanIn_radicalIn] at this

theorem DescentHypotheses.isUnitMultiple_of_mem_monomials (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K} (hm : m ∈ monomials π z) :
    IsUnitMultiple z τ m :=
  hK.kmono τ H.move H.pt H.keep H.sub H.ne H.hrad hm.1 hm.2.1 hm.2.2

theorem DescentHypotheses.isUnitMultiple_localization_of_mem_monomials (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K}
    (hm : m ∈ monomials π ξ) : IsUnitMultiple ξ τ m :=
  hK.kmono τ H.move (H.isPoint_localization hB) (H.preserves_localization hB hK) (H.ideal_subset_localization hB) H.exists_ne_zero_mem_ideal (H.hasCoeffsIn_radicalIn hB hK)
    hm.1 hm.2.1 hm.2.2

theorem hasCoeffsIn_C_mul_spanIn {R : Subalgebra k K} {S : Set K} {m : K} {u : MvPowerSeries σ K}
    (hu : HasCoeffsIn R u) (hm : m ∈ S) : HasCoeffsIn (spanIn R S) (C m * u) := by
  intro d
  rw [coeff_C_mul, mul_comm]
  exact mul_mem_spanIn (hu d) (subset_spanIn _ _ hm)

theorem DescentHypotheses.mem_monomials_and_isUnitIn_iff (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K}
    (hm : m ∈ monomials π z) : m ∈ monomials π ξ ∧ (IsUnitIn ξ m ↔ IsUnitIn z m) := by
  refine ⟨⟨H.le_localization hB hm.1, hm.2.1, ?_⟩, ?_, isUnitIn_mono (H.le_localization hB)⟩
  · rw [H.ext]
    calc spanIn ξ (π z) ⊆ spanIn ξ (radicalIn ξ {m}) :=
          spanIn_mono (hm.2.2.trans (radicalIn_mono (H.le_localization hB) (subset_spanIn _ _)))
      _ = radicalIn ξ {m} := spanIn_radicalIn
  · intro hU
    obtain ⟨d, hd⟩ := (H.gen.2 m hm.1).mp hU
    obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_of_mem_monomials hK hm
    rw [hτ, coeff_C_mul] at hd
    refine ⟨hm.1, hm.2.1, ?_⟩
    have : m⁻¹ = coeff d u * (m * coeff d u)⁻¹ := by
      have hu0 : coeff d u ≠ 0 := fun h => hd.2.1 (by rw [h, mul_zero])
      field_simp
    rw [this]
    exact mul_mem (hu d) hd.2.2

end

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom k K σ} {z ξ : Subalgebra k K} {π : IdealSheaf k K}

theorem DescentHypotheses.exists_monomials_div_isUnitIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K}
    (hm : m ∈ monomials π ξ) :
    ∃ m' ∈ monomials π z, IsUnitIn ξ (m / m') ∧ (IsUnitIn ξ m ↔ IsUnitIn z m') := by
  obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_localization_of_mem_monomials hB hK hm
  set I : Set K := {f | f ∈ z ∧ f ∈ spanIn ξ {m}} with hIdef
  have hIk : Preserves τ I := by
    rintro f ⟨hfz, hfm⟩ d
    refine ⟨H.keep f hfz d, ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_spanIn_singleton.mp hfm
    rw [map_mul, hτ]
    have h1 : HasCoeffsIn (spanIn ξ {m}) (C m * u) :=
      hasCoeffsIn_C_mul_spanIn (S := {m}) hu (Set.mem_singleton m)
    have h2 : HasCoeffsIn ξ (τ a) := H.preserves_localization hB hK a ha
    have h3 := hA.coefIn_mul (K := K) (R := ξ) (S := {m}) (F := τ a) (G := C m * u) h2 h1
    exact h3 d
  have hIz : I ⊆ z := fun f hf => hf.1
  have hIs : spanIn z I = I := spanIn_setOf_mem_spanIn_of_le (H.le_localization hB) _
  obtain ⟨a, haz, b, hbz, hbU, hmab⟩ := (H.isLocalizationOf hB).2 m hm.1
  have hb0 : b ≠ 0 := hbU.2.1
  have ha : a = b * m := by
    rw [hmab]
    field_simp
  have haI : a ∈ I := ⟨haz, mem_spanIn_singleton.mpr ⟨b, hbU.1, ha⟩⟩
  have hmI : m ∈ spanIn ξ I := by
    have : m = b⁻¹ * a := by
      rw [ha]
      field_simp
    rw [this]
    exact mul_mem_spanIn hbU.2.2 (subset_spanIn _ _ haI)
  have hIm : spanIn ξ I = spanIn ξ {m} := by
    refine Set.Subset.antisymm ?_ ?_
    · calc spanIn ξ I ⊆ spanIn ξ (spanIn ξ {m}) := spanIn_mono (fun f hf => hf.2)
        _ = _ := spanIn_idem _ _
    · calc spanIn ξ {m} ⊆ spanIn ξ (spanIn ξ I) :=
            spanIn_mono (Set.singleton_subset_iff.mpr hmI)
        _ = _ := spanIn_idem _ _
  obtain ⟨g, hgI, hIg⟩ := hK.exists_eq_span_singleton_of_isGenericTranslate τ H.move H.pt H.keep H.gen hIz hIs hIk hIm
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hIg] at haI
    obtain ⟨c, -, hc⟩ := mem_spanIn_singleton.mp haI
    rw [mul_zero, ha] at hc
    exact mul_ne_zero hb0 hm.2.1 hc
  obtain ⟨c, hc, hgc⟩ := mem_spanIn_singleton.mp hgI.2
  have hmg : m ∈ spanIn ξ {g} := by
    rw [← spanIn_spanIn_of_le (H.le_localization hB), ← hIg]
    exact hmI
  obtain ⟨h, hh, hmh⟩ := mem_spanIn_singleton.mp hmg
  have hmu : IsUnitIn ξ (m / g) := by
    refine ⟨?_, div_ne_zero hm.2.1 hg0, ?_⟩
    · rw [hmh, mul_div_assoc, div_self hg0, mul_one]
      exact hh
    · rw [inv_div, hgc, mul_div_assoc, div_self hm.2.1, mul_one]
      exact hc
  refine ⟨g, ⟨hgI.1, hg0, ?_⟩, hmu, ?_, ?_⟩
  · intro f hf
    obtain ⟨-, n, hn⟩ := hm.2.2 (H.ideal_mono hf)
    refine ⟨H.sub hf, n, ?_⟩
    have : f ^ n ∈ I := ⟨pow_mem (H.sub hf) n, hn⟩
    rwa [hIg] at this
  · intro hU
    have h1 : (1 : K) ∈ I :=
      ⟨one_mem z, mem_spanIn_singleton.mpr ⟨m⁻¹, hU.2.2, (inv_mul_cancel₀ hm.2.1).symm⟩⟩
    rw [hIg] at h1
    obtain ⟨e, he, he1⟩ := mem_spanIn_singleton.mp h1
    refine ⟨hgI.1, hg0, ?_⟩
    have : g⁻¹ = e := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hg0]
      exact he1.symm
    rw [this]
    exact he
  · intro hU
    refine ⟨hm.1, hm.2.1, ?_⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hg0 (by rw [hgc, zero_mul])
    have : m⁻¹ = g⁻¹ * c := by
      rw [hgc, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    rw [this]
    exact mul_mem ((H.le_localization hB) hU.2.2) hc

theorem DescentHypotheses.spanIn_monomials_nonUnitsIn_inter_eq (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (H : DescentHypotheses τ z ξ π) :
    spanIn ξ (monomials π ξ ∩ nonUnitsIn ξ) ∩ z = spanIn z (monomials π z ∩ nonUnitsIn z) := by
  set P := monomials π z ∩ nonUnitsIn z with hP
  have hPz : P ⊆ z := fun f hf => hf.1.1
  have ha : spanIn ξ (monomials π ξ ∩ nonUnitsIn ξ) = spanIn ξ P := by
    refine Set.Subset.antisymm ?_ ?_
    · refine spanIn_subset_of_closed ?_ (zero_mem_spanIn _ _) (fun _ hx _ hy => add_mem_spanIn hx hy)
        (fun _ ha _ hx => mul_mem_spanIn ha hx)
      rintro m ⟨hm, hmN⟩
      obtain ⟨m', hm', hu, hiff⟩ := H.exists_monomials_div_isUnitIn hB hA hK hm
      have hm'P : m' ∈ P := ⟨hm', hm'.1, fun h => hmN.2 (hiff.mpr h)⟩
      have : m = m / m' * m' := by field_simp [hm'.2.1]
      rw [this]
      exact mul_mem_spanIn hu.1 (subset_spanIn _ _ hm'P)
    · refine spanIn_mono ?_
      rintro m ⟨hm, hmN⟩
      obtain ⟨h1, h2⟩ := H.mem_monomials_and_isUnitIn_iff hB hK hm
      exact ⟨h1, h1.1, fun h => hmN.2 (h2.mp h)⟩
  rw [ha]
  have hsc : ∀ R : Subalgebra k K, z ≤ R → ∀ f ∈ P, HasCoeffsIn (spanIn R P) (τ f) := by
    intro R hR f hf
    obtain ⟨u, hu, -, hτ⟩ := H.isUnitMultiple_of_mem_monomials hK hf.1
    rw [hτ]
    exact hasCoeffsIn_C_mul_spanIn (fun d => hR (hu d)) hf
  refine Set.Subset.antisymm ?_
    (fun f hf => ⟨spanIn_subset_spanIn_of_le (H.le_localization hB) hf, spanIn_subset_of_subset hPz hf⟩)
  have hI'k : Preserves τ {f | f ∈ z ∧ f ∈ spanIn ξ P} := by
    rintro f ⟨hfz, hfP⟩ d
    exact ⟨H.keep f hfz d, hK.kspan τ (H.preserves_localization hB hK) (hsc ξ (H.le_localization hB)) f hfP d⟩
  have hIk : Preserves τ (spanIn z P) := fun f hf => hK.kspan τ H.keep (hsc z le_rfl) f hf
  have := hK.ff τ H.move H.pt H.keep H.gen (spanIn_subset_of_subset hPz) (fun f (hf : f ∈ {f | f ∈ z ∧ f ∈ spanIn ξ P}) => hf.1)
    (spanIn_idem _ _) (spanIn_setOf_mem_spanIn_of_le (H.le_localization hB) _) hIk hI'k (by
      rw [spanIn_spanIn_of_le (H.le_localization hB)]
      calc spanIn ξ {f | f ∈ z ∧ f ∈ spanIn ξ P} ⊆ spanIn ξ (spanIn ξ P) :=
            spanIn_mono (fun f hf => hf.2)
        _ = _ := spanIn_idem _ _)
  rintro f ⟨hf1, hf2⟩
  exact this ⟨hf2, hf1⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
