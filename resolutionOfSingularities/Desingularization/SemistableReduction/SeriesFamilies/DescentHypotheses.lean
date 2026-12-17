import Desingularization.SemistableReduction.SeriesFamilies.SubalgebraSpanRadical
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure DescentHypotheses {σ : Type} (τ : SeriesAlgHom k K σ) (z ξ : Subalgebra k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) : Prop where
  move : IsDeformation τ
  pt : IsPoint z
  keep : PreservesCoeffs τ z
  gen : IsGenericTranslate τ z ξ
  sub : π z ⊆ z
  ne : ∃ f ∈ π z, f ≠ 0
  ext : π ξ = Desingularization.LogRegularModels.spanIn ξ (π z)
  hrad : ∀ f ∈ π z, HasCoeffsIn (Desingularization.LogRegularModels.radical z (π z)) (τ f)

section
variable {σ : Type} {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.isLocalizationOf (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (H : DescentHypotheses τ z ξ π) : IsLocalizationOf z ξ := (hB.spec_iff.mp H.gen.1).2

theorem DescentHypotheses.le (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (H : DescentHypotheses τ z ξ π) : z ≤ ξ := (H.isLocalizationOf hB).1

theorem DescentHypotheses.isPoint_localization (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (H : DescentHypotheses τ z ξ π) : IsPoint ξ := by
  obtain ⟨A, hA, hzA⟩ := H.pt
  exact ⟨A, hA, hB.trans hzA H.gen.1⟩

theorem DescentHypotheses.preservesCoeffs_localization (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) : PreservesCoeffs τ ξ :=
  hK.kloc τ H.move H.keep (H.isLocalizationOf hB)

theorem DescentHypotheses.ideal_subset_ideal_localization (H : DescentHypotheses τ z ξ π) : π z ⊆ π ξ := by
  rw [H.ext]
  exact subset_span _ _

theorem DescentHypotheses.localization_ideal_subset (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (H : DescentHypotheses τ z ξ π) : π ξ ⊆ ξ := by
  rw [H.ext]
  exact span_subset_subalgebra (H.sub.trans (H.le hB))

theorem DescentHypotheses.exists_ne_zero_mem_ideal (H : DescentHypotheses τ z ξ π) : ∃ f ∈ π ξ, f ≠ 0 := by
  obtain ⟨f, hf, h0⟩ := H.ne
  exact ⟨f, H.ideal_subset_ideal_localization hf, h0⟩

theorem DescentHypotheses.hasCoeffsIn_radical (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) :
    ∀ f ∈ π ξ, HasCoeffsIn (Desingularization.LogRegularModels.radical ξ (π ξ)) (τ f) := by
  have h1 : ∀ f ∈ π z, HasCoeffsIn (Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.radical ξ (π ξ))) (τ f) := by
    intro f hf d
    rw [span_radical]
    exact radical_mono (H.le hB) (H.ideal_subset_ideal_localization.trans (subset_span _ _)) (H.hrad f hf d)
  intro f hf
  rw [H.ext] at hf
  have := hK.kspan τ (H.preservesCoeffs_localization hB hK) h1 f hf
  rwa [span_radical] at this

theorem DescentHypotheses.mapsToUnitMultiple_of_mem_monomials (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π z) : MapsToUnitMultiple z τ m :=
  hK.kmono τ H.move H.pt H.keep H.sub H.ne H.hrad hm.1 hm.2.1 hm.2.2

theorem DescentHypotheses.mapsToUnitMultiple_localization_of_mem_monomials (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) :
    MapsToUnitMultiple ξ τ m :=
  hK.kmono τ H.move (H.isPoint_localization hB) (H.preservesCoeffs_localization hB hK) (H.localization_ideal_subset hB) H.exists_ne_zero_mem_ideal (H.hasCoeffsIn_radical hB hK) hm.1 hm.2.1 hm.2.2

theorem hasCoeffsIn_span_C_mul {R : Subalgebra k K} {S : Set K} {m : K} {u : MvPowerSeries σ K} (hu : HasCoeffsIn R u)
    (hm : m ∈ S) : HasCoeffsIn (Desingularization.LogRegularModels.spanIn R S) (C m * u) := by
  intro d
  rw [coeff_C_mul, mul_comm]
  exact mul_mem_span (hu d) (subset_span _ _ hm)

theorem DescentHypotheses.mem_monomials_and_isUnit_iff (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π z) :
    m ∈ Desingularization.LogRegularModels.monomials π ξ ∧ (Desingularization.LogRegularModels.IsUnitIn ξ m ↔ Desingularization.LogRegularModels.IsUnitIn z m) := by
  refine ⟨⟨H.le hB hm.1, hm.2.1, ?_⟩, ?_, isUnit_of_le (H.le hB)⟩
  · rw [H.ext]
    calc Desingularization.LogRegularModels.spanIn ξ (π z) ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.radical ξ {m}) :=
          span_mono (hm.2.2.trans (radical_mono (H.le hB) (subset_span _ _)))
      _ = Desingularization.LogRegularModels.radical ξ {m} := span_radical
  · intro hU
    obtain ⟨d, hd⟩ := (H.gen.2 m hm.1).mp hU
    obtain ⟨u, hu, -, hτ⟩ := H.mapsToUnitMultiple_of_mem_monomials hK hm
    rw [hτ, coeff_C_mul] at hd
    refine ⟨hm.1, hm.2.1, ?_⟩
    have : m⁻¹ = coeff d u * (m * coeff d u)⁻¹ := by
      have hu0 : coeff d u ≠ 0 := fun h => hd.2.1 (by rw [h, mul_zero])
      field_simp
    rw [this]
    exact mul_mem (hu d) hd.2.2

end

section
variable {σ : Type} [Finite σ] {τ : SeriesAlgHom k K σ} {z ξ : Subalgebra k K} {π : Desingularization.LogRegularModels.IdealSheaf k K}

theorem DescentHypotheses.exists_monomial_div_isUnit_of_mem_monomials (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π ξ) :
    ∃ m' ∈ Desingularization.LogRegularModels.monomials π z, Desingularization.LogRegularModels.IsUnitIn ξ (m / m') ∧ (Desingularization.LogRegularModels.IsUnitIn ξ m ↔ Desingularization.LogRegularModels.IsUnitIn z m') := by
  obtain ⟨u, hu, -, hτ⟩ := H.mapsToUnitMultiple_localization_of_mem_monomials hB hK hm
  set I : Set K := {f | f ∈ z ∧ f ∈ Desingularization.LogRegularModels.spanIn ξ {m}} with hIdef
  have hIk : PreservesCoeffs τ I := by
    rintro f ⟨hfz, hfm⟩ d
    refine ⟨H.keep f hfz d, ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_span_singleton.mp hfm
    rw [map_mul, hτ]
    have h1 : HasCoeffsIn (Desingularization.LogRegularModels.spanIn ξ {m}) (C m * u) := hasCoeffsIn_span_C_mul (S := {m}) hu (Set.mem_singleton m)
    have h2 : HasCoeffsIn ξ (τ a) := H.preservesCoeffs_localization hB hK a ha
    have h3 := hA.coefIn_mul (K := K) (R := ξ) (S := {m}) (F := τ a) (G := C m * u) h2 h1
    exact h3 d
  have hIz : I ⊆ z := fun f hf => hf.1
  have hIs : Desingularization.LogRegularModels.spanIn z I = I := span_setOf_mem_and_mem_span_of_le (H.le hB) _
  obtain ⟨a, haz, b, hbz, hbU, hmab⟩ := (H.isLocalizationOf hB).2 m hm.1
  have hb0 : b ≠ 0 := hbU.2.1
  have ha : a = b * m := by rw [hmab]; field_simp
  have haI : a ∈ I := ⟨haz, mem_span_singleton.mpr ⟨b, hbU.1, ha⟩⟩
  have hmI : m ∈ Desingularization.LogRegularModels.spanIn ξ I := by
    have : m = b⁻¹ * a := by rw [ha]; field_simp
    rw [this]
    exact mul_mem_span hbU.2.2 (subset_span _ _ haI)
  have hIm : Desingularization.LogRegularModels.spanIn ξ I = Desingularization.LogRegularModels.spanIn ξ {m} := by
    refine Set.Subset.antisymm ?_ ?_
    · calc Desingularization.LogRegularModels.spanIn ξ I ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn ξ {m}) := span_mono (fun f hf => hf.2)
        _ = _ := span_idem _ _
    · calc Desingularization.LogRegularModels.spanIn ξ {m} ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn ξ I) := span_mono (Set.singleton_subset_iff.mpr hmI)
        _ = _ := span_idem _ _
  obtain ⟨g, hgI, hIg⟩ := hK.exists_eq_span_singleton_of_isGenericTranslate τ H.move H.pt H.keep H.gen hIz hIs hIk hIm
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hIg] at haI
    obtain ⟨c, -, hc⟩ := mem_span_singleton.mp haI
    rw [mul_zero, ha] at hc
    exact mul_ne_zero hb0 hm.2.1 hc
  obtain ⟨c, hc, hgc⟩ := mem_span_singleton.mp hgI.2
  have hmg : m ∈ Desingularization.LogRegularModels.spanIn ξ {g} := by
    rw [← span_span_of_le (H.le hB), ← hIg]
    exact hmI
  obtain ⟨h, hh, hmh⟩ := mem_span_singleton.mp hmg
  have hmu : Desingularization.LogRegularModels.IsUnitIn ξ (m / g) := by
    refine ⟨?_, div_ne_zero hm.2.1 hg0, ?_⟩
    · rw [hmh, mul_div_assoc, div_self hg0, mul_one]
      exact hh
    · rw [inv_div, hgc, mul_div_assoc, div_self hm.2.1, mul_one]
      exact hc
  refine ⟨g, ⟨hgI.1, hg0, ?_⟩, hmu, ?_, ?_⟩
  · intro f hf
    obtain ⟨-, n, hn⟩ := hm.2.2 (H.ideal_subset_ideal_localization hf)
    refine ⟨H.sub hf, n, ?_⟩
    have : f ^ n ∈ I := ⟨pow_mem (H.sub hf) n, hn⟩
    rwa [hIg] at this
  · intro hU
    have h1 : (1 : K) ∈ I :=
      ⟨one_mem z, mem_span_singleton.mpr ⟨m⁻¹, hU.2.2, (inv_mul_cancel₀ hm.2.1).symm⟩⟩
    rw [hIg] at h1
    obtain ⟨e, he, he1⟩ := mem_span_singleton.mp h1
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
    exact mul_mem ((H.le hB) hU.2.2) hc

theorem DescentHypotheses.span_nonUnit_monomials_inter_eq (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k) (H : DescentHypotheses τ z ξ π) :
    Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.monomials π ξ ∩ Desingularization.LogRegularModels.nonUnits ξ) ∩ z = Desingularization.LogRegularModels.spanIn z (Desingularization.LogRegularModels.monomials π z ∩ Desingularization.LogRegularModels.nonUnits z) := by
  set P := Desingularization.LogRegularModels.monomials π z ∩ Desingularization.LogRegularModels.nonUnits z with hP
  have hPz : P ⊆ z := fun f hf => hf.1.1
  have ha : Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.monomials π ξ ∩ Desingularization.LogRegularModels.nonUnits ξ) = Desingularization.LogRegularModels.spanIn ξ P := by
    refine Set.Subset.antisymm ?_ ?_
    · refine span_subset ?_ (zero_mem_span _ _) (fun _ hx _ hy => add_mem_span hx hy)
        (fun _ ha _ hx => mul_mem_span ha hx)
      rintro m ⟨hm, hmN⟩
      obtain ⟨m', hm', hu, hiff⟩ := H.exists_monomial_div_isUnit_of_mem_monomials hB hA hK hm
      have hm'P : m' ∈ P := ⟨hm', hm'.1, fun h => hmN.2 (hiff.mpr h)⟩
      have : m = m / m' * m' := by field_simp [hm'.2.1]
      rw [this]
      exact mul_mem_span hu.1 (subset_span _ _ hm'P)
    · refine span_mono ?_
      rintro m ⟨hm, hmN⟩
      obtain ⟨h1, h2⟩ := H.mem_monomials_and_isUnit_iff hB hK hm
      exact ⟨h1, h1.1, fun h => hmN.2 (h2.mp h)⟩
  rw [ha]
  have hsc : ∀ R : Subalgebra k K, z ≤ R → ∀ f ∈ P, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R P) (τ f) := by
    intro R hR f hf
    obtain ⟨u, hu, -, hτ⟩ := H.mapsToUnitMultiple_of_mem_monomials hK hf.1
    rw [hτ]
    exact hasCoeffsIn_span_C_mul (fun d => hR (hu d)) hf
  refine Set.Subset.antisymm ?_
    (fun f hf => ⟨span_mono_subalgebra (H.le hB) hf, span_subset_subalgebra hPz hf⟩)
  have hI'k : PreservesCoeffs τ {f | f ∈ z ∧ f ∈ Desingularization.LogRegularModels.spanIn ξ P} := by
    rintro f ⟨hfz, hfP⟩ d
    exact ⟨H.keep f hfz d, hK.kspan τ (H.preservesCoeffs_localization hB hK) (hsc ξ (H.le hB)) f hfP d⟩
  have hIk : PreservesCoeffs τ (Desingularization.LogRegularModels.spanIn z P) := fun f hf => hK.kspan τ H.keep (hsc z le_rfl) f hf
  have := hK.ff τ H.move H.pt H.keep H.gen (span_subset_subalgebra hPz)
    (fun f (hf : f ∈ {f | f ∈ z ∧ f ∈ Desingularization.LogRegularModels.spanIn ξ P}) => hf.1) (span_idem _ _)
    (span_setOf_mem_and_mem_span_of_le (H.le hB) _) hIk hI'k (by
      rw [span_span_of_le (H.le hB)]
      calc Desingularization.LogRegularModels.spanIn ξ {f | f ∈ z ∧ f ∈ Desingularization.LogRegularModels.spanIn ξ P} ⊆ Desingularization.LogRegularModels.spanIn ξ (Desingularization.LogRegularModels.spanIn ξ P) :=
            span_mono (fun f hf => hf.2)
        _ = _ := span_idem _ _)
  rintro f ⟨hf1, hf2⟩
  exact this ⟨hf2, hf1⟩

end
end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
