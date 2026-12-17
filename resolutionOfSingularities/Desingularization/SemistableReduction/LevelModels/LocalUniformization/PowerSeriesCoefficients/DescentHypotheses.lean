import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanInSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ContractionFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

structure Hypotheses {σ : Type} (τ : PowerSeriesHom vk K σ) (z ξ : Subalgebra vk.integer K) (π : IdealSheaf vk K) : Prop where
  move : IsDeformationMap τ
  lev : MapsFieldOfDefinitionToPowerSeries vk ⇑τ
  pt : IsPoint z
  keep : MapsCoeffsInto τ z
  gen : IsGenericTranslate τ z ξ
  sub : π z ⊆ z
  ne : ∃ f ∈ π z, f ≠ 0
  ext : π ξ = span ξ (π z)
  hrad : ∀ f ∈ π z, HasCoeffsIn (GlobalPrincipalization.radical z (π z)) (τ f)
  vert : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ nonunitsIn z
  exists_eq_span_singleton_of_isGenericTranslate : IsPrincipalAt π z
  pkeep : MapsCoeffsInto τ (π z)
  rξ : algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) ∈ GlobalPrincipalization.radical ξ (π ξ)

section
variable {σ : Type} {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.isLocalizationOf (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (H : Hypotheses τ z ξ π) : IsLocalizationOf z ξ := (hB.spec_iff.mp H.gen.1).2

theorem Hypotheses.le (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (H : Hypotheses τ z ξ π) : z ≤ ξ := (H.isLocalizationOf hB).1

theorem Hypotheses.isPoint_larger (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (H : Hypotheses τ z ξ π) : IsPoint ξ := by
  obtain ⟨A, hA, hzA⟩ := H.pt
  exact ⟨A, hA, hB.trans hzA H.gen.1⟩

theorem Hypotheses.mapsCoeffsInto_larger (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) : MapsCoeffsInto τ ξ :=
  hK.kloc τ H.move H.keep (H.isLocalizationOf hB)

theorem Hypotheses.ideal_subset_ideal_larger (H : Hypotheses τ z ξ π) : π z ⊆ π ξ := by
  rw [H.ext]; exact subset_span _ _

theorem Hypotheses.ideal_larger_subset (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (H : Hypotheses τ z ξ π) : π ξ ⊆ ξ := by
  rw [H.ext]; exact span_subset_subalgebra_of_subset (H.sub.trans (H.le hB))

theorem scalesByUnit_mul {R : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {f f' : K} (h : ScalesByUnit R τ f) (h' : ScalesByUnit R τ f') :
    ScalesByUnit R τ (f * f') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu'1, hτ'⟩ := h'
  refine ⟨u * u', fun d => ?_, by rw [map_mul, hu1, hu'1, one_mul], by rw [map_mul, hτ, hτ', map_mul]; ring⟩
  classical
  rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (hu _) (hu' _)

theorem scalesByUnit_pow {R : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {f : K} (h : ScalesByUnit R τ f) (n : ℕ) :
    ScalesByUnit R τ (f ^ n) := by
  induction n with
  | zero =>
    refine ⟨1, fun d => ?_, map_one _, by rw [pow_zero, map_one, map_one, one_mul]⟩
    classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  | succ n ih => rw [pow_succ]; exact scalesByUnit_mul τ ih h

theorem Hypotheses.exists_generator_scalesByUnit (H : Hypotheses τ z ξ π) : ∃ g, g ≠ 0 ∧ π z = span z {g} ∧ ScalesByUnit z τ g := by
  obtain ⟨g, hg⟩ := H.exists_eq_span_singleton_of_isGenericTranslate
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨f, hf, hf0⟩ := H.ne
    rw [hg] at hf
    obtain ⟨a, -, rfl⟩ := mem_span_singleton.mp hf
    exact hf0 (mul_zero a)
  refine ⟨g, hg0, hg, C g⁻¹ * τ g, fun d => ?_, ?_, ?_⟩
  · have hgπ : g ∈ π z := by rw [hg]; exact subset_span _ _ rfl
    have := H.pkeep g hgπ d
    rw [hg] at this
    obtain ⟨a, ha, hae⟩ := mem_span_singleton.mp this
    rw [coeff_C_mul, hae, mul_comm a g, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul]; exact ha
  · rw [map_mul, constantCoeff_C, H.move g, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem Hypotheses.scalesByUnit_of_mem_monomials [Finite σ] (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) {m : K} (hm : m ∈ monomials π z) : ScalesByUnit z τ m := by
  obtain ⟨g, hg0, hg, hgs⟩ := H.exists_generator_scalesByUnit
  have hgπ : g ∈ π z := by rw [hg]; exact subset_span _ _ rfl
  obtain ⟨-, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨c, hc, hce⟩ := mem_span_singleton.mp hn
  have hs : ScalesByUnit z τ (m * c) := by rw [mul_comm, ← hce]; exact scalesByUnit_pow τ hgs n
  exact hK.kmono τ H.move H.lev H.pt H.keep hm.1 hc (by rw [mul_comm, ← hce]; exact pow_ne_zero _ hg0) hs

theorem Hypotheses.scalesByUnit_of_mem_monomials_larger [Finite σ] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) {m : K} (hm : m ∈ monomials π ξ) :
    ScalesByUnit ξ τ m := by
  obtain ⟨g, hg0, hg, u, hu, hu1, hτ⟩ := H.exists_generator_scalesByUnit
  have hgs : ScalesByUnit ξ τ g := ⟨u, fun d => H.le hB (hu d), hu1, hτ⟩
  have hgπ : g ∈ π ξ := H.ideal_subset_ideal_larger (by rw [hg]; exact subset_span _ _ rfl)
  obtain ⟨-, n, hn⟩ := hm.2.2 hgπ
  obtain ⟨c, hc, hce⟩ := mem_span_singleton.mp hn
  have hs : ScalesByUnit ξ τ (m * c) := by rw [mul_comm, ← hce]; exact scalesByUnit_pow τ hgs n
  exact hK.kmono τ H.move H.lev (H.isPoint_larger hB) (H.mapsCoeffsInto_larger hB hK) hm.1 hc (by rw [mul_comm, ← hce]; exact pow_ne_zero _ hg0) hs

theorem hasCoeffsIn_span_C_mul {R : Subalgebra vk.integer K} {S : Set K} {m : K} {u : MvPowerSeries σ K} (hu : HasCoeffsIn R u)
    (hm : m ∈ S) : HasCoeffsIn (span R S) (C m * u) := by
  intro d
  rw [coeff_C_mul, mul_comm]
  exact mul_mem_span (hu d) (subset_span _ _ hm)

theorem Hypotheses.mem_monomials_and_isUnitIn_iff_of_mem_monomials [Finite σ] (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) {m : K} (hm : m ∈ monomials π z) :
    m ∈ monomials π ξ ∧ (IsUnitIn ξ m ↔ IsUnitIn z m) := by
  refine ⟨⟨H.le hB hm.1, hm.2.1, ?_⟩, ?_, isUnitIn_mono (H.le hB)⟩
  · rw [H.ext]
    calc span ξ (π z) ⊆ span ξ (radical ξ {m}) :=
          span_mono (hm.2.2.trans (radical_mono (H.le hB) (subset_span _ _)))
      _ = radical ξ {m} := span_radical
  · intro hU
    obtain ⟨d, hd⟩ := (H.gen.2 m hm.1).mp hU
    obtain ⟨u, hu, -, hτ⟩ := H.scalesByUnit_of_mem_monomials hK hm
    rw [hτ, coeff_C_mul] at hd
    refine ⟨hm.1, hm.2.1, ?_⟩
    have : m⁻¹ = coeff d u * (m * coeff d u)⁻¹ := by
      have hu0 : coeff d u ≠ 0 := fun h => hd.2.1 (by rw [h, mul_zero])
      field_simp
    rw [this]; exact mul_mem (hu d) hd.2.2

end

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.exists_mem_monomials_isUnitIn_div (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hC : ContractionFinitelyGenerated vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ)
    (hc : ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ π z) (H : Hypotheses τ z ξ π) {m : K} (hm : m ∈ monomials π ξ) :
    ∃ m' ∈ monomials π z, IsUnitIn ξ (m / m') ∧ (IsUnitIn ξ m ↔ IsUnitIn z m') := by
  obtain ⟨u, hu, -, hτ⟩ := H.scalesByUnit_of_mem_monomials_larger hB hK hm
  set I : Set K := {f | f ∈ z ∧ f ∈ span ξ {m}} with hIdef
  have hIk : MapsCoeffsInto τ I := by
    rintro f ⟨hfz, hfm⟩ d
    refine ⟨H.keep f hfz d, ?_⟩
    obtain ⟨a, ha, rfl⟩ := mem_span_singleton.mp hfm
    rw [map_mul, hτ]
    have h1 : HasCoeffsIn (span ξ {m}) (C m * u) := hasCoeffsIn_span_C_mul (S := {m}) hu (Set.mem_singleton m)
    have h2 : HasCoeffsIn ξ (τ a) := H.mapsCoeffsInto_larger hB hK a ha
    have h3 := hA.coefIn_mul (K := K) (R := ξ) (S := {m}) (F := τ a) (G := C m * u) h2 h1
    exact h3 d
  have hIz : I ⊆ z := fun f hf => hf.1
  have hIs : span z I = I := span_contraction_eq_of_le (H.le hB) _
  obtain ⟨a, haz, b, hbz, hbU, hmab⟩ := (H.isLocalizationOf hB).2 m hm.1
  have hb0 : b ≠ 0 := hbU.2.1
  have ha : a = b * m := by rw [hmab]; field_simp
  have haI : a ∈ I := ⟨haz, mem_span_singleton.mpr ⟨b, hbU.1, ha⟩⟩
  have hmI : m ∈ span ξ I := by
    have : m = b⁻¹ * a := by rw [ha]; field_simp
    rw [this]; exact mul_mem_span hbU.2.2 (subset_span _ _ haI)
  have hIm : span ξ I = span ξ {m} := by
    refine Set.Subset.antisymm ?_ ?_
    · calc span ξ I ⊆ span ξ (span ξ {m}) := span_mono (fun f hf => hf.2)
        _ = _ := span_span_self _ _
    · calc span ξ {m} ⊆ span ξ (span ξ I) := span_mono (Set.singleton_subset_iff.mpr hmI)
        _ = _ := span_span_self _ _
  have hcm : ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ span ξ {m} := by
    obtain ⟨c, hc0, hc1, hcπ⟩ := hc
    obtain ⟨-, n, hn⟩ := hm.2.2 (H.ideal_subset_ideal_larger hcπ)
    refine ⟨c ^ (n + 1), pow_ne_zero _ hc0, by rw [map_pow]; exact pow_lt_one₀ zero_le hc1 (Nat.succ_ne_zero n), ?_⟩
    rw [pow_succ', map_mul, map_pow]; exact mul_mem_span (H.le hB (H.sub hcπ)) hn
  obtain ⟨g, hgI, hIg⟩ : ∃ g' ∈ I, I = span z {g'} := hK.exists_eq_span_singleton_of_isGenericTranslate τ H.move H.pt H.keep H.gen hL
    (hC H.pt H.gen.1 {m} (Set.finite_singleton m) (Set.singleton_subset_iff.mpr hm.1) hcm) hIz hIs hIk hIm
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hIg] at haI
    obtain ⟨c, -, hc⟩ := mem_span_singleton.mp haI
    rw [mul_zero, ha] at hc
    exact mul_ne_zero hb0 hm.2.1 hc
  obtain ⟨c, hc, hgc⟩ := mem_span_singleton.mp hgI.2
  have hmg : m ∈ span ξ {g} := by
    rw [← span_span_of_le (H.le hB), ← hIg]; exact hmI
  obtain ⟨h, hh, hmh⟩ := mem_span_singleton.mp hmg
  have hmu : IsUnitIn ξ (m / g) := by
    refine ⟨?_, div_ne_zero hm.2.1 hg0, ?_⟩
    · rw [hmh, mul_div_assoc, div_self hg0, mul_one]; exact hh
    · rw [inv_div, hgc, mul_div_assoc, div_self hm.2.1, mul_one]; exact hc
  refine ⟨g, ⟨hgI.1, hg0, ?_⟩, hmu, ?_, ?_⟩
  · intro f hf
    obtain ⟨-, n, hn⟩ := hm.2.2 (H.ideal_subset_ideal_larger hf)
    refine ⟨H.sub hf, n, ?_⟩
    have : f ^ n ∈ I := ⟨pow_mem (H.sub hf) n, hn⟩
    rwa [hIg] at this
  · intro hU
    have h1 : (1 : K) ∈ I := ⟨one_mem z, mem_span_singleton.mpr ⟨m⁻¹, hU.2.2, (inv_mul_cancel₀ hm.2.1).symm⟩⟩
    rw [hIg] at h1
    obtain ⟨e, he, he1⟩ := mem_span_singleton.mp h1
    refine ⟨hgI.1, hg0, ?_⟩
    have : g⁻¹ = e := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hg0]; exact he1.symm
    rw [this]; exact he
  · intro hU
    refine ⟨hm.1, hm.2.1, ?_⟩
    have hc0 : c ≠ 0 := by rintro rfl; exact hg0 (by rw [hgc, zero_mul])
    have : m⁻¹ = g⁻¹ * c := by rw [hgc, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    rw [this]; exact mul_mem ((H.le hB) hU.2.2) hc

theorem Hypotheses.span_monomials_inter_nonunitsIn_inter_eq (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hA : CoeffSpanProperties vk) (hK : CoeffPreservationProperties vk) (hC : ContractionFinitelyGenerated vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ)
    (hc : ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ π z) (H : Hypotheses τ z ξ π) :
    span ξ (monomials π ξ ∩ nonunitsIn ξ) ∩ z = span z (monomials π z ∩ nonunitsIn z) := by
  set P := monomials π z ∩ nonunitsIn z with hP
  have hPz : P ⊆ z := fun f hf => hf.1.1
  have ha : span ξ (monomials π ξ ∩ nonunitsIn ξ) = span ξ P := by
    refine Set.Subset.antisymm ?_ ?_
    · refine span_subset_of_subset_of_closed ?_ (zero_mem_span _ _) (fun _ hx _ hy => add_mem_span hx hy)
        (fun _ ha _ hx => mul_mem_span ha hx)
      rintro m ⟨hm, hmN⟩
      obtain ⟨m', hm', hu, hiff⟩ := H.exists_mem_monomials_isUnitIn_div hB hA hK hC hL hc hm
      have hm'P : m' ∈ P := ⟨hm', hm'.1, fun h => hmN.2 (hiff.mpr h)⟩
      have : m = m / m' * m' := by field_simp [hm'.2.1]
      rw [this]; exact mul_mem_span hu.1 (subset_span _ _ hm'P)
    · refine span_mono ?_
      rintro m ⟨hm, hmN⟩
      obtain ⟨h1, h2⟩ := H.mem_monomials_and_isUnitIn_iff_of_mem_monomials hB hK hm
      exact ⟨h1, h1.1, fun h => hmN.2 (h2.mp h)⟩
  rw [ha]
  have hsc : ∀ R : Subalgebra vk.integer K, z ≤ R → ∀ f ∈ P, HasCoeffsIn (span R P) (τ f) := by
    intro R hR f hf
    obtain ⟨u, hu, -, hτ⟩ := H.scalesByUnit_of_mem_monomials hK hf.1
    rw [hτ]; exact hasCoeffsIn_span_C_mul (fun d => hR (hu d)) hf
  refine Set.Subset.antisymm ?_ (fun f hf => ⟨span_mono_subalgebra (H.le hB) hf, span_subset_subalgebra_of_subset hPz hf⟩)
  rintro f ⟨hf1, hf2⟩
  have hf1' : f ∈ Submodule.span ξ P := hf1
  obtain ⟨P0, hP0, hfP0⟩ := Submodule.mem_span_finite_of_mem_span hf1'
  have hP0ξ : (P0 : Set K) ⊆ ξ := fun x hx => H.le hB (hPz (hP0 hx))
  rcases (P0 : Set K).eq_empty_or_nonempty with h0 | ⟨m0, hm0⟩
  · rw [h0, Submodule.span_empty] at hfP0
    rw [(Submodule.mem_bot _).mp hfP0]; exact zero_mem_span _ _
  have hcS : ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ span ξ (P0 : Set K) := by
    obtain ⟨c, hc0, hc1, hcπ⟩ := hc
    obtain ⟨-, n, hn⟩ := (hP0 hm0).1.2.2 hcπ
    refine ⟨c ^ (n + 1), pow_ne_zero _ hc0, by rw [map_pow]; exact pow_lt_one₀ zero_le hc1 (Nat.succ_ne_zero n), ?_⟩
    rw [pow_succ', map_mul, map_pow]
    exact mul_mem_span (H.le hB (H.sub hcπ))
      (span_mono_subalgebra (H.le hB) (span_mono (Set.singleton_subset_iff.mpr hm0) hn))
  have hsc0 : ∀ g ∈ (P0 : Set K), HasCoeffsIn (span ξ (P0 : Set K)) (τ g) := by
    intro g hg
    obtain ⟨u, hu, -, hτ⟩ := H.scalesByUnit_of_mem_monomials hK (hP0 hg).1
    rw [hτ]; exact hasCoeffsIn_span_C_mul (fun d => H.le hB (hu d)) hg
  have hI'k : MapsCoeffsInto τ {g | g ∈ z ∧ g ∈ span ξ (P0 : Set K)} := by
    rintro g ⟨hgz, hgP⟩ d
    exact ⟨H.keep g hgz d, hK.kspan τ (H.mapsCoeffsInto_larger hB hK) hsc0 g hgP d⟩
  have hIk : MapsCoeffsInto τ (span z P) := fun g hg => hK.kspan τ H.keep (hsc z le_rfl) g hg
  have := hK.ff τ H.move H.pt H.keep H.gen hL (hC H.pt H.gen.1 (P0 : Set K) P0.finite_toSet hP0ξ hcS)
    (span_subset_subalgebra_of_subset hPz) (fun g hg => hg.1) (span_span_self _ _) (span_contraction_eq_of_le (H.le hB) _) hIk hI'k (by
      rw [span_span_of_le (H.le hB)]
      calc span ξ {g | g ∈ z ∧ g ∈ span ξ (P0 : Set K)} ⊆ span ξ (span ξ (P0 : Set K)) :=
            span_mono (fun g hg => hg.2)
        _ ⊆ span ξ (span ξ P) := span_mono (span_mono hP0)
        _ = _ := span_span_self _ _)
  exact this ⟨hf2, hfP0⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
