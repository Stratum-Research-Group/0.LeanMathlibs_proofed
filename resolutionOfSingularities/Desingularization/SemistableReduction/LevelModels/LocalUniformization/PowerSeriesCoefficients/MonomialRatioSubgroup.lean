import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.DescentHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def unitsSubgroup (R : Subalgebra vk.integer K) : Subgroup Kˣ where
  carrier := {u | IsUnitIn R (u : K)}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by simp, by rw [Units.val_mul, mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩
  one_mem' := ⟨one_mem R, one_ne_zero, by simp⟩
  inv_mem' {a} ha := ⟨by rw [Units.val_inv_eq_inv_val]; exact ha.2.2, by simp, by
    rw [Units.val_inv_eq_inv_val, inv_inv]; exact ha.1⟩

theorem mul_mem_monomials {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} {n₁ n₂ : K} (h₁ : n₁ ∈ monomials π z) (h₂ : n₂ ∈ monomials π z) :
    n₁ * n₂ ∈ monomials π z := by
  refine ⟨mul_mem h₁.1 h₂.1, mul_ne_zero h₁.2.1 h₂.2.1, fun f hf => ?_⟩
  obtain ⟨hfz, a, ha⟩ := h₁.2.2 hf
  obtain ⟨-, b, hb⟩ := h₂.2.2 hf
  obtain ⟨c, hc, hca⟩ := mem_span_singleton.mp ha
  obtain ⟨c', hc', hcb⟩ := mem_span_singleton.mp hb
  refine ⟨hfz, a + b, mem_span_singleton.mpr ⟨c * c', mul_mem hc hc', ?_⟩⟩
  rw [pow_add, hca, hcb]; ring

theorem one_mem_monomials {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} (h : π z ⊆ z) : (1 : K) ∈ monomials π z :=
  ⟨one_mem z, one_ne_zero, fun f hf => ⟨h hf, 1, mem_span_singleton.mpr ⟨f, h hf, by ring⟩⟩⟩

theorem mul_mem_monomials_of_isUnitIn {π : IdealSheaf vk K} {z : Subalgebra vk.integer K} {u n : K} (hu : IsUnitIn z u) (hn : n ∈ monomials π z) :
    u * n ∈ monomials π z := by
  refine ⟨mul_mem hu.1 hn.1, mul_ne_zero hu.2.1 hn.2.1, fun f hf => ?_⟩
  obtain ⟨hfz, a, ha⟩ := hn.2.2 hf
  obtain ⟨c, hc, hca⟩ := mem_span_singleton.mp ha
  refine ⟨hfz, a, mem_span_singleton.mpr ⟨c * u⁻¹, mul_mem hc hu.2.2, ?_⟩⟩
  rw [hca]; field_simp [hu.2.1]

def monomialRatioSubgroup (π : IdealSheaf vk K) (z : Subalgebra vk.integer K) (h : π z ⊆ z) : Subgroup Kˣ where
  carrier := {x | ∃ n₁ ∈ monomials π z, ∃ n₂ ∈ monomials π z, (x : K) = n₁ / n₂}
  mul_mem' := by
    rintro a b ⟨n₁, h₁, n₂, h₂, ha⟩ ⟨n₃, h₃, n₄, h₄, hb⟩
    refine ⟨n₁ * n₃, mul_mem_monomials h₁ h₃, n₂ * n₄, mul_mem_monomials h₂ h₄, ?_⟩
    rw [Units.val_mul, ha, hb]; field_simp
  one_mem' := ⟨1, one_mem_monomials h, 1, one_mem_monomials h, by simp⟩
  inv_mem' := by
    rintro a ⟨n₁, h₁, n₂, h₂, ha⟩
    exact ⟨n₂, h₂, n₁, h₁, by rw [Units.val_inv_eq_inv_val, ha, inv_div]⟩

section
variable {σ : Type} [Finite σ] {τ : PowerSeriesHom vk K σ} {z ξ : Subalgebra vk.integer K} {π : IdealSheaf vk K}

theorem Hypotheses.mapsCoeffsInto_span_singleton_of_mem_monomials (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) {n : K} (hn : n ∈ monomials π z) :
    MapsCoeffsInto τ (span z {n}) := by
  refine fun f hf => hK.kspan τ H.keep (S := {n}) (T := {n}) ?_ f hf
  rintro g rfl
  obtain ⟨u, hu, -, hτ⟩ := H.scalesByUnit_of_mem_monomials hK hn
  rw [hτ]; exact hasCoeffsIn_span_C_mul hu rfl

theorem Hypotheses.div_mem_of_mem_monomials (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (H : Hypotheses τ z ξ π) {n₁ n₂ : K} (h₁ : n₁ ∈ monomials π z)
    (h₂ : n₂ ∈ monomials π z) (h : n₂ / n₁ ∈ ξ) : n₂ / n₁ ∈ z := by
  have hs : ∀ n ∈ monomials π z, span z {n} ⊆ z := fun n hn =>
    span_subset_subalgebra_of_subset (Set.singleton_subset_iff.mpr hn.1)
  have := hK.ff τ H.move H.pt H.keep H.gen hL ⟨{n₂}, Set.finite_singleton n₂, rfl⟩ (hs n₁ h₁) (hs n₂ h₂) (span_span_self _ _) (span_span_self _ _)
    (H.mapsCoeffsInto_span_singleton_of_mem_monomials hK h₁) (H.mapsCoeffsInto_span_singleton_of_mem_monomials hK h₂) (by
      rw [span_span_of_le (H.le hB), span_span_of_le (H.le hB)]
      calc span ξ {n₂} ⊆ span ξ (span ξ {n₁}) := span_mono (Set.singleton_subset_iff.mpr
            (mem_span_singleton.mpr ⟨n₂ / n₁, h, by field_simp [h₁.2.1]⟩))
        _ = _ := span_span_self _ _)
  obtain ⟨c, hc, hcn⟩ := mem_span_singleton.mp (this (subset_span z {n₂} rfl))
  rw [hcn, mul_div_assoc, div_self h₁.2.1, mul_one]; exact hc

theorem Hypotheses.mem_unitsSubgroup_of_mem_monomialRatioSubgroup (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (H : Hypotheses τ z ξ π) {x : Kˣ}
    (hx : x ∈ monomialRatioSubgroup π z H.sub) (hu : x ∈ unitsSubgroup ξ) : x ∈ unitsSubgroup z := by
  obtain ⟨n₁, h₁, n₂, h₂, hx⟩ := hx
  change IsUnitIn ξ (x : K) at hu
  change IsUnitIn z (x : K)
  rw [hx] at hu ⊢
  refine ⟨H.div_mem_of_mem_monomials hB hK hL h₂ h₁ hu.1, hu.2.1, ?_⟩
  have h2 := hu.2.2
  rw [inv_div] at h2 ⊢
  exact H.div_mem_of_mem_monomials hB hK hL h₁ h₂ h2

theorem scalesByUnit_algebraMap (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (a : k) : ScalesByUnit R τ (algebraMap k K a) := by
  refine ⟨1, fun d => ?_, map_one _, ?_⟩
  · classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  · rw [mul_one, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

theorem Hypotheses.mapsCoeffsInto_span_singleton_of_scalesByUnit (hK : CoeffPreservationProperties vk) (H : Hypotheses τ z ξ π) {n : K} (hs : ScalesByUnit z τ n) : MapsCoeffsInto τ (span z {n}) := by
  refine fun f hf => hK.kspan τ H.keep (S := {n}) (T := {n}) ?_ f hf
  rintro g rfl
  obtain ⟨u, hu, -, hτ⟩ := hs
  rw [hτ]; exact hasCoeffsIn_span_C_mul hu rfl

theorem Hypotheses.exists_algebraMap_mem_ideal_valuation_lt_one (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (H : Hypotheses τ z ξ π) :
    ∃ c : k, c ≠ 0 ∧ vk c < 1 ∧ algebraMap k K c ∈ π z := by
  obtain ⟨g, hg0, hg, hgs⟩ := H.exists_generator_scalesByUnit
  obtain ⟨hϖξ, n, hn⟩ := H.rξ
  set ϖ := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk
  have hϖ0 : ϖ ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  have hϖ1 : vk ϖ < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt
  have hcz : algebraMap k K (ϖ ^ (n + 1)) ∈ z := by
    have : algebraMap k K ϖ ∈ z := z.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
    rw [map_pow]; exact pow_mem this _
  have hsc : ScalesByUnit z τ (algebraMap k K (ϖ ^ (n + 1))) :=
    scalesByUnit_algebraMap τ _
  have hπz : span z (π z) = π z := by rw [hg]; exact span_span_self _ _
  have hπsub : π z ⊆ z := H.sub
  have := hK.ff τ H.move H.pt H.keep H.gen hL ⟨{algebraMap k K (ϖ ^ (n + 1))}, Set.finite_singleton _, rfl⟩ hπsub
    (span_subset_subalgebra_of_subset (Set.singleton_subset_iff.mpr hcz)) hπz (span_span_self _ _) H.pkeep (H.mapsCoeffsInto_span_singleton_of_scalesByUnit hK hsc) (by
      rw [span_span_of_le (H.le hB), ← H.ext]
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_span_singleton.mp hx
      have h1 : algebraMap k K (ϖ ^ (n + 1)) ∈ span ξ (π ξ) := by
        rw [map_pow, pow_succ']; exact mul_mem_span hϖξ hn
      have h2 : span ξ (π ξ) = π ξ := by rw [H.ext]; exact span_span_self _ _
      rw [h2] at h1
      rw [← h2]; exact mul_mem_span ha (by rw [h2]; exact h1))
  exact ⟨ϖ ^ (n + 1), pow_ne_zero _ hϖ0, by rw [map_pow]; exact pow_lt_one₀ zero_le hϖ1 (Nat.succ_ne_zero n),
    this (subset_span z _ rfl)⟩

theorem Hypotheses.algebraMap_mem_monomials (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hK : CoeffPreservationProperties vk) (hL : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hQ : TermMemMonomialsAndNonUnitIff vk) (H : Hypotheses τ z ξ π)
    (c : LogCoordinates ξ (π ξ)) (b : k) (hb0 : b ≠ 0) (hb1 : vk b ≤ 1) : algebraMap k K b ∈ monomials π z := by
  obtain ⟨g, hg0, hg, hgs⟩ := H.exists_generator_scalesByUnit
  have hbQ : (b, (0 : Fin c.r → ℤ)) ∈ c.monoid := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hb1
  have hbm := (hQ K π ξ (H.isPoint_larger hB) (H.ideal_larger_subset hB) c _ hbQ hb0).1
  rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at hbm
  have hgξ : g ∈ π ξ := H.ideal_subset_ideal_larger (by rw [hg]; exact subset_span _ _ rfl)
  obtain ⟨-, n, hn⟩ := hbm.2.2 hgξ
  have hbz : algebraMap k K b ∈ z := z.algebraMap_mem (⟨b, hb1⟩ : vk.integer)
  have hb0' : algebraMap k K b ≠ 0 := (map_ne_zero _).2 hb0
  have hbs : ScalesByUnit z τ (algebraMap k K b) :=
    scalesByUnit_algebraMap τ _
  have hgnz : g ^ n ∈ z := pow_mem (H.sub (by rw [hg]; exact subset_span _ _ rfl)) n
  have := hK.ff τ H.move H.pt H.keep H.gen hL ⟨{g ^ n}, Set.finite_singleton _, rfl⟩
    (span_subset_subalgebra_of_subset (Set.singleton_subset_iff.mpr hbz)) (span_subset_subalgebra_of_subset (Set.singleton_subset_iff.mpr hgnz))
    (span_span_self _ _) (span_span_self _ _) (H.mapsCoeffsInto_span_singleton_of_scalesByUnit hK hbs) (H.mapsCoeffsInto_span_singleton_of_scalesByUnit hK (scalesByUnit_pow τ hgs n)) (by
      rw [span_span_of_le (H.le hB), span_span_of_le (H.le hB)]
      calc span ξ {g ^ n} ⊆ span ξ (span ξ {algebraMap k K b}) := span_mono (Set.singleton_subset_iff.mpr hn)
        _ = _ := span_span_self _ _)
  obtain ⟨a, ha, hae⟩ := mem_span_singleton.mp (this (subset_span z {g ^ n} rfl))
  refine ⟨hbz, hb0', fun f hf => ⟨H.sub hf, n, ?_⟩⟩
  rw [hg] at hf
  obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hf
  rw [mul_pow, hae, mem_span_singleton]
  exact ⟨r ^ n * a, mul_mem (pow_mem hr n) ha, by ring⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodnessDescendsFromGenericTranslate
