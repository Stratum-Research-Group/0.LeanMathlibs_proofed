import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.MonomialGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_span (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {S : Subalgebra vk.integer K'} (hRS : ∀ r ∈ R, i r ∈ S)
    (P : Set K) : span S (i '' span R P) = span S (i '' P) := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    exact map_mem_span_image i hRS hf
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem pullback_pullbackIdeal_idealMul (L : AlgebraicLemmas vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} {X' : ModelSpace vk K'} (hX : IsSeparatedVariety X)
    (hX' : IsSeparatedVariety X') {R : Subalgebra vk.integer K} (hR : R ∈ X) {R' : Subalgebra vk.integer K'} (hR' : R' ∈ X')
    (hR'd : Dominates R' (R.map (i.restrictScalars vk.integer))) {S : Subalgebra vk.integer K'} (hS : CommutativeAlgebra.IsLocalSubalgebra S) (hSR' : Dominates S R') (I J : IdealSheaf vk K) :
    pullback X' (pullbackIdeal i X (idealMul I J)) S = idealMul (pullback X' (pullbackIdeal i X I)) (pullback X' (pullbackIdeal i X J)) S := by
  have hRS : ∀ r ∈ R, i r ∈ S := fun r hr => (dominates_trans hSR' hR'd).1 (Subalgebra.mem_map.2 ⟨r, hr, rfl⟩)
  rw [pullback_pullbackIdeal_eq_span_image L i hX hX' hR hR' hR'd hS hSR']
  conv_rhs => unfold idealMul
  rw [pullback_pullbackIdeal_eq_span_image L i hX hX' hR hR' hR'd hS hSR', pullback_pullbackIdeal_eq_span_image L i hX hX' hR hR' hR'd hS hSR']
  unfold idealMul
  rw [span_image_span i hRS, span_products_of_span_eq_span_mul]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨i a, ⟨a, ha, rfl⟩, i b, ⟨b, hb, rfl⟩, (map_mul i a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, map_mul i a b⟩

theorem isOpenSubspace_self (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => L.var.pt hX hR⟩

theorem apply_subset_of_isCoherentIdealSheaf (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {J : IdealSheaf vk K} (hJ : IsCoherentIdealSheaf X J) :
    ∀ R ∈ X, J R ⊆ R := fun R hR => (L.idls.at_pt (isOpenSubspace_self L hX) hJ hR).1

theorem idealNorm_principalIdeal (L : AlgebraicLemmas vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ X) {w : SeminormPoint vk K}
    (hc : w.HasCenter R₀) {m : K} (hm : m ∈ R₀) : idealNorm X (principalIdeal m) w = w.v m := by
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal m) hX hR₀ hc (Set.finite_singleton m) (Set.singleton_nonempty m)
    (Set.singleton_subset_iff.2 hm) rfl
  rw [Set.mem_singleton_iff] at hg
  rw [e, hg]

theorem idealNorm_mono {X : ModelSpace vk K} {I J : IdealSheaf vk K} (hJ : ∀ R ∈ X, J R ⊆ R) (h : ∀ R ∈ X, I R ⊆ J R) (w : SeminormPoint vk K) :
    idealNorm X I w ≤ idealNorm X J w := by
  unfold idealNorm
  have hb : BddAbove {t | ∃ R ∈ X, w.HasCenter R ∧ ∃ f ∈ J R, t = w.v f} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨R, hR, hc, f, hf, rfl⟩
    exact (hc.2 f (hJ R hR hf)).1
  have h0 : 0 ≤ sSup {t | ∃ R ∈ X, w.HasCenter R ∧ ∃ f ∈ J R, t = w.v f} :=
    Real.sSup_nonneg (by rintro _ ⟨R, hR, hc, f, hf, rfl⟩; exact w.nonneg f)
  apply Real.sSup_le _ h0
  rintro _ ⟨R, hR, hc, f, hf, rfl⟩
  exact le_csSup hb ⟨R, hR, hc, f, h R hR hf, rfl⟩

theorem supNormOnBall_eq_idealNorm_of_le (C : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ idealNorm F.X J w) (hr1 : r ≤ 1) :
    supNormOnBall F s J r w = idealNorm F.X J w := by
  obtain ⟨hD0, -, -, hDB, hB1, -, hmax, -⟩ := (C.num K j F s J hs hJ w hw).2 hg
  obtain ⟨hle, n, hn⟩ := hmax r h0 hr1
  apply le_antisymm
  · rw [← hn]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [hD0]
    · calc maxTaylorCoeffNorm F s J n w * r ^ n ≤ 1 * r ^ 1 := by
            apply mul_le_mul ((hDB n).trans hB1) _ (pow_nonneg h0 n) zero_le_one
            calc r ^ n ≤ r ^ 1 := pow_le_pow_of_le_one h0 hr1 hn0
              _ = r ^ 1 := rfl
        _ ≤ idealNorm F.X J w := by simpa using h1
  · have := hle 0
    simpa [hD0] using this

theorem idealNorm_le_supNormOnBall (C : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s J : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) {r : ℝ} (h0 : 0 ≤ r) (hr1 : r ≤ 1) :
    idealNorm F.X J w ≤ supNormOnBall F s J r w := by
  obtain ⟨hD0, -, -, -, -, -, hmax, -⟩ := (C.num K j F s J hs hJ w hw).2 hg
  have := (hmax r h0 hr1).1 0
  simpa [hD0] using this
end

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
