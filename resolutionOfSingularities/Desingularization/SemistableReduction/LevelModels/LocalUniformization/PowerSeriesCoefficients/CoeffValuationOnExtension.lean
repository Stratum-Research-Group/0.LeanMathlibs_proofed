import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValuationSpanBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_map (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    coeff d (mapCoeffs i F) = i (coeff d F) := rfl

theorem add_mem_and_v_mul_le {u : SeminormPoint vk K'} {R' : Subalgebra vk.integer K'} (hu : u.HasCenter R') {c M : ℝ} (hc : 0 ≤ c) {x y : K'}
    (hx : x ∈ R' ∧ u.v x * c ≤ M) (hy : y ∈ R' ∧ u.v y * c ≤ M) : x + y ∈ R' ∧ u.v (x + y) * c ≤ M := by
  refine ⟨Subalgebra.add_mem _ hx.1 hy.1, ?_⟩
  have h := u.add x (hu.1 hx.1) y (hu.1 hy.1)
  calc u.v (x + y) * c ≤ max (u.v x) (u.v y) * c := mul_le_mul_of_nonneg_right h hc
    _ = max (u.v x * c) (u.v y * c) := max_mul_of_nonneg _ _ hc
    _ ≤ M := max_le hx.2 hy.2

theorem degree_snd_le_of_mem_antidiagonal {σ : Type} [DecidableEq σ] {d : σ →₀ ℕ} {p : (σ →₀ ℕ) × (σ →₀ ℕ)}
    (hp : p ∈ Finset.HasAntidiagonal.antidiagonal d) : Finsupp.degree p.2 ≤ Finsupp.degree d := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp]
  exact Finsupp.degree_mono le_add_self

theorem v_coeff_mul_le_on_extension_of_bound (hBallPresentationProperties : BallPresentationProperties vk) (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} {w : SeminormPoint vk K} {u : SeminormPoint vk K'}
    (hr : CubeTowers.IsRestriction i u w) (hu : u.HasCenter R') (hyR : ∀ a ∈ y, i a ∈ R') {σ σ' : Type} [Finite σ]
    (τ : K →ₐ[k] MvPowerSeries σ K) (τ' : K' →ₐ[k] MvPowerSeries σ' K') (hk : ∀ f ∈ y, HasCoeffsIn y (τ f))
    (hk' : ∀ f ∈ R', HasCoeffsIn R' (τ' f)) (c : σ → MvPowerSeries σ' K') (hc : HasCoeffsInWithoutConstant (R' : Set K') c)
    (hs : ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f))) {P : Set K} (hP : P ⊆ y) {φ : ℕ → ℝ} (hφ : Antitone φ)
    (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ f ∈ P, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M) :
    ∀ f' ∈ span R' (i '' P), ∀ d', u.v (coeff d' (τ' f')) * φ (Finsupp.degree d') ≤ M := by
  classical
  have base : ∀ f ∈ P, ∀ d', coeff d' (τ' (i f)) ∈ R' ∧ u.v (coeff d' (τ' (i f))) * φ (Finsupp.degree d') ≤ M := by
    intro f hf d'
    rw [hs f]
    have hmem := hBallPresentationProperties.deg c (mapCoeffs i (τ f)) hc d'
    set G : Set K' := {g | ∃ d, Finsupp.degree d ≤ Finsupp.degree d' ∧ g = coeff d (mapCoeffs i (τ f))}
    have hG : G ⊆ R' := by
      rintro g ⟨d, -, rfl⟩
      rw [coeff_map]
      exact hyR _ (hk f (hP hf) d)
    refine ⟨span_subset R' hG hmem, v_mul_le_of_mem_span hu hG hM (hφ0 _) ?_ _ hmem⟩
    rintro g ⟨d, hd, rfl⟩
    rw [coeff_map, ← hr.2]
    exact (mul_le_mul_of_nonneg_left (hφ hd) (w.nonneg _)).trans (hB f hf d)
  intro f' hf'
  suffices h : ∀ d', coeff d' (τ' f') ∈ R' ∧ u.v (coeff d' (τ' f')) * φ (Finsupp.degree d') ≤ M from
    fun d' => (h d').2
  change f' ∈ Submodule.span R' (i '' P) at hf'
  induction hf' using Submodule.span_induction with
  | mem x h =>
    obtain ⟨f, hf, rfl⟩ := h
    exact base f hf
  | zero =>
    intro d'
    rw [map_zero, map_zero, v_zero, zero_mul]
    exact ⟨Subalgebra.zero_mem _, hM⟩
  | add x z _ _ hx hz =>
    intro d'
    rw [map_add, map_add]
    exact add_mem_and_v_mul_le hu (hφ0 _) (hx d') (hz d')
  | smul a x _ hx =>
    intro d'
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, coeff_mul]
    apply Finset.sum_induction _ (fun z => z ∈ R' ∧ u.v z * φ (Finsupp.degree d') ≤ M)
      (fun _ _ h1 h2 => add_mem_and_v_mul_le hu (hφ0 _) h1 h2) ⟨Subalgebra.zero_mem _, by rw [v_zero, zero_mul]; exact hM⟩
    intro p hp
    have ha : coeff p.1 (τ' a) ∈ R' := hk' a a.2 p.1
    have hb := hx p.2
    refine ⟨Subalgebra.mul_mem _ ha hb.1, ?_⟩
    rw [u.mul _ (hu.1 ha) _ (hu.1 hb.1)]
    have h1 : u.v (coeff p.1 (τ' a)) ≤ 1 := (hu.2 _ ha).1
    have h2 : φ (Finsupp.degree d') ≤ φ (Finsupp.degree p.2) := hφ (degree_snd_le_of_mem_antidiagonal hp)
    calc u.v (coeff p.1 (τ' a)) * u.v (coeff p.2 (τ' x)) * φ (Finsupp.degree d')
        ≤ 1 * u.v (coeff p.2 (τ' x)) * φ (Finsupp.degree p.2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 (u.nonneg _)) h2 (hφ0 _)
          exact mul_nonneg zero_le_one (u.nonneg _)
      _ ≤ M := by rw [one_mul]; exact hb.2

theorem v_coeff_mul_le_of_bound_on_extension (hBallPresentationProperties : BallPresentationProperties vk) (i : K →ₐ[k] K') {y : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} {w : SeminormPoint vk K} {u : SeminormPoint vk K'}
    (hr : CubeTowers.IsRestriction i u w) (hu : u.HasCenter R') (hyR : ∀ a ∈ y, i a ∈ R') {σ σ' : Type} [Finite σ']
    (τ : K →ₐ[k] MvPowerSeries σ K) (τ' : K' →ₐ[k] MvPowerSeries σ' K')
    (hk' : ∀ f ∈ R', HasCoeffsIn R' (τ' f)) (c : σ' → MvPowerSeries σ K') (hc : HasCoeffsInWithoutConstant (R' : Set K') c)
    (hs : ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f))) {P : Set K} (hP : P ⊆ y) {φ : ℕ → ℝ} (hφ : Antitone φ)
    (hφ0 : ∀ e, 0 ≤ φ e) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ f' ∈ span R' (i '' P), ∀ d', u.v (coeff d' (τ' f')) * φ (Finsupp.degree d') ≤ M) :
    ∀ f ∈ P, ∀ d, w.v (coeff d (τ f)) * φ (Finsupp.degree d) ≤ M := by
  intro f hf d
  have hfR : i f ∈ R' := hyR f (hP hf)
  have hmem := hBallPresentationProperties.deg c (τ' (i f)) hc d
  rw [← hs f, coeff_map] at hmem
  set G : Set K' := {g | ∃ d', Finsupp.degree d' ≤ Finsupp.degree d ∧ g = coeff d' (τ' (i f))}
  have hG : G ⊆ R' := by
    rintro g ⟨d', -, rfl⟩
    exact hk' _ hfR d'
  rw [hr.2]
  refine v_mul_le_of_mem_span hu hG hM (hφ0 _) ?_ _ hmem
  rintro g ⟨d', hd, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hφ hd) (u.nonneg _)).trans
    (hB (i f) (mem_span_of_mem R' ⟨f, hf, rfl⟩) d')

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesHasseNormsAndBallSuprema
