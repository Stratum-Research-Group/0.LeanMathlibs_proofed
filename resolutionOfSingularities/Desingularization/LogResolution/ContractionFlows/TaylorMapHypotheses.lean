import Desingularization.LogResolution.ContractionFlows.IntegralCoordinates
import Desingularization.LogResolution.ContractionFlows.HasseDerivAlongSubst
import Desingularization.CompleteValuedFields.BoundedCoeffs
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

structure TaylorMapHypotheses (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (p : ℕ) : Prop where
  isTaylorMap : IsTaylorExpansionInCoords β T
  uniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T
  bdd : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)
  hn : ∀ (𝒦 : Set (Fin j →₀ ℕ)) (K : Fin j →₀ ℕ) (c : ℝ),
    (∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ‖constantCoeff (coeff K (T f))‖ ≤ c) →
    ∀ f, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ∀ I, ‖coeff I (coeff K (T f))‖ ≤ c
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r
  nil : Desingularization.NonarchimedeanAnalysis.NilpotentDerivationHasSlice.{u} p

lemma smul_integers_eq_coe_smul (r : integers P) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : r • x = (r : P) • x := by
  rw [Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.algebraMap_apply]
  rfl

lemma coeffNormLeOne_X_polydiscSeries (m : Fin j) : CoeffNormLeOne (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma coeffNormLeOne_C {a : P} (ha : ‖a‖ ≤ 1) : CoeffNormLeOne (C a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [ha]

noncomputable def substIntegersAlgHom (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : HasSubst c) :
    MvPowerSeries (Fin j) (integers P) →ₐ[integers P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toRingHom := (substAlgHom hc).toRingHom.comp integersSeriesInclusion
  commutes' r := by
    show (substAlgHom hc) (integersSeriesInclusion (algebraMap (integers P) _ r)) = algebraMap (integers P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) r
    have h1 : integersSeriesInclusion (algebraMap (integers P) (MvPowerSeries (Fin j) (integers P)) r) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (r : P) := by
      ext I
      rw [coeff_integersSeriesInclusion, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, coeff_C, coeff_C]
      split_ifs <;> simp
    rw [h1, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl

lemma substIntegersAlgHom_apply (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : HasSubst c) (G : MvPowerSeries (Fin j) (integers P)) :
    substIntegersAlgHom c hc G = subst c (integersSeriesInclusion G) := by
  show (substAlgHom hc) (integersSeriesInclusion G) = _
  rw [coe_substAlgHom]

section
variable {p : ℕ} [Fact p.Prime] [CharP P p] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

lemma isIntegralOfLevel_of_isIntegralCoordinates {i : Fin j} {N : ℕ} {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : IsIntegralCoordinates T i p N c) (m : Fin j) :
    IsIntegralOfLevel T i p N (c m) := by
  have := hc.2.1 (X m) (coeffNormLeOne_X_polydiscSeries m)
  rwa [subst_X (hasSubst_of_coeffNormLeOne c hc.1.1)] at this

theorem exists_norm_hasseDerivAlong_le_of_isIntegralCoordinates (H : TaylorMapHypotheses β T p) (i : Fin j) (N : ℕ) (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : IsIntegralCoordinates T i p N c) : ∃ m₀ : Fin j, constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀)) ≠ 0 ∧
      ∀ f, IsIntegralOfLevel T i p N f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀))‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1.1 m).2
  have hcK : ∀ m, IsKilledByHasseDerivatives T i (p ^ N) (c m) := fun m => (isIntegralOfLevel_of_isIntegralCoordinates hc m).2
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_max_image Finset.univ
    (fun m => ‖constantCoeff (hasseDerivAlong T i (p ^ N) (c m))‖) ⟨i, Finset.mem_univ _⟩
  set κ := constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀)) with hκ
  have hb0 : ∀ f, IsIntegralOfLevel T i p N f → ‖constantCoeff (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖κ‖ := by
    intro f hf
    obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
    rw [hasseDerivAlong_subst T H.isTaylorMap.1 i (p ^ N) hq c hc0 hcK G, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun m _ => ?_)
    rw [map_mul, constantCoeff_subst_of_constantCoeff_eq_zero hc0, norm_mul]
    have h1 : ‖constantCoeff (MvPowerSeries.pderiv (R := P) m G)‖ ≤ 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, norm_mul]
      exact mul_le_one₀ (by simpa using hG _) (norm_nonneg _) (by simp)
    calc ‖constantCoeff (MvPowerSeries.pderiv (R := P) m G)‖ * ‖constantCoeff (hasseDerivAlong T i (p ^ N) (c m))‖
        ≤ 1 * ‖κ‖ := mul_le_mul h1 (hm₀ m (Finset.mem_univ _)) (norm_nonneg _) zero_le_one
      _ = ‖κ‖ := one_mul _
  have hbd : ∀ f, IsIntegralOfLevel T i p N f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖κ‖ := by
    let 𝒦 : Set (Fin j →₀ ℕ) := {K | ∃ n, 0 < n ∧ n < p ^ N ∧ K = Finsupp.single i n}
    have hK : ∀ f, (∀ K' ∈ 𝒦, coeff K' (T f) = 0) ↔ IsKilledByHasseDerivatives T i (p ^ N) f := by
      intro f
      constructor
      · intro h n h0 hn; exact h _ ⟨n, h0, hn, rfl⟩
      · rintro h _ ⟨n, h0, hn, rfl⟩; exact h n h0 hn
    intro f hf I
    exact H.hn 𝒦 (Finsupp.single i (p ^ N)) ‖κ‖
      (fun g hg hg' => hb0 g ⟨hg, (hK g).1 hg'⟩) f hf.1 ((hK f).2 hf.2) I
  refine ⟨m₀, ?_, hbd⟩
  intro hκ0
  set b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := β i - C (constantCoeff (β i)) with hb
  have hbB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b ^ p ^ N) := by
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (H.bdd i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)) _
  obtain ⟨B, hB⟩ := hbB
  obtain ⟨a, ha⟩ := H.onto (1 / (|B| + 1)) (by positivity)
  have hapos : 0 < ‖a‖ := by rw [ha]; positivity
  have hint : IsIntegralOfLevel T i p N (a • b ^ p ^ N) := by
    refine ⟨fun I => ?_, isKilledByHasseDerivatives_smul i _ a (isKilledByHasseDerivatives_pow_charPow i N b)⟩
    rw [coeff_smul, norm_mul, ha]
    have := hB I
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [le_abs_self B]
  have hD : hasseDerivAlong T i (p ^ N) (a • b ^ p ^ N) = C a := by
    rw [hasseDerivAlong_smul]
    have h1 := hasseDerivAlong_pow_char_pow_mul (T := T) i N 1 b
    rw [mul_one] at h1
    rw [h1, hb, hasseDerivAlong_sub, hasseDerivAlong_coord H.isTaylorMap, hasseDerivAlong_C]
    simp [smul_eq_C_mul]
  have := hbd _ hint 0
  rw [hκ0] at hκ
  rw [hD, coeff_zero_eq_constantCoeff_apply, constantCoeff_C, hκ, norm_zero] at this
  linarith
end
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
