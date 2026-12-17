import Desingularization.SemistableReduction.PthRootSeries.LevelCoordinates
import Desingularization.SemistableReduction.PthRootSeries.HasseDerivAlongSubst
import Desingularization.CompleteValuedFields.BoundedCoeffs
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

structure TaylorMapHypotheses (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (p : ℕ) : Prop where
  isTaylor : IsTaylorExpansionInCoords β T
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

lemma coeffsNormLeOne_X (m : Fin j) : CoeffsNormLeOne (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma coeffsNormLeOne_C {a : P} (ha : ‖a‖ ≤ 1) : CoeffsNormLeOne (C a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [ha]

noncomputable def substIntegralAlgHom (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : HasSubst c) :
    MvPowerSeries (Fin j) (integers P) →ₐ[integers P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toRingHom := (substAlgHom hc).toRingHom.comp integralSeriesInclusion
  commutes' r := by
    show (substAlgHom hc) (integralSeriesInclusion (algebraMap (integers P) _ r)) = algebraMap (integers P) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) r
    have h1 : integralSeriesInclusion (algebraMap (integers P) (MvPowerSeries (Fin j) (integers P)) r) = algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (r : P) := by
      ext I
      rw [coeff_integralSeriesInclusion, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, coeff_C, coeff_C]
      split_ifs <;> simp
    rw [h1, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl

lemma substIntegralAlgHom_apply (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hc : HasSubst c) (G : MvPowerSeries (Fin j) (integers P)) :
    substIntegralAlgHom c hc G = subst c (integralSeriesInclusion G) := by
  show (substAlgHom hc) (integralSeriesInclusion G) = _
  rw [coe_substAlgHom]

section
variable {p : ℕ} [Fact p.Prime] [CharP P p] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

lemma isIntegralInLevel_of_isIntegralCoordinateSystem {i : Fin j} {N : ℕ} {c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hc : IsIntegralCoordinateSystem T i p N c) (m : Fin j) :
    IsIntegralInLevel T i p N (c m) := by
  have := hc.2.1 (X m) (coeffsNormLeOne_X m)
  rwa [subst_X (hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero c hc.1.1)] at this

theorem exists_coord_bounding_hasseDerivAlong (H : TaylorMapHypotheses β T p) (i : Fin j) (N : ℕ) (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hc : IsIntegralCoordinateSystem T i p N c) : ∃ m₀ : Fin j, constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀)) ≠ 0 ∧
      ∀ f, IsIntegralInLevel T i p N f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀))‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1.1 m).2
  have hcK : ∀ m, IsKilledByHasseDerivs T i (p ^ N) (c m) := fun m => (isIntegralInLevel_of_isIntegralCoordinateSystem hc m).2
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_max_image Finset.univ
    (fun m => ‖constantCoeff (hasseDerivAlong T i (p ^ N) (c m))‖) ⟨i, Finset.mem_univ _⟩
  set κ := constantCoeff (hasseDerivAlong T i (p ^ N) (c m₀)) with hκ
  have hb0 : ∀ f, IsIntegralInLevel T i p N f → ‖constantCoeff (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖κ‖ := by
    intro f hf
    obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
    rw [hasseDerivAlong_subst T H.isTaylor.1 i (p ^ N) hq c hc0 hcK G, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun m _ => ?_)
    rw [map_mul, constantCoeff_subst_of_constantCoeff_eq_zero hc0, norm_mul]
    have h1 : ‖constantCoeff (MvPowerSeries.pderiv (R := P) m G)‖ ≤ 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, norm_mul]
      exact mul_le_one₀ (by simpa using hG _) (norm_nonneg _) (by simp)
    calc ‖constantCoeff (MvPowerSeries.pderiv (R := P) m G)‖ * ‖constantCoeff (hasseDerivAlong T i (p ^ N) (c m))‖
        ≤ 1 * ‖κ‖ := mul_le_mul h1 (hm₀ m (Finset.mem_univ _)) (norm_nonneg _) zero_le_one
      _ = ‖κ‖ := one_mul _
  have hbd : ∀ f, IsIntegralInLevel T i p N f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ N) f)‖ ≤ ‖κ‖ := by
    let 𝒦 : Set (Fin j →₀ ℕ) := {K | ∃ n, 0 < n ∧ n < p ^ N ∧ K = Finsupp.single i n}
    have hK : ∀ f, (∀ K' ∈ 𝒦, coeff K' (T f) = 0) ↔ IsKilledByHasseDerivs T i (p ^ N) f := by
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
  have hint : IsIntegralInLevel T i p N (a • b ^ p ^ N) := by
    refine ⟨fun I => ?_, isKilledByHasseDerivs_smul i _ a (isKilledByHasseDerivs_pow_char_pow i N b)⟩
    rw [coeff_smul, norm_mul, ha]
    have := hB I
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [le_abs_self B]
  have hD : hasseDerivAlong T i (p ^ N) (a • b ^ p ^ N) = C a := by
    rw [hasseDerivAlong_smul]
    have h1 := hasseDerivAlong_pow_char_pow (T := T) i N 1 b
    rw [mul_one] at h1
    rw [h1, hb, hasseDerivAlong_sub, hasseDerivAlong_coord H.isTaylor, hasseDerivAlong_C]
    simp [smul_eq_C_mul]
  have := hbd _ hint 0
  rw [hκ0] at hκ
  rw [hD, coeff_zero_eq_constantCoeff_apply, constantCoeff_C, hκ, norm_zero] at this
  linarith
end
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
