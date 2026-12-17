import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LevelData
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.DerivativeOfSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNorm
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

structure ExtensionHypotheses (β : Fin j → series j P) (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P))
    (p : ℕ) : Prop where
  taylor_expansion : IsBoundedTaylorSeries β T
  uniq : ∀ T', IsBoundedTaylorSeries β T' → T' = T
  bdd : ∀ m, IsBounded (β m)
  hn : ∀ (𝒦 : Set (Fin j →₀ ℕ)) (K : Fin j →₀ ℕ) (c : ℝ),
    (∀ f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ‖constantCoeff (coeff K (T f))‖ ≤ c) →
    ∀ f, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) → ∀ I, ‖coeff I (coeff K (T f))‖ ≤ c
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r
  nil : AdditiveCurves.nilpotentSlice.{u} p

lemma smul_mem_valuationRing (r : baseRing P) (x : series j P) : r • x = (r : P) • x := by
  rw [Algebra.smul_def, Algebra.smul_def, MvPowerSeries.algebraMap_apply,
    MvPowerSeries.algebraMap_apply]
  rfl

lemma isIntegral_X (m : Fin j) : IntegralityCondition (X m : series j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_C {a : P} (ha : ‖a‖ ≤ 1) : IntegralityCondition (C a : series j P) := fun I => by
  rw [coeff_C]; split_ifs <;> simp [ha]

noncomputable def comparisonHom (c : Fin j → series j P) (hc : HasSubst c) :
    MvPowerSeries (Fin j) (baseRing P) →ₐ[baseRing P] series j P where
  toRingHom := (substAlgHom hc).toRingHom.comp inclusionMap
  commutes' r := by
    show (substAlgHom hc) (inclusionMap (algebraMap (baseRing P) _ r)) = algebraMap (baseRing P) (series j P) r
    have h1 : inclusionMap (algebraMap (baseRing P) (MvPowerSeries (Fin j) (baseRing P)) r) = algebraMap P (series j P) (r : P) := by
      ext I
      rw [coeff_inclusion, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, coeff_C, coeff_C]
      split_ifs <;> simp
    rw [h1, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl

lemma substAlgHom_apply (c : Fin j → series j P) (hc : HasSubst c) (G : MvPowerSeries (Fin j) (baseRing P)) :
    comparisonHom c hc G = subst c (inclusionMap G) := by
  show (substAlgHom hc) (inclusionMap G) = _
  rw [coe_substAlgHom]

section
variable {p : ℕ} [Fact p.Prime] [CharP P p] {β : Fin j → series j P}
  {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}

lemma coordinate_eq_zero_of_vanishing {i : Fin j} {N : ℕ} {c : Fin j → series j P} (hc : coordinateFunction T i p N c) (m : Fin j) :
    orderIdeal T i p N (c m) := by
  have := hc.2.1 (X m) (isIntegral_X m)
  rwa [subst_X (hasSubst_of_constantCoeff c hc.1.1)] at this

theorem residue_of_coordinate (H : ExtensionHypotheses β T p) (i : Fin j) (N : ℕ) (c : Fin j → series j P)
    (hc : coordinateFunction T i p N c) : ∃ m₀ : Fin j, constantCoeff (divisor T i (p ^ N) (c m₀)) ≠ 0 ∧
      ∀ f, orderIdeal T i p N f → ∀ I, ‖coeff I (divisor T i (p ^ N) f)‖ ≤ ‖constantCoeff (divisor T i (p ^ N) (c m₀))‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1.1 m).2
  have hcK : ∀ m, Annihilates T i (p ^ N) (c m) := fun m => (coordinate_eq_zero_of_vanishing hc m).2
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_max_image Finset.univ
    (fun m => ‖constantCoeff (divisor T i (p ^ N) (c m))‖) ⟨i, Finset.mem_univ _⟩
  set κ := constantCoeff (divisor T i (p ^ N) (c m₀)) with hκ
  have hb0 : ∀ f, orderIdeal T i p N f → ‖constantCoeff (divisor T i (p ^ N) f)‖ ≤ ‖κ‖ := by
    intro f hf
    obtain ⟨G, hG, rfl⟩ := hc.2.2 f hf
    rw [derivative_subst T H.taylor_expansion.1 i (p ^ N) hq c hc0 hcK G, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun m _ => ?_)
    rw [map_mul, constantCoeff_subst hc0, norm_mul]
    have h1 : ‖constantCoeff (MvPowerSeries.pderiv (R := P) m G)‖ ≤ 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, norm_mul]
      exact mul_le_one₀ (by simpa using hG _) (norm_nonneg _) (by simp)
    calc ‖constantCoeff (MvPowerSeries.pderiv (R := P) m G)‖ * ‖constantCoeff (divisor T i (p ^ N) (c m))‖
        ≤ 1 * ‖κ‖ := mul_le_mul h1 (hm₀ m (Finset.mem_univ _)) (norm_nonneg _) zero_le_one
      _ = ‖κ‖ := one_mul _
  have hbd : ∀ f, orderIdeal T i p N f → ∀ I, ‖coeff I (divisor T i (p ^ N) f)‖ ≤ ‖κ‖ := by
    let 𝒦 : Set (Fin j →₀ ℕ) := {K | ∃ n, 0 < n ∧ n < p ^ N ∧ K = Finsupp.single i n}
    have hK : ∀ f, (∀ K' ∈ 𝒦, coeff K' (T f) = 0) ↔ Annihilates T i (p ^ N) f := by
      intro f
      constructor
      · intro h n h0 hn; exact h _ ⟨n, h0, hn, rfl⟩
      · rintro h _ ⟨n, h0, hn, rfl⟩; exact h n h0 hn
    intro f hf I
    exact H.hn 𝒦 (Finsupp.single i (p ^ N)) ‖κ‖
      (fun g hg hg' => hb0 g ⟨hg, (hK g).1 hg'⟩) f hf.1 ((hK f).2 hf.2) I
  refine ⟨m₀, ?_, hbd⟩
  intro hκ0
  set b : series j P := β i - C (constantCoeff (β i)) with hb
  have hbB : IsBounded (b ^ p ^ N) := by
    exact Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_pow (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_sub (H.bdd i) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.hasBoundedCoeffs_C _)) _
  obtain ⟨B, hB⟩ := hbB
  obtain ⟨a, ha⟩ := H.onto (1 / (|B| + 1)) (by positivity)
  have hapos : 0 < ‖a‖ := by rw [ha]; positivity
  have hint : orderIdeal T i p N (a • b ^ p ^ N) := by
    refine ⟨fun I => ?_, mem_ker_smul i _ a (mem_ker_pow_self i N b)⟩
    rw [coeff_smul, norm_mul, ha]
    have := hB I
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [le_abs_self B]
  have hD : divisor T i (p ^ N) (a • b ^ p ^ N) = C a := by
    rw [partialDeriv_smul]
    have h1 := partialDeriv_pow_pow (T := T) i N 1 b
    rw [mul_one] at h1
    rw [h1, hb, partialDeriv_sub, partialDeriv_generator H.taylor_expansion, partialDeriv_C]
    simp [smul_eq_C_mul]
  have := hbd _ hint 0
  rw [hκ0] at hκ
  rw [hD, coeff_zero_eq_constantCoeff_apply, constantCoeff_C, hκ, norm_zero] at this
  linarith
end
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
