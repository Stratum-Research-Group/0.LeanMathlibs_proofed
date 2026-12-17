import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PurelyInseparableApproximation.BoxCoefficientIndependence
universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} {η : K →ₐ[k] P}
  {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

theorem exists_frobeniusSpanning_norm_le_of_trdeg_eq [Desingularization.PerfectBaseField k] [Algebra.EssFiniteType k K] (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ)
    (hn : (n : Cardinal.{u}) = Algebra.trdeg k K) (D : ℕ) {c₀ : ℝ} (hc : 1 < c₀) :
    ∃ g : (Fin n → Fin (p ^ D)) → K, (∀ a : K, ∃ β' : (Fin n → Fin (p ^ D)) → K, a = ∑ J, g J * β' J ^ p ^ D) ∧
      ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
        ‖η (g J)‖ * ‖Y J‖ ≤ c₀ * ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := by
  classical
  have : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  obtain ⟨g, α, hα, hb, hσ⟩ := exists_scaled_boxCoeffs_norm_le_norm_sum vc D hc
  have hZ : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
      ‖Y J / α J‖ ≤ ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := fun Y J => by
    have e : ∑ J', (Y J' / α J') • (α J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)) =
        ∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P) :=
      Finset.sum_congr rfl fun J' _ => by rw [smul_smul, div_mul_cancel₀ _ (hα J')]
    rw [← e]
    exact hσ (fun J => Y J / α J) J
  have hii : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
      ‖η (g J)‖ * ‖Y J‖ ≤ c₀ * ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := fun Y J => by
    have h1 := hZ Y J
    have h2 := hb J
    have e : ‖η (g J)‖ * ‖Y J‖ = (‖α J‖ * ‖η (g J)‖) * ‖Y J / α J‖ := by
      rw [norm_div]
      field_simp [norm_ne_zero_iff.2 (hα J)]
    rw [e]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by linarith)
  obtain ⟨y, hy⟩ := exists_inFrobeniusSpan_of_trdeg_eq (k := k) (p := p) hn D
  refine ⟨g, exists_eq_sum_mul_pow_of_boxCoeffs_independent vc D hy g fun Y hY => ?_, hii⟩
  funext J
  have h0 := hZ Y J
  rw [hY, norm_zero] at h0
  have h1 := norm_le_zero_iff.1 h0
  rw [div_eq_zero_iff] at h1
  rcases h1 with h | h
  · exact h
  · exact absurd h (hα J)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem norm_sum_coeff_boxExponent_le (T : SettingWithHull p η n n' j m) (D : ℕ) {ι : Type*} [Fintype ι] (g : ι → K) (w : ι → T.KK)
    (I : Fin n → Fin (p ^ D)) :
    ‖∑ J, (w J : P) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J))‖ ≤ ‖∑ J, η (g J) * (w J : P) ^ p ^ D‖ := by
  classical
  set x : T.KK := ∑ J, (⟨η (g J), T.L_le (g J)⟩ : T.KK) * w J ^ p ^ D
  have hx : (x : P) = ∑ J, η (g J) * (w J : P) ^ p ^ D := by simp [x]
  have hle := T.norm_coeff_taylor_le x (Finsupp.mapDomain Sum.inl (boxExponent I))
  have hco : coeff (Finsupp.mapDomain Sum.inl (boxExponent I)) (T.taylor x) =
      ∑ J, (w J : P) ^ p ^ D * coeff (boxExponent I) (T.Φ (g J)) := by
    simp only [x, map_sum, map_mul, map_pow, T.taylor_map_eq_subst]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [coeff_mul_pow_char_pow_of_lt D, coeff_mapDomain_inl_subst_X_inl, T.constantCoeff_taylor, mul_comm]
    intro i
    rcases i with i | i
    · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      exact (I i).2
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      exact pow_pos hp.out.pos D
  rw [hco] at hle
  rw [← hx]
  exact hle
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
