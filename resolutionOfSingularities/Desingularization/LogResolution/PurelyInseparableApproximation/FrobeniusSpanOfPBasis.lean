import Desingularization.LogResolution.PurelyInseparableApproximation.FrobeniusSpanningNormBound
universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {K : Type u} [Field K] {n : ℕ} {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem inFrobeniusSpan_of_pBasis_span {y : Fin n → K}
    (hy : ∀ f : K, ∃ a : (Fin n → Fin p) → K, f = ∑ I, (∏ m, y m ^ (I m : ℕ)) * a I ^ p) :
    ∀ (D : ℕ) (a : K), InFrobeniusSpan (p ^ D) y a := by
  intro D
  induction D with
  | zero =>
    intro a
    simpa using inFrobeniusSpan_pow_char_pow (p := p) (D := 0) (y := y) a
  | succ D ih =>
    intro a
    obtain ⟨b, rfl⟩ := hy a
    refine inFrobeniusSpan_sum _ _ fun I _ => inFrobeniusSpan_mul ?_ ?_
    · simpa using inFrobeniusSpan_monomial_mul_pow (p := p) (D := D + 1) (y := y) (fun m => (I m : ℕ)) 1
    · obtain ⟨c, hc⟩ := ih (b I)
      rw [hc, sum_pow_char]
      refine inFrobeniusSpan_sum _ _ fun J _ => ?_
      have e : ((∏ m, y m ^ (J m : ℕ)) * c J ^ p ^ D) ^ p =
          (∏ m, y m ^ (p * (J m : ℕ))) * c J ^ p ^ (D + 1) := by
        rw [mul_pow, ← Finset.prod_pow, ← pow_mul, pow_succ]
        congr 1
        exact Finset.prod_congr rfl fun m _ => by rw [← pow_mul, mul_comm]
      rw [e]
      exact inFrobeniusSpan_monomial_mul_pow (p := p) (D := D + 1) (y := y) (fun m => p * (J m : ℕ)) (c J)

theorem eq_sum_prod_pow_mul_pow_equiv {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (e : ι' ≃ ι)
    (z : ι → K) (f : K) (a : (ι → Fin p) → K) (h : f = ∑ I, (∏ i, z i ^ (I i : ℕ)) * a I ^ p) :
    f = ∑ I' : ι' → Fin p, (∏ i', z (e i') ^ (I' i' : ℕ)) * a (fun i => I' (e.symm i)) ^ p := by
  rw [h]
  refine (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun I' => ?_).symm
  congr 1
  exact Fintype.prod_equiv e _ _ fun i' => by simp [Equiv.arrowCongr_apply]

theorem exists_pBasis_span_of_isPBasis_sum_elim {l m n : ℕ} (hn : n = l + m) (tb : Fin l → K) (y : Fin m → K)
    (hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim tb y)) :
    ∃ y' : Fin n → K, ∀ f : K, ∃ a : (Fin n → Fin p) → K, f = ∑ I, (∏ i, y' i ^ (I i : ℕ)) * a I ^ p := by
  classical
  let e : Fin n ≃ Fin l ⊕ Fin m := (finCongr hn).trans finSumFinEquiv.symm
  refine ⟨fun i => Sum.elim tb y (e i), fun f => ?_⟩
  obtain ⟨a, ha, -⟩ := hpb f
  exact ⟨_, eq_sum_prod_pow_mul_pow_equiv (p := p) e _ f a ha⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {n : ℕ} {η : K →ₐ[k] P}
  {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

theorem exists_frobeniusSpanning_norm_le_of_pBasis (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) {y : Fin n → K}
    (hy : ∀ f : K, ∃ a : (Fin n → Fin p) → K, f = ∑ I, (∏ m, y m ^ (I m : ℕ)) * a I ^ p)
    (D : ℕ) {c₀ : ℝ} (hc : 1 < c₀) :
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
    rw [← e]; exact hσ (fun J => Y J / α J) J
  have hii : ∀ Y : (Fin n → Fin (p ^ D)) → P, ∀ J,
      ‖η (g J)‖ * ‖Y J‖ ≤ c₀ * ‖∑ J', Y J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P)‖ := fun Y J => by
    have h1 := hZ Y J
    have h2 := hb J
    have e : ‖η (g J)‖ * ‖Y J‖ = (‖α J‖ * ‖η (g J)‖) * ‖Y J / α J‖ := by
      rw [norm_div]; field_simp [norm_ne_zero_iff.2 (hα J)]
    rw [e]
    exact mul_le_mul h2 h1 (norm_nonneg _) (by linarith)
  have hy' := inFrobeniusSpan_of_pBasis_span (p := p) hy D
  refine ⟨g, exists_eq_sum_mul_pow_of_boxCoeffs_independent vc D hy' g fun Y hY => ?_, hii⟩
  funext J
  have := hZ Y J
  rw [hY, norm_zero] at this
  have := norm_le_zero_iff.1 this
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · exact h
  · exact absurd h (hα J)

end
end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
