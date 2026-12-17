import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowCoeffValuation
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation

open MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem mem_span_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hP : PolynomialGaussNormLeSup V n) (hD : IsDistinguishedSubTeichmuller V) (π₀ a : O) (h f : MvPowerSeries (Fin n) (WittVector p O))
    (hπ₀ : V.v π₀ < 1) (hπa : V.v π₀ ≤ V.v a) (ha : a ≠ 0)
    (hf : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) :
    f ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a), distinguishedPowerSeries π₀ h} :
      Set (MvPowerSeries (Fin n) (WittVector p O))) := by
  have hcm : ∀ m, ∃ x y : WittVector p O,
      x * WittVector.teichmuller p a + y * (p : WittVector p O) = coeff m f := by
    intro m
    apply Ideal.mem_span_pair.1
    have h1 := sub_teichmuller_coeff_zero_mem_span_p (coeff m f)
    have h2 : WittVector.teichmuller p ((coeff m f).coeff 0) ∈
        Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} :
          Set (WittVector p O)) :=
      teichmuller_mem_of_v_le V a _ (v_coeff_le_of_untiltNorm_le V hN hE hP hD π₀ a h f hπ₀ hπa ha hf m) _
        (Ideal.subset_span (Set.mem_insert _ _))
    have h3 : Ideal.span {(p : WittVector p O)} ≤
        Ideal.span ({WittVector.teichmuller p a, (p : WittVector p O)} :
          Set (WittVector p O)) :=
      Ideal.span_mono (by simp)
    have := Ideal.add_mem _ (h3 h1) h2
    rwa [sub_add_cancel] at this
  choose x y hxy using hcm
  obtain ⟨b, hb⟩ := V.dvd_of_le π₀ a hπa
  let X' : MvPowerSeries (Fin n) (WittVector p O) := x
  let Y' : MvPowerSeries (Fin n) (WittVector p O) := y
  have hf' : f = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * X' +
      algebraMap (WittVector p O) _ (p : WittVector p O) * Y' := by
    refine MvPowerSeries.ext fun m => ?_
    rw [map_add, ← c_eq_algebraMap, coeff_C_mul, coeff_C_mul, coeff_apply X', coeff_apply Y',
      ← hxy m]
    simp only [X', Y']
    ring
  refine Ideal.mem_span_pair.2
    ⟨X' + algebraMap (WittVector p O) _ (WittVector.teichmuller p b) * h * Y', Y', ?_⟩
  conv_rhs => rw [hf']
  rw [distinguishedPowerSeries, hb, map_mul, map_mul]
  ring

theorem mem_span_pow_of_untiltNorm_le_pow (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hP : PolynomialGaussNormLeSup V n) (hD : IsDistinguishedSubTeichmuller V) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ₀ : V.v π₀ < 1) (a₁ : O) (ha₁ : a₁ ≠ 0) (hπa : V.v π₀ ≤ V.v a₁) (k : ℕ) :
    ∀ f : MvPowerSeries (Fin n) (WittVector p O),
      (∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a₁ ^ k) →
      f ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a₁) ^ k,
        distinguishedPowerSeries π₀ h} : Set (MvPowerSeries (Fin n) (WittVector p O))) := by
  induction k with
  | zero =>
    intro f _
    exact Ideal.mem_span_pair.2 ⟨f, 0, by rw [pow_zero]; ring⟩
  | succ k ih =>
    intro f hf
    have hva : 0 < V.v a₁ := pos_iff_ne_zero.2 fun h0 => ha₁ (V.eq_zero a₁ h0)
    have hf1 : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a₁ := fun ε ψ hψ =>
      (hf ε ψ hψ).trans (pow_le_of_le_one (by positivity) (V.le_one a₁) (Nat.succ_ne_zero k))
    obtain ⟨f₁, g, hfg⟩ :=
      Ideal.mem_span_pair.1 (mem_span_of_untiltNorm_le V hN hE hP hD π₀ a₁ h f hπ₀ hπa ha₁ hf1)
    have hf₁ : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f₁) ≤ V.v a₁ ^ k := by
      intro ε ψ hψ
      have hd : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by rw [map_distinguishedPowerSeries]; exact hD π₀ (ψ h) hπ₀
      obtain ⟨hT, hmul, -, -, -, -, hcong, -⟩ := hN _ hd
      have e1 : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) = V.v a₁ * untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f₁) := by
        rw [← hT a₁, ← hmul]
        apply hcong
        rw [Ideal.mem_span_singleton]
        refine ⟨ψ g, ?_⟩
        rw [← hfg, map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self,
          RingHom.id_apply]
        ring
      have := hf ε ψ hψ
      rw [e1, pow_succ, mul_comm (V.v a₁ ^ k)] at this
      exact le_of_mul_le_mul_left this hva
    obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 (ih f₁ hf₁)
    refine Ideal.mem_span_pair.2
      ⟨u, w * algebraMap (WittVector p O) _ (WittVector.teichmuller p a₁) + g, ?_⟩
    rw [← hfg, ← huw, pow_succ]
    ring

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesTruncation
