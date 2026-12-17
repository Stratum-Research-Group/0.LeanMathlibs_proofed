import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartsOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.ExistenceFromGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.exists_adicComplete_of_isDistinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (ξ : WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    ∃ J : Ideal (WittVector p O), IsAdicComplete J (WittVector p O) ∧ ξ ∈ J := by
  obtain ⟨a, w, ha, -, rfl⟩ := h
  by_cases ha0 : a = 0
  · obtain ⟨ϖ0, hϖ0⟩ := Vp.exists_val (1 / 2) (by norm_num) (by norm_num)
    have h0 : ϖ0 ≠ 0 := by
      intro h; rw [h, map_zero] at hϖ0; norm_num at hϖ0
    refine ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete Vp) ϖ0 h0 (by rw [hϖ0]; norm_num), ?_⟩
    rw [ha0, WittVector.teichmuller_zero, zero_add]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · refine ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete Vp) a ha0 ha, ?_⟩
    exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.exists_lift_of_formallyEtale (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {S S₁ : Type u} [CommRing S] [CommRing S₁] (j : S →+* WittVector p O) (FF : S)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j FF)) {k : ℕ} (ψ : MvPolynomial (Fin k) S →+* S₁) (hψ : ψ.FormallyEtale)
    (η : S₁ →+* WittVector p O ⧸ Ideal.span {j FF})
    (hη : η.comp (ψ.comp MvPolynomial.C) = (Ideal.Quotient.mk _).comp j) :
    ∃ j₁ : S₁ →+* WittVector p O, (Ideal.Quotient.mk _).comp j₁ = η ∧ j₁.comp (ψ.comp MvPolynomial.C) = j := by
  obtain ⟨J, hJ, hξ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.exists_adicComplete_of_isDistinguished Vp _ hd
  let _ := ψ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin k) S) S₁ := hψ
  choose y hy using fun i => Ideal.Quotient.mk_surjective (η (ψ (MvPolynomial.X i)))
  let φP : MvPolynomial (Fin k) S →+* WittVector p O := MvPolynomial.eval₂Hom j y
  have hcomp : η.comp ψ = (Ideal.Quotient.mk _).comp φP := by
    apply MvPolynomial.ringHom_ext
    · intro s
      have := RingHom.congr_fun hη s
      simpa [φP] using this
    · intro i
      simp [φP, hy]
  obtain ⟨j₁, h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.exists_lift_of_formallyEtale_of_isAdicComplete J hJ (j FF) hξ φP η
    (fun q => RingHom.congr_fun hcomp q)
  refine ⟨j₁, RingHom.ext h2, RingHom.ext fun s => ?_⟩
  have := h1 (MvPolynomial.C s)
  simp only [φP, MvPolynomial.eval₂Hom_C] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.exists_isLift_of_chartMap (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n n₁ : ℕ} {S S₁ : Type u} [CommRing S] [CommRing S₁] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (C₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n₁ S₁) (φ : S →+* S₁) (ι : Fin n ↪ Fin n₁) (j : S →+* WittVector p O) (j₁ : S₁ →+* WittVector p O)
    (ht : ∀ i, φ (C.coord i) = C₁.coord (ι i)) (hxs : C₁.xs = C.xs.map ι) (hα : ∀ i, C₁.α (ι i) = C.α i)
    (hj : j₁.comp φ = j) (τ₀ : Fin n → O) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ₀) : ∃ τ₁, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C₁ j₁ τ₁ := by
  classical
  let τ₁ : Fin n₁ → O := fun k => if h : ∃ i, ι i = k then τ₀ h.choose else 1
  have hτ : ∀ i, τ₁ (ι i) = τ₀ i := by
    intro i
    have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    simp only [τ₁, dif_pos h]
    rw [ι.injective h.choose_spec]
  have hprod : (∏ k, τ₁ k ^ C₁.α k) = ∏ i, τ₀ i ^ C.α i := by
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ι))]
    · rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => by simp only [hτ, hα]
    · intro k _ hk
      have : k ∉ C₁.xs := by
        rw [hxs]; intro h; exact hk (Finset.map_subset_map.2 (Finset.subset_univ _) h)
      rw [C₁.α_zero k this, pow_zero]
  obtain ⟨h1, h2, h3⟩ := hL
  refine ⟨τ₁, ?_, by rw [hprod]; exact h2, by rw [hprod]; exact h3⟩
  intro k hk
  rw [hxs, Finset.mem_map] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  obtain ⟨w, hw, he⟩ := h1 i hi
  refine ⟨w, hw, ?_⟩
  rw [← ht, hτ, ← he]
  exact RingHom.congr_fun hj _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.compatibleChart_exists_of_geometric (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.GeometricCompatibleCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCompatibleChartOver.{u} p := by
  intro E E₁ f hf hr O _ _ _ Vp χ₁ j₁ χ j hs₁ hs hc₁ hc ht₁ ht himg
  obtain ⟨χ₁', φ, ι, hle, k, ψ, η, hst, hTA, hψ, hψC, htt, hxs, hα, hFF, hsq, hηφ, hsame⟩ :=
    hG E E₁ f hf hr O Vp χ₁ j₁ χ j hs₁ hs hc₁ hc ht₁ ht himg
  obtain ⟨⟨τ₀, hL⟩, hD⟩ := hc
  obtain ⟨j₁', hj1, hj2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.exists_lift_of_formallyEtale Vp j (χ.C.equation p) hD ψ hψ η (by rw [hψC]; exact hηφ)
  rw [hψC] at hj2
  have hjF : j₁' (χ₁'.C.equation p) = j (χ.C.equation p) := by rw [← hFF]; exact RingHom.congr_fun hj2 _
  refine ⟨χ₁', j₁', hst, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.exists_isLift_of_chartMap Vp χ.C χ₁'.C φ ι j j₁' htt hxs hα hj2 τ₀ hL, by rw [hjF]; exact hD⟩,
    hTA j₁', hsame j₁' hj1 hj2, φ, ι, hle, htt, hxs, hFF, hj2, hsq⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompatibleCharts.ExistenceFromGeometry
