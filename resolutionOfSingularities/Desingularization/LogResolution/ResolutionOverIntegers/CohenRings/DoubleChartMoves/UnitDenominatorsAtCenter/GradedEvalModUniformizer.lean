import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CoeffMemGradedPiece
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedCoefficients

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

theorem exists_coeffMemGradedPiece_eval_eq {Rb : Type u} [CommRing Rb] {πb : Rb} {E : Type u} [CommRing E] {N1 nB : ℕ} {W : Type} [AddCommGroup W]
    (pc : W → Set Rb) (pcE : W → Set E) (wβ : Fin N1 → W) (q : E →+* Rb ⧸ Ideal.span {πb})
    (bP : Fin nB → MvPolynomial (Fin N1) Rb) (ε : MvPolynomial (Fin nB) E →+* MvPolynomialModUniformizer πb N1)
    (hε : IsEvalModUniformizer πb q bP ε) (hp : IsGradingBySubsets pc) (hq : ∀ w, ∀ x ∈ pcE w, ∃ xb ∈ pc w, q x = Ideal.Quotient.mk _ xb)
    (hbP : ∀ c, CoeffMemGradedPiece pc wβ 0 (bP c)) (w : W) (z : MvPolynomial (Fin nB) E) (hz : ∀ d, z.coeff d ∈ pcE w) :
    ∃ P, CoeffMemGradedPiece pc wβ w P ∧ ε z = Ideal.Quotient.mk _ P := by
  have hX : ∀ d : Fin nB →₀ ℕ, ∃ Q, CoeffMemGradedPiece pc wβ 0 Q ∧
      ε (MvPolynomial.monomial d 1) = Ideal.Quotient.mk _ Q := by
    intro d
    refine ⟨d.prod (fun i e => bP i ^ e), ?_, ?_⟩
    · exact coeffMemGradedPiece_zero_prod hp wβ _ _ (fun i _ => coeffMemGradedPiece_zero_pow hp wβ (hbP i) _)
    · simp only [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod, map_prod, map_pow, hε.2]
  have hm : ∀ d, ∃ P, CoeffMemGradedPiece pc wβ w P ∧
      ε (MvPolynomial.monomial d (z.coeff d)) = Ideal.Quotient.mk _ P := by
    intro d
    obtain ⟨x, hx, hqx⟩ := hq w _ (hz d)
    obtain ⟨Q, hQ, hεQ⟩ := hX d
    refine ⟨MvPolynomial.C x * Q, by simpa using coeffMemGradedPiece_mul hp wβ (coeffMemGradedPiece_C hp wβ hx) hQ, ?_⟩
    rw [show MvPolynomial.monomial d (z.coeff d) = MvPolynomial.C (z.coeff d) * MvPolynomial.monomial d 1 by
      rw [MvPolynomial.C_mul_monomial, mul_one], map_mul, hε.1 _ _ hqx, hεQ, map_mul]
  have := Finset.sum_induction (fun v => MvPolynomial.monomial v (z.coeff v))
    (fun y => ∃ P, CoeffMemGradedPiece pc wβ w P ∧ ε y = Ideal.Quotient.mk _ P)
    (fun _ _ ⟨P, hP, e⟩ ⟨Q, hQ, f⟩ => ⟨P + Q, coeffMemGradedPiece_add hp wβ hP hQ, by rw [map_add, e, f, map_add]⟩)
    ⟨0, coeffMemGradedPiece_zero hp wβ w, by rw [map_zero, map_zero]⟩ (s := z.support) (fun d _ => hm d)
  rwa [← z.as_sum] at this

theorem isGraded_evalModUniformizer : EvalTauIsGraded.{u} := by
  intro Rb _ πb E _ N1 nB W _ pc pcE wβ q bP ε τ h' H₁ sb hε hp hpE hq hbP hh' hH₁ hN hsb w x hx
  obtain ⟨k, Nn, hNc, hNe⟩ := hN w x hx
  have hz : ∀ d, (Nn * h' ^ k).coeff d ∈ pcE w := by
    have h1 : CoeffMemGradedPiece pcE (0 : Fin nB → W) w Nn := coeffMemGradedPiece_zero_weights_iff.mpr hNc
    have h2 : CoeffMemGradedPiece pcE (0 : Fin nB → W) 0 (h' ^ k) := coeffMemGradedPiece_zero_pow hpE _ (coeffMemGradedPiece_zero_weights_iff.mpr hh') k
    simpa using coeffMemGradedPiece_zero_weights_iff.mp (coeffMemGradedPiece_mul hpE _ h1 h2)
  obtain ⟨P, hP, hεP⟩ := exists_coeffMemGradedPiece_eval_eq pc pcE wβ q bP ε hε hp hq (fun c => coeffMemGradedPiece_of_isWeighted hp wβ (hbP c)) w _ hz
  refine ⟨k, P, isWeighted_of_coeffMemGradedPiece wβ hP, ?_⟩
  rw [← hsb _ _ hεP, ← hsb _ _ hH₁.symm]
  have e : τ.tau x * (algebraMap _ (Localization.Away τ.h) (τ.h * h')) ^ k =
      algebraMap _ (Localization.Away τ.h) (Nn * h' ^ k) := by
    rw [map_mul, mul_pow, ← mul_assoc, hNe, map_mul, map_pow]
  rw [← map_pow, ← map_mul, e]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.GradedCoefficients
