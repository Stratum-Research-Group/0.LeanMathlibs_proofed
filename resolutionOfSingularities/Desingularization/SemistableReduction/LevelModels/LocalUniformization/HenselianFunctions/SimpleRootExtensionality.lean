import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LawPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOfExtendedCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RegularLogCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw

section
variable {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K] {D : ℕ}

noncomputable def evalThetaCoords (k : Type u) [Field k] [Algebra k K] (tt : Fin D → K) (θ : K) : MvPolynomial (Option (Fin D)) k →ₐ[k] K :=
  MvPolynomial.aeval fun o => o.elim θ tt

noncomputable def evalCoeffs {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ K] (G : Polynomial (MvPolynomial (Fin D) R₀))
    (tt : Fin D → K) : Polynomial K :=
  G.map (MvPolynomial.aeval tt).toRingHom

theorem evalCoeffs_map_algebraMap {R₀ : Type*} [CommSemiring R₀] [Algebra R₀ k] [Algebra R₀ K] [IsScalarTower R₀ k K]
    (G : Polynomial (MvPolynomial (Fin D) R₀)) (tt : Fin D → K) :
    evalCoeffs (G.map (MvPolynomial.map (algebraMap R₀ k))) tt = evalCoeffs G tt := by
  rw [evalCoeffs, evalCoeffs, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => MvPolynomial.aeval_map_algebraMap k tt p

theorem apply_aeval_eq_of_eq_on_coords {P : Type*} [CommRing P] (j j' : K →+* P) (tt : Fin D → K)
    (hk : ∀ c : k, j (algebraMap k K c) = j' (algebraMap k K c)) (ht : ∀ i, j (tt i) = j' (tt i))
    (p : MvPolynomial (Fin D) k) : j (MvPolynomial.aeval tt p) = j' (MvPolynomial.aeval tt p) := by
  have h : j.comp (MvPolynomial.aeval (R := k) tt).toRingHom
      = j'.comp (MvPolynomial.aeval (R := k) tt).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [MvPolynomial.aeval_C] using hk c
    · intro i
      simpa using ht i
  exact RingHom.congr_fun h p

theorem apply_root_eq_of_derivative_eval_ne_zero {P S : Type*} [CommRing P] [CommRing S] (j j' : K →+* P) (tt : Fin D → K) (θ : K)
    (G : Polynomial (MvPolynomial (Fin D) k))
    (hk : ∀ c : k, j (algebraMap k K c) = j' (algebraMap k K c)) (ht : ∀ i, j (tt i) = j' (tt i))
    (φ : P →+* S) (hu : ∀ p, IsUnit (φ p) → IsUnit p) (hθ : φ (j θ) = φ (j' θ))
    (hroot : (evalCoeffs G tt).eval θ = 0) (hder : (Polynomial.derivative (evalCoeffs G tt)).eval θ ≠ 0) : j θ = j' θ := by
  have hmap : (evalCoeffs G tt).map j = (evalCoeffs G tt).map j' := by
    ext n
    simp only [Polynomial.coeff_map, evalCoeffs]
    exact apply_aeval_eq_of_eq_on_coords j j' tt hk ht _
  set Q := (evalCoeffs G tt).map j with hQ
  have hQa : Q.eval (j θ) = 0 := by
    rw [hQ, Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot, map_zero]
  have hQb : Q.eval (j' θ) = 0 := by
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot, map_zero]
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion Q (j θ) (j' θ - j θ)
  have hx : j θ + (j' θ - j θ) = j' θ := by ring
  rw [hx] at hc
  have hd' : (Polynomial.derivative Q).eval (j θ) = j ((Polynomial.derivative (evalCoeffs G tt)).eval θ) := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hunit : IsUnit ((Polynomial.derivative Q).eval (j θ) + c * (j' θ - j θ)) := by
    apply hu
    rw [map_add, map_mul, map_sub, hθ, sub_self, mul_zero, add_zero, hd']
    exact ((isUnit_iff_ne_zero.2 hder).map j).map φ
  have h0 : (j' θ - j θ) * ((Polynomial.derivative Q).eval (j θ) + c * (j' θ - j θ)) = 0 := by
    linear_combination -hc + hQb - hQa
  exact (sub_eq_zero.1 (hunit.mul_left_eq_zero.1 h0)).symm

theorem ringHom_ext_of_eq_on_coords_of_simple_root {P S : Type*} [CommRing P] [CommRing S] (j j' : K →+* P) (tt : Fin D → K) (θ : K)
    (G : Polynomial (MvPolynomial (Fin D) k))
    (hk : ∀ c : k, j (algebraMap k K c) = j' (algebraMap k K c)) (ht : ∀ i, j (tt i) = j' (tt i))
    (φ : P →+* S) (hu : ∀ p, IsUnit (φ p) → IsUnit p) (hθ : φ (j θ) = φ (j' θ))
    (hroot : (evalCoeffs G tt).eval θ = 0) (hder : (Polynomial.derivative (evalCoeffs G tt)).eval θ ≠ 0)
    (hfrac : ∀ x : K, ∃ p q, evalThetaCoords k tt θ q ≠ 0 ∧ x = evalThetaCoords k tt θ p / evalThetaCoords k tt θ q) : j = j' := by
  have hθ' := apply_root_eq_of_derivative_eval_ne_zero j j' tt θ G hk ht φ hu hθ hroot hder
  have hev : ∀ p, j (evalThetaCoords k tt θ p) = j' (evalThetaCoords k tt θ p) := by
    have h : j.comp (evalThetaCoords k tt θ).toRingHom = j'.comp (evalThetaCoords k tt θ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa [evalThetaCoords, MvPolynomial.aeval_C] using hk c
      · intro o
        cases o with
        | none => simpa [evalThetaCoords] using hθ'
        | some i => simpa [evalThetaCoords] using ht i
    exact fun p => RingHom.congr_fun h p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := hfrac x
  have hu' : IsUnit (j' (evalThetaCoords k tt θ q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalThetaCoords k tt θ q) * j (evalThetaCoords k tt θ q)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalThetaCoords k tt θ q) * j' (evalThetaCoords k tt θ q)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact hu'.mul_left_cancel (h1.trans h2.symm)

end
end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
