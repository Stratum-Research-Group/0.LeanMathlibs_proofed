import Desingularization.SemistableReduction.StableCharts.GroupLawPowerSeries
import Desingularization.SemistableReduction.StableCharts.ExtendedCoordinatesSeparable
import Desingularization.SemistableReduction.StableCharts.CoordinateTranslationData
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace CompositionLaw

section
variable {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K] {D : ℕ}

noncomputable def evalPrimitiveCoordinates (k : Type u) [Field k] [Algebra k K] (tt : Fin D → K) (θ : K) : MvPolynomial (Option (Fin D)) k →ₐ[k] K :=
  MvPolynomial.aeval fun o => o.elim θ tt

noncomputable def mapAevalCoordinates (G : Polynomial (MvPolynomial (Fin D) k)) (tt : Fin D → K) : Polynomial K :=
  G.map (MvPolynomial.aeval tt).toRingHom

theorem apply_aeval_eq_apply_aeval_of_eq {P : Type*} [CommRing P] (j j' : K →+* P) (tt : Fin D → K)
    (hk : ∀ c : k, j (algebraMap k K c) = j' (algebraMap k K c)) (ht : ∀ i, j (tt i) = j' (tt i))
    (p : MvPolynomial (Fin D) k) : j (MvPolynomial.aeval tt p) = j' (MvPolynomial.aeval tt p) := by
  have hcomp : j.comp (MvPolynomial.aeval (R := k) tt).toRingHom
      = j'.comp (MvPolynomial.aeval (R := k) tt).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [MvPolynomial.aeval_C] using hk c
    · intro i
      simpa using ht i
  exact RingHom.congr_fun hcomp p

theorem apply_root_eq_of_derivative_ne_zero {P S : Type*} [CommRing P] [CommRing S] (j j' : K →+* P) (tt : Fin D → K) (θ : K)
    (G : Polynomial (MvPolynomial (Fin D) k))
    (hk : ∀ c : k, j (algebraMap k K c) = j' (algebraMap k K c)) (ht : ∀ i, j (tt i) = j' (tt i))
    (φ : P →+* S) (hu : ∀ p, IsUnit (φ p) → IsUnit p) (hθ : φ (j θ) = φ (j' θ))
    (hroot : (mapAevalCoordinates G tt).eval θ = 0) (hder : (Polynomial.derivative (mapAevalCoordinates G tt)).eval θ ≠ 0) : j θ = j' θ := by
  have hmap : (mapAevalCoordinates G tt).map j = (mapAevalCoordinates G tt).map j' := by
    ext n
    simp only [Polynomial.coeff_map, mapAevalCoordinates]
    exact apply_aeval_eq_apply_aeval_of_eq j j' tt hk ht _
  set Q := (mapAevalCoordinates G tt).map j with hQ
  have hQa : Q.eval (j θ) = 0 := by
    rw [hQ, Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot, map_zero]
  have hQb : Q.eval (j' θ) = 0 := by
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot, map_zero]
  obtain ⟨c, hc⟩ := Polynomial.binomExpansion Q (j θ) (j' θ - j θ)
  have hx : j θ + (j' θ - j θ) = j' θ := by ring
  rw [hx] at hc
  have hd' : (Polynomial.derivative Q).eval (j θ) = j ((Polynomial.derivative (mapAevalCoordinates G tt)).eval θ) := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hunit : IsUnit ((Polynomial.derivative Q).eval (j θ) + c * (j' θ - j θ)) := by
    apply hu
    rw [map_add, map_mul, map_sub, hθ, sub_self, mul_zero, add_zero, hd']
    exact ((isUnit_iff_ne_zero.2 hder).map j).map φ
  have h0 : (j' θ - j θ) * ((Polynomial.derivative Q).eval (j θ) + c * (j' θ - j θ)) = 0 := by
    linear_combination -hc + hQb - hQa
  exact (sub_eq_zero.1 (hunit.mul_left_eq_zero.1 h0)).symm

theorem ringHom_ext_of_separable_root {P S : Type*} [CommRing P] [CommRing S] (j j' : K →+* P) (tt : Fin D → K) (θ : K)
    (G : Polynomial (MvPolynomial (Fin D) k))
    (hk : ∀ c : k, j (algebraMap k K c) = j' (algebraMap k K c)) (ht : ∀ i, j (tt i) = j' (tt i))
    (φ : P →+* S) (hu : ∀ p, IsUnit (φ p) → IsUnit p) (hθ : φ (j θ) = φ (j' θ))
    (hroot : (mapAevalCoordinates G tt).eval θ = 0) (hder : (Polynomial.derivative (mapAevalCoordinates G tt)).eval θ ≠ 0)
    (hfrac : ∀ x : K, ∃ p q, evalPrimitiveCoordinates k tt θ q ≠ 0 ∧ x = evalPrimitiveCoordinates k tt θ p / evalPrimitiveCoordinates k tt θ q) : j = j' := by
  have hθ' := apply_root_eq_of_derivative_ne_zero j j' tt θ G hk ht φ hu hθ hroot hder
  have hev : ∀ p, j (evalPrimitiveCoordinates k tt θ p) = j' (evalPrimitiveCoordinates k tt θ p) := by
    have hcomp : j.comp (evalPrimitiveCoordinates k tt θ).toRingHom = j'.comp (evalPrimitiveCoordinates k tt θ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simpa [evalPrimitiveCoordinates, MvPolynomial.aeval_C] using hk c
      · intro o
        cases o with
        | none => simpa [evalPrimitiveCoordinates] using hθ'
        | some i => simpa [evalPrimitiveCoordinates] using ht i
    exact fun p => RingHom.congr_fun hcomp p
  ext x
  obtain ⟨p, q, hq, rfl⟩ := hfrac x
  have hu' : IsUnit (j' (evalPrimitiveCoordinates k tt θ q)) := (isUnit_iff_ne_zero.2 hq).map j'
  rw [div_eq_mul_inv, map_mul, map_mul, hev p]
  congr 1
  have h1 : j (evalPrimitiveCoordinates k tt θ q) * j (evalPrimitiveCoordinates k tt θ q)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  have h2 : j' (evalPrimitiveCoordinates k tt θ q) * j' (evalPrimitiveCoordinates k tt θ q)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hq, map_one]
  rw [hev q] at h1
  exact hu'.mul_left_cancel (h1.trans h2.symm)

end
end CompositionLaw
end Desingularization.SemistableReduction.FormalFlows
