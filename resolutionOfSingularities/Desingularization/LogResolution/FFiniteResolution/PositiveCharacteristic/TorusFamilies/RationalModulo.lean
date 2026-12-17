import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries

def IsRationalMod {R : Type*} [CommRing R] {σ : Type*} (t : R) (F : MvPowerSeries σ R) : Prop :=
  ∃ (h P : MvPolynomial σ R) (G : MvPowerSeries σ R), h.coeff 0 = 1 ∧
    (h : MvPowerSeries σ R) * F - (P : MvPowerSeries σ R) = C t * G

theorem exists_mul_eq_mul_add_C_mul_of_coe_sub_mul_eq {R : Type*} [CommRing R] [IsNoetherianRing R] {σ : Type*} [Finite σ] (s : R)
    (q r : MvPolynomial σ R) (X G : MvPowerSeries σ R)
    (h : (r : MvPowerSeries σ R) - (q : MvPowerSeries σ R) * X = C s * G) :
    ∃ u y z : MvPolynomial σ R, u.coeff 0 = 1 ∧ u * r = q * y + MvPolynomial.C s * z := by
  classical
  set J := MvPolynomial.idealOfVars σ R
  set I : Ideal (MvPolynomial σ R) := Ideal.span {q, MvPolynomial.C s}
  have hw : ∀ n : ℕ, r - (q * truncTotal n X + MvPolynomial.C s * truncTotal n G) ∈ J ^ n := by
    intro n
    have e := congrArg (truncTotalAlgHom σ R n) h
    rw [map_sub, map_mul, map_mul] at e
    have h1 : ∀ p : MvPolynomial σ R, truncTotalAlgHom σ R n (p : MvPowerSeries σ R) =
        Ideal.Quotient.mk (J ^ n) p := fun p => (truncTotalAlgHom σ R n).commutes p
    have h2 : (C s : MvPowerSeries σ R) =
        ((MvPolynomial.C s : MvPolynomial σ R) : MvPowerSeries σ R) :=
      (MvPolynomial.coe_C s).symm
    rw [h2, h1, h1, h1] at e
    rw [truncTotalAlgHom_apply, truncTotalAlgHom_apply, sub_eq_iff_eq_add] at e
    rw [← Ideal.Quotient.eq, map_add, map_mul, map_mul, e]
    ring
  have hM : Ideal.Quotient.mk I r ∈
      (⨅ i : ℕ, J ^ i • ⊤ : Submodule (MvPolynomial σ R) (MvPolynomial σ R ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro n
    have e : Ideal.Quotient.mk I r =
        (r - (q * truncTotal n X + MvPolynomial.C s * truncTotal n G)) •
        (Ideal.Quotient.mk I 1) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one, Ideal.Quotient.eq,
        sub_sub_cancel]
      exact I.add_mem (I.mul_mem_right _ (Ideal.subset_span (by simp)))
        (I.mul_mem_right _ (Ideal.subset_span (by simp)))
    rw [e]
    exact Submodule.smul_mem_smul (hw n) Submodule.mem_top
  obtain ⟨⟨j, hj⟩, hjr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff J _).1 hM
  have hmem : (1 - j) * r ∈ I := by
    have hjr' : Ideal.Quotient.mk I j * Ideal.Quotient.mk I r = Ideal.Quotient.mk I r := by
      have e := hjr
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at e
      exact e
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_sub, map_one, sub_mul, one_mul, hjr',
      sub_self]
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨1 - j, a, b, ?_, ?_⟩
  · have := (MvPolynomial.mem_pow_idealOfVars_iff' 1 j).1 (by simpa using hj) 0 (by simp)
    simp [this]
  · rw [← hab]
    ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledSeries
