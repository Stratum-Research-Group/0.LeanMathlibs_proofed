import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ResidueFieldUntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.UntiltRealization
import Mathlib.RingTheory.Polynomial.GaussNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_untiltRingNorm_eq_of_nontrivial (V : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] (hF : BoundedSeminormsArePullbacks V κ) {Λ : Type u}
    [CommRing Λ] [IsLocalRing Λ] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s t φ) (R : Type u) [CommRing R] [Algebra Λ R] [Algebra.FiniteType Λ R]
    (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ x, w x ≤ 1) (hwp : w (p : R) < 1)
    (hwt : ∀ i, w (algebraMap Λ R (t i)) < 1) (hnt : ∃ r, 0 < w r ∧ w r < 1) :
    ∃ (ξ : WittVector p O) (η : R →+* UntiltRing V ξ), IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r := by
  obtain ⟨N, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType Λ R›
  have hw' : IsMulUltrametricSeminorm (fun g => w (f g)) :=
    ⟨by simp [hw.1], by simp [hw.2.1], fun x y => by simp [hw.2.2.1],
      fun x y => by simpa using hw.2.2.2 (f x) (f y)⟩
  obtain ⟨r0, h0, h1⟩ := hnt
  obtain ⟨g0, rfl⟩ := hf r0
  obtain ⟨ξ, η₀, hξ, hη₀⟩ := exists_map_mvPolynomial_untiltRingNorm_eq V hF hB N (fun g => w (f g)) hw' (fun g => hw1 _)
    (by simpa using hwp)
    (fun j => by
      show w (f (MvPolynomial.C (t j))) < 1
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact hwt j)
    ⟨g0, h0, h1⟩
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker η₀ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    rw [← untiltRingNorm_eq_zero_iff V hN hξ, hη₀]
    have : f g = 0 := hg
    simp [this, hw.1]
  have hf' : Function.Surjective f.toRingHom := hf
  refine ⟨ξ, RingHom.liftOfSurjective f.toRingHom hf' ⟨η₀, hker⟩, hξ, fun r => ?_⟩
  obtain ⟨g, rfl⟩ := hf r
  have h2 := RingHom.liftOfSurjective_comp_apply f.toRingHom hf' ⟨η₀, hker⟩ g
  show untiltRingNorm V ξ ((f.toRingHom.liftOfSurjective hf' ⟨η₀, hker⟩) (f.toRingHom g)) = w (f g)
  rw [h2]
  exact hη₀ g

theorem seminormsRealizedByUntilts (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] [CharP κ p] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormsRealizedByUntilts V κ := by
  intro _hAC hF Λ _ _ red e m s t φ hB R _ _ _ w hw hw1 hwp hwt
  classical
  set 𝔭 := seminormKer hw
  have hne : 𝔭 ≠ ⊤ := fun h => by
    have h1 : (1 : R) ∈ 𝔭 := h ▸ Submodule.mem_top
    rw [mem_seminormKer, hw.2.1] at h1
    exact one_ne_zero h1
  have : Nontrivial (R ⧸ 𝔭) := ⟨⟨0, 1, fun h => by
    have h2 : Ideal.Quotient.mk 𝔭 1 = 0 := by rw [map_one]; exact h.symm
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_seminormKer, hw.2.1] at h2
    exact one_ne_zero h2⟩⟩
  let mk := Ideal.Quotient.mk 𝔭
  let wq : R ⧸ 𝔭 → ℝ≥0 := fun q => w (Function.surjInv Ideal.Quotient.mk_surjective q)
  have hwq : ∀ x, wq (mk x) = w x := fun x => seminorm_eq_of_sub_eq_zero hw (by
    rw [← mem_seminormKer hw, ← Ideal.Quotient.eq]
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective (mk x))
  let absQ : AbsoluteValue (R ⧸ 𝔭) ℝ :=
    { toFun := fun q => (wq q : ℝ)
      map_mul' := fun a b => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        show (wq (mk x * mk y) : ℝ) = wq (mk x) * wq (mk y)
        rw [← map_mul, hwq, hwq, hwq, hw.2.2.1, NNReal.coe_mul]
      nonneg' := fun q => (wq q).2
      eq_zero' := fun q => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
        show (wq (mk x) : ℝ) = 0 ↔ mk x = 0
        rw [hwq, NNReal.coe_eq_zero, Ideal.Quotient.eq_zero_iff_mem, mem_seminormKer]
      add_le' := fun a b => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        show (wq (mk x + mk y) : ℝ) ≤ wq (mk x) + wq (mk y)
        rw [← map_add, hwq, hwq, hwq]
        exact_mod_cast (hw.2.2.2 x y).trans (max_le_add_of_nonneg (zero_le) (zero_le)) }
  have habs : ∀ x, absQ (mk x) = (w x : ℝ) := fun x => by
    show (wq (mk x) : ℝ) = _
    rw [hwq]
  have hna : IsNonarchimedean absQ := fun a b => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    show absQ (mk x + mk y) ≤ max (absQ (mk x)) (absQ (mk y))
    rw [← map_add, habs, habs, habs]
    exact_mod_cast hw.2.2.2 x y
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  let gn : Polynomial (R ⧸ 𝔭) → ℝ≥0 := fun f => ⟨f.gaussNorm absQ (1 / 2), f.gaussNorm_nonneg absQ hc0⟩
  have hgn : ∀ f, (gn f : ℝ) = f.gaussNorm absQ (1 / 2) := fun f => rfl
  have hgnC : ∀ x, gn (Polynomial.C (mk x)) = w x := fun x =>
    NNReal.eq (by rw [hgn, Polynomial.gaussNorm_C, habs])
  have hsemi : IsMulUltrametricSeminorm gn := by
    refine ⟨NNReal.eq ?_, NNReal.eq ?_, fun a b => NNReal.eq ?_, fun a b => ?_⟩
    · rw [hgn, Polynomial.gaussNorm_zero]; rfl
    · rw [hgn, ← Polynomial.C_1, Polynomial.gaussNorm_C, AbsoluteValue.map_one]; rfl
    · rw [hgn, NNReal.coe_mul, hgn, hgn]; exact Polynomial.gaussNorm_mul hna hc a b
    · have h1 := Polynomial.isNonarchimedean_gaussNorm absQ hna hc0 a b
      rw [← NNReal.coe_le_coe, NNReal.coe_max, hgn, hgn, hgn]
      exact h1
  have hle1 : ∀ f, gn f ≤ 1 := by
    intro f
    rw [← NNReal.coe_le_coe, hgn, NNReal.coe_one]
    unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (f.coeff i)
      rw [← hx]
      change absQ (mk x) * (1 / 2) ^ i ≤ 1
      rw [habs]
      have h1 : (w x : ℝ) ≤ 1 := by exact_mod_cast hw1 x
      have h2 : ((1 : ℝ) / 2) ^ i ≤ 1 := pow_le_one₀ hc0 (by norm_num)
      calc (w x : ℝ) * (1 / 2) ^ i ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg hc0 i) zero_le_one
        _ = 1 := one_mul 1
    · exact zero_le_one
  have hX : (gn Polynomial.X : ℝ) = 1 / 2 := by
    rw [hgn, ← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial, AbsoluteValue.map_one,
      pow_one, one_mul]
  have : Algebra.FiniteType Λ (R ⧸ 𝔭) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ 𝔭) (Ideal.Quotient.mkₐ_surjective Λ 𝔭)
  have : Algebra.FiniteType Λ (Polynomial (R ⧸ 𝔭)) :=
    Algebra.FiniteType.trans (S := R ⧸ 𝔭) inferInstance inferInstance
  have halg : ∀ c : Λ, algebraMap Λ (Polynomial (R ⧸ 𝔭)) c = Polynomial.C (mk (algebraMap Λ R c)) := fun c => by
    rw [Polynomial.algebraMap_apply]
    rfl
  have hpC : ((p : ℕ) : Polynomial (R ⧸ 𝔭)) = Polynomial.C (mk (p : R)) := by
    rw [map_natCast, map_natCast]
  obtain ⟨ξ, η', hξ, hη'⟩ := exists_untiltRingNorm_eq_of_nontrivial V hF hB (Polynomial (R ⧸ 𝔭)) gn hsemi hle1
    (by rw [hpC, hgnC]; exact hwp) (fun i => by rw [halg, hgnC]; exact hwt i)
    ⟨Polynomial.X, by rw [← NNReal.coe_pos, hX]; norm_num,
      by rw [← NNReal.coe_lt_coe, hX, NNReal.coe_one]; norm_num⟩
  refine ⟨ξ, η'.comp (Polynomial.C.comp mk), hξ, fun r => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, hη', hgnC]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltPointConstruction
