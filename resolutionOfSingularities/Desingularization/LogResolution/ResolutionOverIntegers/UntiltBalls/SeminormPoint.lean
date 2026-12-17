import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FontaineThetaExtension
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

section

variable {R : Type*} [CommRing R] {w : R → ℝ≥0}

theorem seminorm_neg_one (hw : IsMulUltrametricSeminorm w) : w (-1) = 1 := by
  have h := hw.2.2.1 (-1) (-1)
  rw [neg_one_mul, neg_neg, hw.2.1] at h
  have h2 : w (-1) * w (-1) = 1 * 1 := by rw [← h, one_mul]
  have h3 : w (-1) ^ 2 = 1 ^ 2 := by rw [sq, sq, h2]
  exact (pow_left_inj₀ (zero_le) (zero_le) two_ne_zero).mp h3

theorem seminorm_neg (hw : IsMulUltrametricSeminorm w) (x : R) : w (-x) = w x := by
  rw [neg_eq_neg_one_mul, hw.2.2.1, seminorm_neg_one hw, one_mul]

theorem seminorm_sub_le_max (hw : IsMulUltrametricSeminorm w) (x y : R) : w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg, ← seminorm_neg hw y]; exact hw.2.2.2 _ _

theorem seminorm_eq_of_sub_eq_zero (hw : IsMulUltrametricSeminorm w) {x y : R} (h : w (x - y) = 0) : w x = w y := by
  apply le_antisymm
  · have := hw.2.2.2 (x - y) y
    rw [sub_add_cancel, h] at this
    exact this.trans (max_le (zero_le) le_rfl)
  · have := hw.2.2.2 (y - x) x
    rw [sub_add_cancel, ← neg_sub, seminorm_neg hw, h] at this
    exact this.trans (max_le (zero_le) le_rfl)

def seminormKer (hw : IsMulUltrametricSeminorm w) : Ideal R where
  carrier := {x | w x = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    exact le_antisymm ((hw.2.2.2 a b).trans (by rw [ha, hb]; simp)) (zero_le)
  zero_mem' := hw.1
  smul_mem' := fun c x hx => by
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [hw.2.2.1, hx, mul_zero]

theorem mem_seminormKer (hw : IsMulUltrametricSeminorm w) (x : R) : x ∈ seminormKer hw ↔ w x = 0 := Iff.rfl

end

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltRingNorm_mk (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    (x : WittVector p O) :
    untiltRingNorm V ξ (Ideal.Quotient.mk _ x) = untiltNorm V ξ x := by
  unfold untiltRingNorm
  apply (hN ξ hξ).2.2.2.2.2.2.1
  rw [← Ideal.Quotient.eq, Function.surjInv_eq Ideal.Quotient.mk_surjective]

theorem untiltRingNorm_eq_zero_iff (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) (x : UntiltRing V ξ) : untiltRingNorm V ξ x = 0 ↔ x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [untiltRingNorm_mk V hN hξ, (hN ξ hξ).2.2.2.2.1, Ideal.Quotient.eq_zero_iff_mem]

theorem isMulUltrametricSeminorm_untiltRingNorm (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) : IsMulUltrametricSeminorm (untiltRingNorm V ξ) := by
  have h := hN ξ hξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [untiltRingNorm_eq_zero_iff V hN hξ]
  · rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), untiltRingNorm_mk V hN hξ]
    exact h.2.2.2.2.2.2.2.2.2.1 1 isUnit_one
  · intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ, h.2.1]
  · intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ, untiltRingNorm_mk V hN hξ]
    exact h.2.2.1 x y

def ExistsPointOfSeminormMvPolynomial (V : PerfectCompleteValuation p O) : Prop :=
  ∀ (N : ℕ) (w : MvPolynomial (Fin N) ℤ → ℝ≥0), IsMulUltrametricSeminorm w → (∀ f, w f ≤ 1) → w (p : _) < 1 →
    ∃ (ξ : WittVector p O) (η : MvPolynomial (Fin N) ℤ →+* UntiltRing V ξ),
      IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r

theorem exists_untiltRing_point_of_finiteType (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hP : ExistsPointOfSeminormMvPolynomial V)
    (R : Type u) [CommRing R] [Algebra.FiniteType ℤ R] (w : R → ℝ≥0) (hw : IsMulUltrametricSeminorm w)
    (hw1 : ∀ x, w x ≤ 1) (hwp : w (p : R) < 1) :
    ∃ (ξ : WittVector p O) (η : R →+* UntiltRing V ξ), IsDistinguished V ξ ∧ ∀ r, untiltRingNorm V ξ (η r) = w r := by
  obtain ⟨N, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType ℤ R›
  have hw' : IsMulUltrametricSeminorm (fun g => w (φ g)) :=
    ⟨by simp [hw.1], by simp [hw.2.1], fun x y => by simp [hw.2.2.1],
      fun x y => by simpa using hw.2.2.2 (φ x) (φ y)⟩
  obtain ⟨ξ, η₀, hξ, hη₀⟩ := hP N (fun g => w (φ g)) hw' (fun g => hw1 _)
    (by simpa using hwp)
  set φr : MvPolynomial (Fin N) ℤ →+* R := φ.toRingHom with hφr
  have hφ' : Function.Surjective φr := hφ
  have hker : RingHom.ker φr ≤ RingHom.ker η₀ := by
    intro g hg
    rw [RingHom.mem_ker] at hg ⊢
    rw [← untiltRingNorm_eq_zero_iff V hN hξ, hη₀]
    have : φ g = 0 := hg
    simp [this, hw.1]
  refine ⟨ξ, RingHom.liftOfSurjective φr hφ' ⟨η₀, hker⟩, hξ, fun r => ?_⟩
  obtain ⟨g, rfl⟩ := hφ' r
  have h2 := RingHom.liftOfRightInverse_comp_apply φr (Function.surjInv hφ')
    (Function.rightInverse_surjInv hφ') ⟨η₀, hker⟩ g
  rw [RingHom.liftOfSurjective, h2]
  exact hη₀ g

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm
