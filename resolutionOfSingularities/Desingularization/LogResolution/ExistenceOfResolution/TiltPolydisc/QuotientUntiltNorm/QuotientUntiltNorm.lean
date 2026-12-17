import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.QuotientUntiltNorm
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm (ξ : WittVector p O) (x : WittVector p O ⧸ Ideal.span {ξ}) : ℝ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (Ideal.Quotient.mk_surjective x).choose : ℝ)

variable {V}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (Ideal.Quotient.mk _ y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm
  have h := (Ideal.Quotient.mk_surjective (I := Ideal.span {ξ}) (Ideal.Quotient.mk _ y)).choose_spec
  rw [Ideal.Quotient.eq] at h
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.1 _ _ h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mul {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (x * y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ x * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ y := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1]
  exact NNReal.coe_mul _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_add_le_max {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x y : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (x + y) ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ y) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ]
  exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.1 x y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_zero {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ 0 = 0 := by
  rw [← map_zero (Ideal.Quotient.mk (Ideal.span {ξ})), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ,
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ 1 = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ,
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 1 isUnit_one]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_nonneg (ξ : WittVector p O) (x : WittVector p O ⧸ Ideal.span {ξ}) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ x :=
  NNReal.coe_nonneg _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_le_one {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ x ≤ 1 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ]
  exact_mod_cast (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.1 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_neg {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O ⧸ Ideal.span {ξ}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (-x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ x := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (-1) = 1 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), ← map_neg, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mk hξ,
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.2.2.2.2.2.2.2.2.1 _ isUnit_one.neg]
    rfl
  rw [neg_eq_neg_one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mul hξ, h1, one_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_pow {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O ⧸ Ideal.span {ξ}) (l : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (x ^ l) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ x ^ l := by
  induction l with
  | zero => rw [pow_zero, pow_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_one hξ]
  | succ l ih => rw [pow_succ, pow_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mul hξ, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_sum_lt {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (g : ι → WittVector p O ⧸ Ideal.span {ξ}) (B : ℝ) (hB : 0 < B) (h : ∀ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (g i) < B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (∑ i ∈ s, g i) < B :=
  Finset.sum_induction g (fun q => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ q < B)
    (fun a b ha hb => lt_of_le_of_lt (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_add_le_max hξ a b) (max_lt ha hb)) (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_zero hξ]; exact hB) h

section
variable {k K : Type*} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.normBall {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (ψ : R →+* WittVector p O ⧸ Ideal.span {ξ}) (β : ℝ)
    (hβ : 0 ≤ β) : Submodule R K where
  carrier := {x | ∃ hx : x ∈ R, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ ⟨x, hx⟩) ≤ β}
  zero_mem' := ⟨R.zero_mem, by
    have e : (⟨0, R.zero_mem⟩ : R) = 0 := rfl
    rw [e, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_zero hξ]; exact hβ⟩
  add_mem' := by
    rintro x y ⟨hx, h1⟩ ⟨hy, h2⟩
    refine ⟨R.add_mem hx hy, ?_⟩
    have e : (⟨x + y, R.add_mem hx hy⟩ : R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, map_add]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_add_le_max hξ _ _).trans (max_le h1 h2)
  smul_mem' := by
    rintro r x ⟨hx, h1⟩
    have hm : (r : K) * x ∈ R := R.mul_mem r.2 hx
    refine ⟨hm, ?_⟩
    have e : (⟨r • x, hm⟩ : R) = r * ⟨x, hx⟩ := rfl
    rw [e, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mul hξ]
    calc _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ r) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm V ξ (ψ ⟨x, hx⟩) ≤ 1 * β :=
          mul_le_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_le_one hξ _) h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_nonneg _ _) zero_le_one
      _ = β := one_mul β

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.pow_le_normBall {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (ψ : R →+* WittVector p O ⧸ Ideal.span {ξ})
    (P : Submodule R K) (β : ℝ) (hβ : 0 ≤ β) (hP : P ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.normBall hξ ψ β hβ) :
    ∀ l : ℕ, P ^ l ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.normBall hξ ψ (β ^ l) (pow_nonneg hβ l)
  | 0 => by
    rw [pow_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hx
    refine ⟨r.2, ?_⟩
    have e : (⟨algebraMap R K r, r.2⟩ : R) = r := rfl
    rw [e, pow_zero]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_le_one hξ _
  | l + 1 => by
    rw [pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨hx', h1⟩ := pow_le_normBall hξ ψ P β hβ hP l hx
    obtain ⟨hy', h2⟩ := hP hy
    refine ⟨R.mul_mem hx' hy', ?_⟩
    have e : (⟨x * y, R.mul_mem hx' hy'⟩ : R) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
    rw [e, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_mul hξ, pow_succ]
    exact mul_le_mul h1 h2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.quotientNorm_nonneg _ _) (pow_nonneg hβ l)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuotientUntiltNorm.QuotientUntiltNorm
