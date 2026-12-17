import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightZeroParts.WeightZeroContraction
universe u

section

open AddMonoidAlgebra

def _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightZeroContraction : Prop :=
  ∀ (k K A : Type u) [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (O : Subalgebra A K) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (D : Fin r),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (O : Set K) →
    cπ ≠ 0 → AddMonoidAlgebra.single nπ cπ ∈ R → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R →
    (∀ D', τ D' ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D' (τ D') ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D' 1)) (τ D')⁻¹ ∈ R) →
    ∀ (hπ' : cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D')) ∈ O) (Q : Ideal O) [Q.IsPrime], (⟨_, hπ'⟩ : O) ∉ Q →
      ∃ hℓ : (τ D)⁻¹ ∈ O, ((∀ x : O, (∃ h : AddMonoidAlgebra.single 0 (x : K) ∈ R,
          (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) → x ∈ Q) ↔ (⟨_, hℓ⟩ : O) ∈ Q)

section

variable {k K A : Type u} [Field k] [Field K] [Algebra k K] [CommRing A] [Algebra A K] {r : ℕ}

private theorem single_zero_mem_weightZero (x : K) : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r :=
  Algebra.mem_iInf.2 fun D => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single 0 x) rfl

private theorem mem_of_single_zero_mem {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {O : Subalgebra A K}
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K)) {x : K}
    (hx : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) : x ∈ O := by
  have h : (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := Algebra.mem_inf.2 ⟨hx, single_zero_mem_weightZero x⟩
  rw [hz] at h
  obtain ⟨y, hy, hyx⟩ := h
  have : y = x := single_right_inj.1 hyx
  exact this ▸ hy

private theorem monomialOf_pow {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) (a : ℤ) (N : ℕ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n a ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower c n (N * a) := by
  induction N with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_zero]
  | succ N ih => rw [pow_succ, ih, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]; congr 1; push_cast; ring

private theorem single_zero_eq_monomial_mul (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) :
    (single 0 (cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D'))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist, single_mul_single]
  congr 1
  · rw [two_zsmul, two_nsmul, add_neg_cancel]
  · rw [zpow_two, pow_two]

private theorem exists_pow_mul_mem_of_single_zero_mem_awayFromMonomial {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {O : Subalgebra A K}
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K)) {cπ : K} {nπ : Fin r → ℤ}
    {τ : Fin r → K} (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hτ : ∀ D', τ D' ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D' (τ D') ∈ R ∧ single (-(2 • Pi.single D' 1)) (τ D')⁻¹ ∈ R) {b : K}
    (hb : (single 0 b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ) :
    ∃ M : ℕ, b * (cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D'))) ^ M ∈ O := by
  obtain ⟨x, hx, N, hxN⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_piInverted_iff hc hπ).1 hb
  refine ⟨N, mem_of_single_zero_mem hz ?_⟩
  have hT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ ∈ R := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist_mem (fun D => (hτ D).1) R (fun D => ⟨(hτ D).2.1, (hτ D).2.2⟩) nπ
  have e : (single 0 (b * (cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D'))) ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ (N : ℤ) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nπ ^ N := by
    have h1 : (single 0 (b * (cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D'))) ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
        single 0 b * (single 0 (cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D')))) ^ N := by
      rw [single_pow, single_mul_single, nsmul_zero, add_zero]
    rw [h1, single_zero_eq_monomial_mul, mul_pow, monomialOf_pow hc, hxN, ← mul_assoc, mul_assoc x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]
    congr 3; push_cast; ring
  rw [e]
  exact R.mul_mem (R.mul_mem hx (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_natCast_mem hc hπ N)) (R.pow_mem hT N)

private theorem contraction_iff_mem (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (O : Subalgebra A K) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K)
    (D : Fin r) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (hz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) = (fun x => single 0 x) '' (O : Set K))
    (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R)
    (hτ : ∀ D', τ D' ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D' (τ D') ∈ R ∧ single (-(2 • Pi.single D' 1)) (τ D')⁻¹ ∈ R)
    (hπ' : cπ ^ 2 * ∏ D', τ D' ^ (-(nπ D')) ∈ O) (Q : Ideal O) [Q.IsPrime] (hQ : (⟨_, hπ'⟩ : O) ∉ Q) :
    ∃ hℓ : (τ D)⁻¹ ∈ O, ((∀ x : O, (∃ h : single 0 (x : K) ∈ R,
        (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) → x ∈ Q) ↔ (⟨_, hℓ⟩ : O) ∈ Q) := by
  have hτD := hτ D
  have hℓeq : (single 0 (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * single (-(2 • Pi.single D 1)) (τ D)⁻¹) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, ← mul_assoc, single_mul_single, single_mul_single, one_mul, one_mul]
    congr 1
    rw [two_nsmul, add_neg_cancel]
  have hℓR : (single 0 (τ D)⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    rw [hℓeq]; exact R.mul_mem hu (R.mul_mem hu hτD.2.2)
  have hℓO : (τ D)⁻¹ ∈ O := mem_of_single_zero_mem hz hℓR
  refine ⟨hℓO, fun hall => hall _ ⟨hℓR, ?_⟩, fun hℓQ x hx => ?_⟩
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_divisorIdeal_iff D hu _).2 ⟨1, one_pos, _, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (R.mul_mem hu hτD.2.2), ?_⟩
    rw [pow_one]; exact hℓeq
  · refine hx.elim fun hxR hxH => ?_
    have h1 := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_divisorIdeal_iff D hu _).1 hxH
    refine h1.elim fun N hN => ?_
    refine hN.2.elim fun h hh => ?_
    have hZ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.piInverted_graded hR hc hπ
    let e : Fin r → ℤ := Pi.single D 1
    set c1 : K := h.coeff (-e) with hc1
    have hg : (single (-e) c1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := hZ h hh.1 (-e)
    have hxN : (single 0 ((x : K) ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single (-e) c1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D := by
      have h2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 ((single 0 (x : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0 (h * single e 1) := by
        rw [mul_comm]; exact congrArg (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component 0) hh.2
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component_mul_homogeneous 0 h (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single e 1), zero_sub, single_pow, nsmul_zero, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.component, coeff_single,
        Finsupp.single_eq_same] at h2
      rw [h2]; rfl
    have hb : (single 0 (c1 * c1 * τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := by
      have : (single 0 (c1 * c1 * τ D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single (-e) c1 * single (-e) c1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) := by
        rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial, single_mul_single, single_mul_single]
        congr 1
        rw [two_nsmul]; abel
      rw [this]
      exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hg hg) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted hτD.2.1)
    obtain ⟨M, hM⟩ := exists_pow_mul_mem_of_single_zero_mem_awayFromMonomial hz hc hπ hτ hb
    have hx2 : (x : K) ^ N * (x : K) ^ N = (τ D)⁻¹ * (c1 * c1 * τ D) := by
      have h3 : (single 0 ((x : K) ^ N * (x : K) ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 ((τ D)⁻¹ * (c1 * c1 * τ D)) := by
        have e0 : (single 0 ((x : K) ^ N * (x : K) ^ N) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = single 0 ((x : K) ^ N) * single 0 ((x : K) ^ N) := by
          rw [single_mul_single, add_zero]
        rw [e0, hxN, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, single_mul_single, single_mul_single]
        congr 1
        · rw [neg_add_cancel, add_zero]
        · field_simp [hτD.1]
      exact single_right_inj.1 h3
    have key : x ^ N * x ^ N * (⟨_, hπ'⟩ : O) ^ M = (⟨_, hℓO⟩ : O) * ⟨_, hM⟩ := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
      rw [hx2, mul_assoc]
    have hmem : x ^ N * x ^ N * (⟨_, hπ'⟩ : O) ^ M ∈ Q := by
      rw [key]; exact Q.mul_mem_right _ hℓQ
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h4 | h4
    · rcases Ideal.IsPrime.mem_or_mem ‹_› h4 with h5 | h5 <;> exact Ideal.IsPrime.mem_of_pow_mem ‹_› N h5
    · exact absurd (Ideal.IsPrime.mem_of_pow_mem ‹_› M h4) hQ

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.forall_weightZero_contraction : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightZeroContraction.{u} := fun _k _K _A _ _ _ _ _ _r R O cπ nπ τ D hR hz hc hπ hu hτ hπ' Q _ hQ =>
  contraction_iff_mem R O cπ nπ τ D hR hz hc hπ hu hτ hπ' Q hQ

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightZeroParts.WeightZeroContraction
