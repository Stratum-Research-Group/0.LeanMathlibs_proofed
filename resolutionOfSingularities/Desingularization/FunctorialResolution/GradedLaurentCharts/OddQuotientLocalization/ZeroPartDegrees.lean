import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.LargestHomogeneousSubideal
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.SquaredPi
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ZeroPartDegrees
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {cτ : K} {mτ : Fin r → ℤ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_two (hc : cπ ≠ 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower cπ nπ 2 = single nπ cπ * single nπ cπ := by
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_one cπ nπ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.monomialPower_add hc]; norm_num

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.inclusion_squaredPi (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (h : (single (2 • nπ - (nπ D) • mτ) (cπ ^ 2 * cτ ^ (-(nπ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R ⟨_, h⟩ = (⟨_, hπ⟩ : R) * ⟨_, hπ⟩ * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (-(nπ D)) := by
  apply Subtype.ext
  show (single (2 • nπ - (nπ D) • mτ) (cπ ^ 2 * cτ ^ (-(nπ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_eq ht.weight_eq_two, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.monomialPower_two hc]; rfl

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_iff (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    {P : Ideal R} [hPp : P.IsPrime]
    (h : (single (2 • nπ - (nπ D) • mτ) (cπ ^ 2 * cτ ^ (-(nπ D))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D R ⟨_, h⟩ ∈ P ↔ (⟨_, hπ⟩ : R) ∈ P := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.inclusion_squaredPi ht hc hπ h]
  constructor
  · intro hx
    have := P.mul_mem_right (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.tauPower ht (nπ D)) hx
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mul_tauPower_neg_mul_tauPower] at this
    exact (hPp.mem_or_mem this).elim id id
  · intro hx; exact P.mul_mem_right _ (P.mul_mem_right _ hx)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_iff_contraction_le (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R cτ mτ) (hc : cπ ≠ 0)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hzh : ∀ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i)))
    (hcl : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ((∀ h : single nπ cπ ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P))
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R)) [hQp : Q.IsPrime] (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) Q) :
    (∀ h : single (2 • nπ - (nπ D) • mτ) (cπ ^ 2 * cτ ^ (-(nπ D))) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, (⟨_, h⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) ∈ Q) ↔
      ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R (zG i)) ≤ Q := by
  obtain ⟨P, hPp, hP, hcP⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.exists_homogeneous_prime_comap_eq hR Q hQ
  have hcl' := @hcl P hPp hP
  have h0 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_zeroPart ht hc hπ
  have e1 : (⟨_, h0⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) ∈ Q ↔ (⟨_, hπ⟩ : R) ∈ P := by
    rw [← hcP, Ideal.mem_comap]; exact @_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.squaredPi_mem_iff _ _ _ _ _ _ D R cπ nπ cτ mτ ht hc hπ P hPp h0
  have e2 : (∀ h : single nπ cπ ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ (⟨_, hπ⟩ : R) ∈ P :=
    ⟨fun h => h hπ, fun h _ => h⟩
  rw [e2] at hcl'
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hcl'.1 (e1.1 (h h0))
    refine ⟨i, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_contraction_eq_comap, ← hcP]; exact Ideal.comap_mono hi
  · rintro ⟨i, hi⟩ _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_contraction_eq_comap, ← hcP] at hi
    haveI := hPp
    exact e1.2 (hcl'.2 ⟨i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_of_comap_zeroPart_le (Q := P) hR ht (hzh i) hi⟩)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.degree_eq_zero_of_mem_weightZero {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K r D) {lam : Fin r → ℤ} (hl : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam) (hf0 : f ≠ 0) :
    lam D = 0 := by
  have hmem : lam ∈ f.coeff.support := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_iff] at hl
    rw [Finsupp.mem_support_iff]
    intro h0; rw [h0, single_zero] at hl; exact hf0 hl
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_iff D f).1 hf lam hmem

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.degrees_vanish_zeroPart {Dset : Finset (Fin r)}
    (hw : ∀ f ∈ R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D ∉ Dset, lam D = 0) :
    ∀ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R, ∀ lam : Fin r → ℤ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam → (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ≠ 0 → ∀ D' ∉ Dset.erase D, lam D' = 0 := by
  intro f hf lam hl hf0 D' hD'
  by_cases h : D' = D
  · subst h; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.degree_eq_zero_of_mem_weightZero ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff _ R f).1 hf).2 hl hf0
  · exact hw f ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R f).1 hf).1 lam hl hf0 D' (fun hm => hD' (Finset.mem_erase.2 ⟨h, hm⟩))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.tauData_zeroPart {Dset : Finset (Fin r)} {τ : Fin r → K}
    (hτ : ∀ D ∈ Dset, τ D ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D) ∈ R ∧ AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹ ∈ R ∧
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) :
    ∀ D' ∈ Dset.erase D, τ D' ≠ 0 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D' (τ D') ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R ∧
      AddMonoidAlgebra.single (-(2 • Pi.single D' 1)) (τ D')⁻¹ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R := by
  intro D' hD'
  obtain ⟨hne, hD's⟩ := Finset.mem_erase.1 hD'
  obtain ⟨h1, h2, h3, h4⟩ := hτ D' hD's
  refine ⟨h1, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨h2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _) ?_⟩,
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D R _).2 ⟨h3, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_weightZero_of_homogeneous D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.homogeneous_single _ _) ?_⟩, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.coordinate_mem_zeroPart hne h4⟩
  · simp [Ne.symm hne]
  · simp [Ne.symm hne]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.contraction_span_homogeneous (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hG : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R G)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.contraction D R G)) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_contraction_eq_comap]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.comap_homogeneous hG

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorContraction_span_homogeneous (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D R) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorContraction D R cπ nπ)) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.span_divisorContraction_eq_comap]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.comap_homogeneous (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.divisorIdeal_homogeneous hR hc hπ D hu)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ZeroPartDegrees
