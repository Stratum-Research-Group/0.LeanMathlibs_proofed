import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.Masks
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.ChildNormalizedBlowup
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.TauTwist
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorIdealMembership
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.OddIdealDivision
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
  {τ : Fin r → K} {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.weight_eq_zero_of_single_mem (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) {c : K} {m : Fin r → ℤ} (hc : c ≠ 0)
    (hm : AddMonoidAlgebra.single m c ∈ R) : ∀ D ∉ Dset, m D = 0 :=
  fun D hD => hI.2.2.2.2.2.2.2.2.2.2.1 _ hm m (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single m c) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.single_ne_zero hc) D hD

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) {m : Fin r → ℤ} (hm : ∀ D ∉ Dset, m D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m ∈ R := by
  classical
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hτ' : ∀ D', (fun D => if D ∈ Dset then τ D else 1) D' ≠ 0 := by
    intro D'
    by_cases hD' : D' ∈ Dset
    · simp only [if_pos hD']; exact (hu D' hD').1
    · simp only [if_neg hD']; exact one_ne_zero
  have ht := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.MaskedBlowupQuotient.monomialPower_mem_of_masked hτ' R (· ∈ Dset) (fun D hD => by
    simp only [if_pos hD]; exact ⟨(hu D hD).2.1, (hu D hD).2.2.1⟩) m hm
  have he : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist (fun D => if D ∈ Dset then τ D else 1) m = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist; rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.prod_ite_pow_neg_weight Dset τ m hm]
  rwa [he] at ht

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ne_zero_or_eq_zero (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant R zG cπ nπ τ Dset dG) {m : Fin r → ℤ} (hm : ∀ D ∉ Dset, m D = 0) (D : Fin r) :
    τ D ≠ 0 ∨ m D = 0 := by
  by_cases hD : D ∈ Dset
  · exact Or.inl (hI.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD).1
  · exact Or.inr (hm D hD)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mul_neg {m : Fin r → ℤ} (h : ∀ D, τ D ≠ 0 ∨ m D = 0) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ m * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ (-m) = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist
  rw [single_mul_single, ← Finset.prod_mul_distrib, one_def]
  congr 1
  · simp
  · refine Finset.prod_eq_one fun D _ => ?_
    rcases h D with h | h
    · rw [Pi.neg_apply, neg_neg, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ h)]
    · simp [h]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_add (a b : Fin r → ℤ) (h : ∀ D, τ D ≠ 0 ∨ (a D = 0 ∧ b D = 0)) :
    ∏ D : Fin r, τ D ^ (-((a + b) D)) = (∏ D : Fin r, τ D ^ (-(a D))) * ∏ D : Fin r, τ D ^ (-(b D)) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun D _ => ?_
  rcases h D with h | ⟨ha, hb⟩
  · rw [Pi.add_apply, neg_add, zpow_add₀ h]
  · simp [ha, hb]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_mul (c d : K) (a b : Fin r → ℤ) (h : ∀ D, τ D ≠ 0 ∨ (a D = 0 ∧ b D = 0)) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c * d) (a + b) =
      AddMonoidAlgebra.single 0 ((c ^ 2 * ∏ D : Fin r, τ D ^ (-(a D))) * (d ^ 2 * ∏ D : Fin r, τ D ^ (-(b D)))) := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.prod_zpow_neg_add a b h]
  congr 1
  ring

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.squareNorm_quotient (c : K) (m : Fin r → ℤ) (E : Fin r) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ (c ^ 2 * τ E ^ (-(m E))) (2 • m - (m E) • (2 • Pi.single E 1)) =
      AddMonoidAlgebra.single 0 ((c ^ 2 * ∏ D : Fin r, τ D ^ (-(m D))) ^ 2) := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm
  congr 1
  have hp : (∏ D : Fin r, τ D ^ (-(((2 • m - (m E) • (2 • Pi.single E (1 : ℤ)) : Fin r → ℤ) D)))) * (τ E ^ (-(m E))) ^ 2 =
      (∏ D : Fin r, τ D ^ (-(m D))) ^ 2 := by
    rw [← Finset.prod_pow]
    rw [show (τ E ^ (-(m E))) ^ 2 = ∏ D : Fin r, (if D = E then (τ D ^ (-(m D))) ^ 2 else 1) by
      rw [Finset.prod_ite_eq' Finset.univ E]; simp]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun D _ => ?_
    by_cases hDE : D = E
    · subst hDE
      have h0 : ((2 • m - (m D) • (2 • Pi.single D (1 : ℤ)) : Fin r → ℤ) D) = 0 := by simp <;> ring
      rw [h0, neg_zero, zpow_zero, one_mul, if_pos rfl]
    · simp only [if_neg hDE, mul_one]
      have : ((2 • m - (m E) • (2 • Pi.single E (1 : ℤ)) : Fin r → ℤ) D) = m D * 2 := by
        simp [hDE] <;> ring
      rw [show -(((2 • m - (m E) • (2 • Pi.single E (1 : ℤ)) : Fin r → ℤ) D)) = (-(m D)) * 2 by rw [this]; ring,
        zpow_mul]
      norm_cast
  rw [mul_pow, mul_pow, ← hp]
  ring

end

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}
variable {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {C : Subalgebra A (FractionRing A)} {s : ℕ}
  {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)} {cS : FractionRing A} {nS : Fin r → ℤ} {τ : Fin r → FractionRing A}
  {Dset : Finset (Fin r)} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.coordinate_mul_coordinate_mul_single (E : Fin r) (t : FractionRing A) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E * AddMonoidAlgebra.single (-(2 • Pi.single E 1)) t⁻¹) =
      AddMonoidAlgebra.single 0 t⁻¹ := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate
  rw [← mul_assoc, single_mul_single, single_mul_single, one_mul, one_mul]
  congr 1
  rw [two_nsmul]; abel

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.inv_weightTwo_mem_chart (hCS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant S zG cS nS τ Dset dG) {E : Fin r} (hE : E ∈ Dset) : (τ E)⁻¹ ∈ C := by
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1 E hE
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCS ?_
  rw [← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.coordinate_mul_coordinate_mul_single]
  exact S.mul_mem hu.2.2.2 (S.mul_mem hu.2.2.2 hu.2.2.1)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.comap_divisorIdeal_eq (hCS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => AddMonoidAlgebra.single 0 x) '' (C : Set _))
    (hI : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionInvariant S zG cS nS τ Dset dG) {E : Fin r} (hE : E ∈ Dset)
    {p : C} (hp : AddMonoidAlgebra.single 0 (p : FractionRing A) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ cS nS) (Q : Ideal C) [hQ : Q.IsPrime]
    (hpQ : p ∉ Q) (y : C) (hy : (y : FractionRing A) = (τ E)⁻¹) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal E S cS nS).comap (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero (fun x hx => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.single_zero_mem_of_mem_chart hCS hx)) ≤ Q ↔ y ∈ Q := by
  have hu := hI.2.2.2.2.2.2.2.2.2.2.2.2.1 E hE
  have hc : cS ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hπ : AddMonoidAlgebra.single nS cS ∈ S := hI.2.2.2.2.2.2.2.2.1
  have hT : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS ∈ S := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.tauTwist_mem hI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.weight_eq_zero_of_single_mem hI hc hπ)
  have hπT : (AddMonoidAlgebra.single nS cS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS =
      AddMonoidAlgebra.single 0 (p : FractionRing A) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.sq_mul_tauTwist, hp]; rfl
  constructor
  · intro hJ
    apply hJ
    rw [Ideal.mem_comap, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.mem_divisorIdeal_iff E hu.2.2.2]
    refine ⟨1, one_pos, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate E * AddMonoidAlgebra.single (-(2 • Pi.single E 1)) (τ E)⁻¹,
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.le_piInverted (S.mul_mem hu.2.2.2 hu.2.2.1), ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero_apply, hy, pow_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.coordinate_mul_coordinate_mul_single]
  · intro hyQ x hx
    rw [Ideal.mem_comap] at hx
    obtain ⟨N, hN, c, hcS, M, he⟩ := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.mem_divisorIdeal_iff_exists_mul_pow hc hπ E hu.2.2.2 _).1 hx
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.chartToDegreeZero_apply, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.monomialPower_natCast_eq_pow] at he
    have hc' : c = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate E * (AddMonoidAlgebra.single 0 (x : FractionRing A) ^ N *
        AddMonoidAlgebra.single nS cS ^ M) := by
      rw [he, ← mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_coordinate, one_mul]
    have e1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial E (τ E) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2 = AddMonoidAlgebra.single 0 (τ E) := by
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate
      rw [sq, single_mul_single, single_mul_single, mul_one, mul_one]
      congr 1
      rw [two_nsmul]; abel
    have hw : AddMonoidAlgebra.single 0 (τ E * (x : FractionRing A) ^ (2 * N) * (p : FractionRing A) ^ M) =
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial E (τ E) * c ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS ^ M := by
      rw [hc']
      calc AddMonoidAlgebra.single 0 (τ E * (x : FractionRing A) ^ (2 * N) * (p : FractionRing A) ^ M)
          = AddMonoidAlgebra.single 0 (τ E) * (AddMonoidAlgebra.single 0 (x : FractionRing A) ^ N) ^ 2 *
              (AddMonoidAlgebra.single 0 (p : FractionRing A)) ^ M := by
            simp only [single_pow, single_mul_single, smul_zero, add_zero]
            congr 1; ring
        _ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial E (τ E) * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate E : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2) *
              (AddMonoidAlgebra.single 0 (x : FractionRing A) ^ N) ^ 2 *
              ((AddMonoidAlgebra.single nS cS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ^ 2 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalizedBlowupQuotient.tauTwist τ nS) ^ M := by rw [e1, hπT]
        _ = _ := by ring
    have hmem : τ E * (x : FractionRing A) ^ (2 * N) * (p : FractionRing A) ^ M ∈ C :=
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.mem_chart_of_single_zero_mem hCS (hw ▸ S.mul_mem (S.mul_mem hu.2.1 (S.pow_mem hcS 2)) (S.pow_mem hT M))
    have hxy : x ^ (2 * N) * p ^ M = y * ⟨_, hmem⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, hy]
      field_simp [hu.1]
    have h2 : x ^ (2 * N) * p ^ M ∈ Q := hxy ▸ Q.mul_mem_right _ hyQ
    rcases hQ.mem_or_mem h2 with h3 | h3
    · exact hQ.mem_of_pow_mem _ h3
    · exact absurd (hQ.mem_of_pow_mem _ h3) hpQ

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.NodeChildren.AwayFromPi.ChildWeightDichotomy
