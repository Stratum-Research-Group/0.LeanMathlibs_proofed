import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.SquareRootClosedness
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd (l : Fin r → K) (a : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := single (2 • a) (∏ D, l D ^ (-(a D)))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsSquareRootClosedAwayFromMonomial (O : Subalgebra k K) (l : Fin r → K) (cπ : K) (nπ : Fin r → ℤ) : Prop :=
  ∀ (b : K) (E : Finset (Fin r)), (single 0 (b ^ 2 * ∏ D ∈ E, l D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ nπ →
    (single 0 b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ nπ

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsEvenRoundingClosed (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Prop :=
  ∀ (lam : Fin r → ℤ) (c : K), (single lam c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S → (single (2 • fun D => lam D / 2) c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S

private theorem le_awayFromMonomial (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : B ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

private theorem monomialInv_mem_awayFromMonomial (B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted B c n :=
  Algebra.subset_adjoin (Or.inr rfl)

private theorem single_zero_mem_weightZero (a : K) : (single 0 a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra
  rw [Algebra.mem_iInf]
  intro D
  exact ⟨single (0 : (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) D).ker) a, by simp⟩

private theorem prod_zpow_neg_mul_prod_zpow {l : Fin r → K} (hl : ∀ D, l D ≠ 0) (a : Fin r → ℤ) :
    (∏ D, l D ^ (-(a D))) * ∏ D, l D ^ (a D) = 1 := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun D _ => by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (hl D))])

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_zero (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (0 : Fin r → ℤ) = 1 := by
  simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd, one_def]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_add {l : Fin r → K} (hl : ∀ D, l D ≠ 0) (a b : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (a + b) = _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l a * _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l b := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd
  rw [single_mul_single, smul_add, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun D _ => ?_)
  rw [Pi.add_apply, neg_add, zpow_add₀ (hl D)]

private theorem weightTwoMonomialProd_single_one (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (Pi.single D 1) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial
  congr 1
  rw [Finset.prod_eq_single D (fun b _ hb => by simp [Pi.single_apply, hb]) (fun h => absurd (Finset.mem_univ D) h)]
  simp

private theorem weightTwoMonomialProd_single_neg_one (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (Pi.single D (-1)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial
  rw [Pi.single_neg, smul_neg]
  congr 1
  rw [Finset.prod_eq_single D (fun b _ hb => by simp [Pi.single_apply, hb]) (fun h => absurd (Finset.mem_univ D) h)]
  simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_mem {l : Fin r → K} (hl : ∀ D, l D ≠ 0) {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}
    (hτ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ S ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) ∈ S) (a : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l a ∈ S := by
  classical
  have h1 : ∀ (D : Fin r) (n : ℤ), _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (Pi.single D n) ∈ S := by
    intro D n
    induction n using Int.induction_on with
    | zero => rw [Pi.single_zero, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_zero]; exact S.one_mem
    | succ n ih => rw [Pi.single_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_add hl, weightTwoMonomialProd_single_one]; exact S.mul_mem ih (hτ D).1
    | pred n ih =>
      rw [sub_eq_add_neg, Pi.single_add, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_add hl, weightTwoMonomialProd_single_neg_one]; exact S.mul_mem ih (hτ D).2
  have h2 : ∀ s : Finset (Fin r), _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (∑ D ∈ s, Pi.single D (a D)) ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_zero]; exact S.one_mem
    | insert D s hD ih => rw [Finset.sum_insert hD, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_add hl]; exact S.mul_mem (h1 D _) ih
  have e : (∑ D, Pi.single D (a D) : Fin r → ℤ) = a := Finset.univ_sum_single a
  rw [← e]; exact h2 _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isEvenRoundingClosed_awayFromMonomial {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsEvenRoundingClosed S) {c : K} {m : Fin r → ℤ} (hc : c ≠ 0)
    (hh : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsEvenRoundingClosed (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S c m) := by
  intro lam c' hf
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial hc hh _ hf
  have h2 : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) * single lam c' ∈ S := by
    rw [two_mul, pow_add, mul_assoc]; exact S.mul_mem (S.pow_mem hh N) hN
  have e1 : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) * single lam c' = single ((2 * N) • m + lam) (c ^ (2 * N) * c') := by
    rw [single_pow, single_mul_single]
  rw [e1] at h2
  have h3 := hS _ _ h2
  have e2 : (single (2 • fun D => ((2 * N) • m + lam) D / 2) (c ^ (2 * N) * c') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (2 * N) * single (2 • fun D => lam D / 2) c' := by
    rw [single_pow, single_mul_single]
    congr 1
    funext D
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    push_cast
    rw [mul_assoc]
    generalize (N : ℤ) * m D = x
    omega
  rw [e2] at h3
  rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.monomialInv_pow_mul hc m (2 * N) (single (2 • fun D => lam D / 2) c')]
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S c m).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S c m).pow_mem (monomialInv_mem_awayFromMonomial S c m) _) (le_awayFromMonomial S c m h3)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isEvenRoundingClosed_awayFromMonomial_normalizedLaurentChart {O : Subalgebra k K} {l : Fin r → K} (hl : ∀ D, l D ≠ 0) {cπ : K} {nπ : Fin r → ℤ}
    (hsq : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsSquareRootClosedAwayFromMonomial O l cπ nπ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsEvenRoundingClosed (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ nπ) := by
  classical
  intro lam c hf
  set S := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ nπ
  have hτ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun D =>
    ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩))),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))⟩
  have htq : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l a ∈ S := fun a => le_awayFromMonomial _ _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_mem hl hτ a)
  have e2 : ∀ D, l D ^ (lam D) = (l D ^ (lam D / 2)) ^ 2 * (if lam D % 2 = 1 then l D else 1) := by
    intro D
    rw [← zpow_natCast, ← zpow_mul]
    split_ifs with h
    · rw [← zpow_add_one₀ (hl D)]; congr 1; push_cast; omega
    · rw [mul_one]; congr 1; push_cast; omega
  have hsqmem : (single 0 ((c * ∏ D, l D ^ (lam D / 2)) ^ 2 *
      ∏ D ∈ Finset.univ.filter (fun D => lam D % 2 = 1), l D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S := by
    have h := S.mul_mem (S.mul_mem hf hf) (htq (-lam))
    have e : (single lam c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single lam c * _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (-lam) = single 0 ((c * ∏ D, l D ^ (lam D / 2)) ^ 2 *
        ∏ D ∈ Finset.univ.filter (fun D => lam D % 2 = 1), l D) := by
      unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd
      rw [single_mul_single, single_mul_single]
      congr 1
      · funext D; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Pi.zero_apply]; ring
      · simp only [Pi.neg_apply, neg_neg]
        rw [Finset.prod_congr rfl (fun D _ => e2 D), Finset.prod_mul_distrib, Finset.prod_pow, ← Finset.prod_filter]
        ring
    rw [e] at h; exact h
  have hb := hsq _ _ hsqmem
  have e3 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (fun D => lam D / 2) * single 0 (c * ∏ D, l D ^ (lam D / 2)) =
      single (2 • fun D => lam D / 2) c := by
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd
    rw [single_mul_single, add_zero]
    congr 1
    rw [mul_left_comm, prod_zpow_neg_mul_prod_zpow hl (fun D => lam D / 2), mul_one]
  rw [← e3]
  exact S.mul_mem (htq _) hb

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_unit_mul_decomposition {l : Fin r → K} (hl : ∀ D, l D ≠ 0) {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsEvenRoundingClosed S)
    (htq : ∀ a, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l a ∈ S) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ S) {lam : Fin r → ℤ} (hlam : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f lam) :
    ∃ v ∈ S, ∃ v' ∈ S, ∃ g ∈ S, v * v' = 1 ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous v ∧ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r ∧
      f = (∏ D ∈ Finset.univ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ^ (Int.toNat (lam D % 2))) * v * g := by
  classical
  set c := f.coeff lam
  have hfe : f = single lam c := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.eq_single_of_homogeneous hlam
  set a : Fin r → ℤ := fun D => lam D / 2
  have hf' : (single lam c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S := hfe ▸ hf
  refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l a, htq a, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (-a), htq (-a), _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd l (-a) * single (2 • a) c, S.mul_mem (htq _) (hS lam c hf'),
    ?_, ⟨2 • a, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_single _ _⟩, ?_, ?_⟩
  · rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_add hl, add_neg_cancel, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_zero]
  · unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd
    rw [single_mul_single, smul_neg, neg_add_cancel]
    exact single_zero_mem_weightZero _
  · have eu : (∏ D ∈ Finset.univ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate (K := K) D ^ (Int.toNat (lam D % 2))) = single (fun D => lam D % 2) 1 := by
      simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate, single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
      congr 1
      funext D
      rw [Finset.sum_apply, Finset.sum_eq_single D (fun b _ hb => by simp [Ne.symm hb])
        (fun h => absurd (Finset.mem_univ D) h)]
      simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ two_ne_zero)
    rw [eu, hfe, mul_assoc]
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd
    rw [single_mul_single, single_mul_single, single_mul_single]
    congr 1
    · funext D; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, a]; simp only [nsmul_eq_mul]; push_cast; omega
    · rw [one_mul, ← mul_assoc]
      simp only [Pi.neg_apply, neg_neg]
      rw [prod_zpow_neg_mul_prod_zpow hl, one_mul]

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.SquareRootClosedness
