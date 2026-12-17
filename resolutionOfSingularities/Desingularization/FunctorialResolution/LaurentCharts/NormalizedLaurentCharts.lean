import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.MultiProjection
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Mathlib
namespace Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
universe u

section

open AddMonoidAlgebra

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.single_coeff_mem_adjoin {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (m : Fin r → ℤ) (c : K)
    (h : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k S) (n : Fin r → ℤ) :
    (single n ((single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Algebra.adjoin k S := by
  classical
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with hmn
  · subst hmn; exact h
  · rw [single_zero]; exact Subalgebra.zero_mem _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart_isGraded (O : Subalgebra k K) (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart
  refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.adjoin_graded _ (fun x hx n => ?_)
  have hmem : x ∈ Algebra.adjoin k _ := Algebra.subset_adjoin hx
  rcases hx with ((⟨c, _, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.single_coeff_mem_adjoin _ _ hmem n
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.single_coeff_mem_adjoin _ _ hmem n
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.single_coeff_mem_adjoin _ _ hmem n
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.single_coeff_mem_adjoin _ _ hmem n

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin {O : Subalgebra k K} {l : Fin r → K} {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) :
    x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l :=
  isIntegral_algebraMap (R := _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (x := (⟨x, hx⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded (O : Subalgebra k K) (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) := by
  intro f hf n
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NormalityUnderInversion.isIntegral_component (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart_isGraded O l) hf n

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.weight (l : Fin r → K) (n : Fin r → ℤ) : K := ∏ D, l D ^ (n D / 2)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.weight_zero (l : Fin r → K) : _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l 0 = 1 := by simp [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.weight_add (l : Fin r → K) (hl : ∀ D, l D ≠ 0) (a b : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l (a + b) = _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l a * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l b * ∏ D, l D ^ ((a D + b D) / 2 - a D / 2 - b D / 2).toNat := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.weight
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun D _ => ?_)
  have h0 : 0 ≤ (a D + b D) / 2 - a D / 2 - b D / 2 := by omega
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← zpow_add₀ (hl D), ← zpow_add₀ (hl D), Pi.add_apply]
  congr 1
  omega

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.weight_single_one (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l (Pi.single D 1) = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.weight
  refine Finset.prod_eq_one (fun D' _ => ?_)
  by_cases h : D' = D
  · subst h; simp
  · simp [h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.weight_two_smul_single (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l (2 • Pi.single D 1) = l D := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.weight
  rw [Finset.prod_eq_single D (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ D) h)]
  simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.weight_neg_two_smul_single (l : Fin r → K) (D : Fin r) : _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l (-(2 • Pi.single D 1)) = (l D)⁻¹ := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.weight
  rw [Finset.prod_eq_single D (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ D) h)]
  simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_single_mul_weight_mem {O : Subalgebra k K} {l : Fin r → K} (m : Fin r → ℤ) (c : K) (h : c * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l m ∈ O)
    (n : Fin r → ℤ) : (single m c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff n * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l n ∈ O := by
  classical
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with hmn
  · subst hmn; exact h
  · rw [zero_mul]; exact O.zero_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_mul_weight_mem_of_mem_adjoinLaurentChart (O : Subalgebra k K) (l : Fin r → K) (hl : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O)
    {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (n : Fin r → ℤ) : f.coeff n * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l n ∈ O := by
  classical
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart at hf
  induction hf using Algebra.adjoin_induction generalizing n with
  | mem x hx =>
    rcases hx with ((⟨c, hc, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_single_mul_weight_mem _ _ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_zero, mul_one]; exact hc) n
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_single_mul_weight_mem _ _ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_single_one, mul_one]; exact O.one_mem) n
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_single_mul_weight_mem _ _ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_two_smul_single, inv_mul_cancel₀ (hl D)]; exact O.one_mem) n
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_single_mul_weight_mem _ _ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_neg_two_smul_single, mul_inv_cancel₀ (hl D)]; exact O.one_mem) n
  | algebraMap c =>
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraMap_laurent]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_single_mul_weight_mem _ _ (by rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_zero, mul_one]; exact O.algebraMap_mem c) n
  | add x y _ _ hx hy =>
    rw [coeff_add, Finsupp.add_apply, add_mul]; exact O.add_mem (hx n) (hy n)
  | mul x y _ _ hx hy =>
    rw [coeff_mul, Finsupp.sum, Finset.sum_mul]
    refine O.sum_mem (fun a _ => ?_)
    rw [Finsupp.sum, Finset.sum_mul]
    refine O.sum_mem (fun b _ => ?_)
    split_ifs with hab
    · subst hab
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_add l hl a b]
      have e : x.coeff a * y.coeff b * (_root_.Desingularization.FunctorialResolution.LaurentCharts.weight l a * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l b * ∏ D, l D ^ ((a D + b D) / 2 - a D / 2 - b D / 2).toNat)
          = x.coeff a * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l a * (y.coeff b * _root_.Desingularization.FunctorialResolution.LaurentCharts.weight l b) * ∏ D, l D ^ ((a D + b D) / 2 - a D / 2 - b D / 2).toNat := by
        ring
      rw [e]
      exact O.mul_mem (O.mul_mem (hx a) (hy b)) (Subalgebra.prod_mem _ (fun D _ => O.pow_mem (hlO D) _))
    · rw [zero_mul]; exact O.zero_mem

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_zero_mem_of_mem_adjoinLaurentChart (O : Subalgebra k K) (l : Fin r → K) (hl : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O)
    {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) : f.coeff 0 ∈ O := by
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_mul_weight_mem_of_mem_adjoinLaurentChart O l hl hlO hf 0
  rwa [_root_.Desingularization.FunctorialResolution.LaurentCharts.weight_zero, mul_one] at h

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_zero_finset_sum {ι : Type*} (s : Finset ι) (f : ι → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :
    (∑ i ∈ s, f i).coeff 0 = ∑ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, Finsupp.add_apply, ih]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_of_single_zero_isIntegral (O : Subalgebra k K) (l : Fin r → K) (hl : ∀ D, l D ≠ 0) (hlO : ∀ D, l D ∈ O)
    (hO : IsIntegrallyClosedIn O K) (x : K) (hx : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) (single 0 x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : x ∈ O := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  set N := p.natDegree
  have h := hp
  rw [hpm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at h
  simp_rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at h
  have h0 := congrArg (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => f.coeff 0) h
  simp only [coeff_add, Finsupp.add_apply, _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_zero_finset_sum, single_pow, smul_zero, coeff_mul_single_zero,
    coeff_single, Finsupp.single_eq_same, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  let c : ℕ → O := fun i => ⟨((p.coeff i : _root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff 0,
    _root_.Desingularization.FunctorialResolution.LaurentCharts.coeff_zero_mem_of_mem_adjoinLaurentChart O l hl hlO (p.coeff i).2⟩
  let q : Polynomial O := Polynomial.X ^ N + ∑ i ∈ Finset.range N, Polynomial.C (c i) * Polynomial.X ^ i
  have hqm : q.Monic := Polynomial.monic_X_pow_add (by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (c i) * Polynomial.X ^ i)]
    exact Polynomial.degree_sum_fin_lt (fun i : Fin N => c i))
  have hq : Polynomial.aeval x q = 0 := by
    rw [← h0]
    simp only [q, map_add, map_sum, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    rfl
  have hint : IsIntegral O x := ⟨q, hqm, by rwa [Polynomial.aeval_def] at hq⟩
  have := hO
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  rw [← hy]; exact y.2

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_properties : _root_.Desingularization.FunctorialResolution.LaurentCharts.LaurentChartProperties.{u} := by
  intro k K _ _ _ r O l hl hlO
  refine ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart_isGraded O l, fun D => ⟨?_, ?_, ?_⟩, fun hO x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨D, rfl⟩))))
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩)))
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_of_single_zero_isIntegral O l hl hlO hO x hx
  · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))

end

end Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
