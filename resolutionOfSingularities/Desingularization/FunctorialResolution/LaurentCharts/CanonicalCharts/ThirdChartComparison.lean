import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SecondChartDescent
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartComparison
universe u

section

open AddMonoidAlgebra

section

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_mul_single_zero {K' : Type u} [Field K'] {r : ℕ} (a b : K') :
    (single 0 a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * single 0 b = single 0 (a * b) := by
  rw [single_mul_single, add_zero]

end

section

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.zpow_mem_of_mem_of_inv_mem (S : Subalgebra k L) {x : L} (hx : x ∈ S) (hxi : x⁻¹ ∈ S) (z : ℤ) : x ^ z ∈ S := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast]; exact S.pow_mem hx n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact S.pow_mem hxi n

end

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_pow_mem_of_weightTwoMonomials (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (lam : Fin r → K) (hl : ∀ D, lam D ≠ 0)
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (lam D)⁻¹ ∈ S) (hti : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (lam D) ∈ S) (D : Fin r) (z : ℤ) :
    (single (-(2 • Pi.single D z)) (lam D ^ z) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · have e : (single (-(2 • Pi.single D (n : ℤ))) (lam D ^ (n : ℤ)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (lam D) ^ n := by
      unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial
      rw [single_pow, zpow_natCast]
      congr 1
      ext D'
      by_cases h : D' = D
      · subst h; simp [mul_comm]
      · simp [h]
    rw [e]; exact S.pow_mem (hti D) n
  · have e : (single (-(2 • Pi.single D (-(n : ℤ)))) (lam D ^ (-(n : ℤ))) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (lam D)⁻¹ ^ n := by
      unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial
      rw [single_pow, zpow_neg, zpow_natCast, inv_pow]
      congr 1
      ext D'
      by_cases h : D' = D
      · subst h; simp [mul_comm]
      · simp [h]
    rw [e]; exact S.pow_mem (ht D) n

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_prod_pow_mem_of_weightTwoMonomials (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (lam : Fin r → K) (hl : ∀ D, lam D ≠ 0)
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (lam D)⁻¹ ∈ S) (hti : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (lam D) ∈ S) (m : Fin r → ℤ) :
    (single (-(2 • m)) (∏ D, lam D ^ m D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S := by
  classical
  have e : (single (-(2 • m)) (∏ D, lam D ^ m D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) =
      ∏ D, (single (-(2 • Pi.single D (m D))) (lam D ^ m D) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    rw [AddMonoidAlgebra.prod_single]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, Finset.univ_sum_single]
  rw [e]
  exact Subalgebra.prod_mem _ fun D _ => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_pow_mem_of_weightTwoMonomials S lam hl ht hti D (m D)

end

section

variable {k K KB : Type u} [Field k] [Field K] [Field KB] [Algebra k K] [Algebra k KB] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_of_mem_span_of_forall {Z : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)} {S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)} {t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r}
    (hS : ∀ y ∈ S, y * t ∈ Z) : ∀ w ∈ Submodule.span Z S, w * t ∈ Z := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem y hy => exact hS y hy
  | zero => rw [zero_mul]; exact Z.zero_mem
  | add a b _ _ ha hb => rw [add_mul]; exact Z.add_mem ha hb
  | smul z a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
    exact Z.mul_mem z.2 ha

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mapRingHom_monomialInverse (φ : K →+* KB) (c : K) (n : Fin r → ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ c) n := by
  simp only [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, AddMonoidAlgebra.mapRingHom_single, map_inv₀]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_normalizedGradedBlowup_mem (φ₁ φ₂ : K →+* KB) (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K)
    (nn : Fin r → ℤ) (Z : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)) (hZc : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn Z)
    (hY : ∀ y ∈ Y, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ y ∈ Z) (c c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) (hc' : c' ∈ Z)
    (hcc : c' * c = 1)
    (hGn : ∀ g ∈ Gn, c * AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ g ∈
      Submodule.span Z (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' Gn'))
    (hGnρ : ∀ g' ∈ Gn', AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ cn) nn ∈ Z) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ x ∈ Z := by
  intro x hx
  have hx' : IsIntegral (Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn nn) '' Gn)) x := by
    simpa [_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] using hx
  refine hZc _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_map_of_map_mem _ Z _ (fun y hy => ?_) hx')
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with hz | ⟨g, hg, rfl⟩
    · exact hY z hz
    · rw [RingHom.map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mapRingHom_monomialInverse]
      have h1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_of_mem_span_of_forall (Z := Z) (t := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ cn) nn)
        (by rintro _ ⟨g', hg', rfl⟩; exact hGnρ g' hg') _ (hGn g hg)
      have e : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ cn) nn =
          c' * (c * AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ cn) nn) := by
        rw [← mul_assoc, ← mul_assoc, hcc, one_mul]
      rw [e]
      exact Z.mul_mem hc' h1
  | algebraMap a =>
    exact hY _ (Y.algebraMap_mem a)
  | add a b _ _ ha hb => rw [RingHom.map_add]; exact Z.add_mem ha hb
  | mul a b _ _ ha hb => rw [RingHom.map_mul]; exact Z.mul_mem ha hb

end

section

variable {k K KB : Type u} [Field k] [Field K] [Field KB] [Algebra k K] [Algebra k KB] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_quotient_mem_and_square_mem (φ₁ φ₂ : K →+* KB) (Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn cn' : K) (nn nn' : Fin r → ℤ)
    (Z : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)) (c c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) (hc' : c' ∈ Z) (hcc : c' * c = 1)
    (hπ : c * (single nn (φ₁ cn) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈
      Submodule.span Z (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' Gn'))
    (hGn' : ∀ g' ∈ Gn', AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ cn') nn' ∈ Z)
    (lam : Fin r → KB) (hl : ∀ D, lam D ≠ 0)
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (lam D)⁻¹ ∈ Z) (hti : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (lam D) ∈ Z) :
    (single (nn - nn') (φ₁ cn / φ₂ cn') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ Z ∧
    (single 0 ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, lam D ^ (nn D - nn' D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ Z := by
  have h1 : c * (single nn (φ₁ cn) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ cn') nn' ∈ Z :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_of_mem_span_of_forall (by rintro _ ⟨g', hg', rfl⟩; exact hGn' g' hg') _ hπ
  have hρ : (single (nn - nn') (φ₁ cn / φ₂ cn') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ Z := by
    have e : (single (nn - nn') (φ₁ cn / φ₂ cn') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) =
        c' * (c * (single nn (φ₁ cn) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₂ cn') nn') := by
      rw [← mul_assoc, ← mul_assoc, hcc, one_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, sub_eq_add_neg, div_eq_mul_inv]
    rw [e]; exact Z.mul_mem hc' h1
  refine ⟨hρ, ?_⟩
  have e2 : (single 0 ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, lam D ^ (nn D - nn' D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) =
      (single (nn - nn') (φ₁ cn / φ₂ cn') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ^ 2 *
        single (-(2 • (nn - nn'))) (∏ D, lam D ^ (nn - nn') D) := by
    rw [single_pow, single_mul_single]
    congr 1
    simp
  rw [e2]
  exact Z.mul_mem (Z.pow_mem hρ 2) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_prod_pow_mem_of_weightTwoMonomials Z lam hl ht hti _)

end

section

variable {k K KB : Type u} [Field k] [Field K] [Field KB] [Algebra k K] [Algebra k KB] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_mem_span_of_forall_map_mem_span (Λ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) (Y₁ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Ŷ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r))
    (hY : ∀ y ∈ Y₁, Λ y ∈ Ŷ) (S₁ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (S₂ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r))
    (h : ∀ x ∈ S₁, Λ x ∈ Submodule.span Ŷ S₂) :
    ∀ z ∈ Submodule.span Y₁ S₁, Λ z ∈ Submodule.span Ŷ S₂ := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul y a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem (hY y y.2) ha

end

section

variable {B L : Type u} [CommRing B] [Field L] [Algebra B L]

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_smul_mem_span_of_unit_mul (T : Subalgebra B L) (Q : Ideal T) [hQ : Q.IsPrime] {hv : L} (hh : hv ∈ T)
    (hhQ : (⟨hv, hh⟩ : T) ∉ Q) (hv0 : hv ≠ 0) (u : L) (hu0 : u ≠ 0)
    (hu : u ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv) (hui : u⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv)
    (z : L) (S : Set L) (hw : u * z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv T hv) S) :
    ∃ m : T, m ∉ Q ∧ m • z ∈ Submodule.span T S := by
  obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_adjoinInverse hh hv0 hw
  obtain ⟨t1, ht1, a1, hea⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hh hv0).1 hu
  obtain ⟨t2, ht2, a2, hea2⟩ := (_root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_iff hh hv0).1 hui
  have ht1e : t1 = u * hv ^ a1 := by
    rw [hea, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv0), mul_one]
  have ht2e : t2 = u⁻¹ * hv ^ a2 := by
    rw [hea2, inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hv0), mul_one]
  refine ⟨(⟨hv, hh⟩ : T) ^ M * ⟨t1, ht1⟩, ?_, ?_⟩
  · have ht1Q : (⟨t1, ht1⟩ : T) ∉ Q := by
      intro hm
      have hmul : (⟨t1, ht1⟩ : T) * ⟨t2, ht2⟩ = (⟨hv, hh⟩ : T) ^ (a1 + a2) := by
        apply Subtype.ext
        show t1 * t2 = hv ^ (a1 + a2)
        rw [ht1e, ht2e, pow_add]
        field_simp
      have hm' := Q.mul_mem_right (⟨t2, ht2⟩ : T) hm
      rw [hmul] at hm'
      exact hhQ (hQ.mem_of_pow_mem _ hm')
    intro hm
    rcases hQ.mem_or_mem hm with hm | hm
    · exact hhQ (hQ.mem_of_pow_mem _ hm)
    · exact ht1Q hm
  · have e3 : ((⟨hv, hh⟩ : T) ^ M * ⟨t1, ht1⟩) • z = hv ^ a1 * (hv ^ M * (u * z)) := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      show (hv ^ M * t1) * z = _
      rw [ht1e]; ring
    rw [e3]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem_subalgebra (T.pow_mem hh _) hM

end

section

variable {k K KB : Type u} [Field k] [Field K] [Field KB] [Algebra k K] [Algebra k KB] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_monomialInverse_mem_normalizedGradedBlowup (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c : K) (n : Fin r → ℤ) {g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hg : g ∈ G) : g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y G c n := by
  show g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ (integralClosure (Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G))
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)).restrictScalars k
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)⟩ :
    Algebra.adjoin k ((Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ (fun g => g * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) '' G)))

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.thirdChart_comparison (φ₁ φ₂ : K →+* KB) (Y Y' : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Gn Gn' : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn cn' : K)
    (nn nn' : Fin r → ℤ) (hcn : cn ≠ 0) (hcn' : cn' ≠ 0) (hπ : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Gn)
    (hπ' : (single nn' cn' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ Gn') (l l' : Fin r → K) (hl : ∀ D, φ₁ (l D) ≠ 0) (hl' : ∀ D, φ₂ (l' D) ≠ 0)
    (R2 R1 : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)) (hR2c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn R2)
    (hΛN' : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y' Gn' cn' nn', AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ x ∈ R2)
    (hΛN : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ x ∈ R1)
    (ht₂ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ₂ (l' D))⁻¹ ∈ R2 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (φ₂ (l' D)) ∈ R2)
    (ht₁ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ₁ (l D))⁻¹ ∈ R1 ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (φ₁ (l D)) ∈ R1)
    (x₂ x₁ : KB) (hx₂0 : x₂ ≠ 0) (hx₂R : (single 0 x₂ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ R2)
    (Ŷ₂ Ŷ₁ : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r)) (hŶ₂ : ∀ z ∈ Ŷ₂, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) (hŶ₁ : ∀ z ∈ Ŷ₁, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R1 x₁ 0)
    (hY₂ : ∀ y ∈ Y, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ y ∈ Ŷ₂)
    (c c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) (hcc : c' * c = 1) (hc'₂ : c' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) (hc'₁ : c' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R1 x₁ 0)
    (hGnT₂ : ∀ g ∈ Gn, c * AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ g ∈
      Submodule.span Ŷ₂ (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ '' Gn'))
    (hGnT₁ : ∀ g ∈ Gn', c * AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ g ∈
      Submodule.span Ŷ₁ (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ '' Gn)) :
    (single 0 ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0 ∧
    (single 0 ((φ₂ cn' / φ₁ cn) ^ 2 * ∏ D, φ₁ (l D) ^ (nn' D - nn D)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R1 x₁ 0 ∧
    (φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D) ≠ 0 ∧
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup Y Gn cn nn, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₁ x ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) 0 := by
  have hc1 : φ₁ cn ≠ 0 := (map_ne_zero φ₁).2 hcn
  have hc2 : φ₂ cn' ≠ 0 := (map_ne_zero φ₂).2 hcn'
  have hR2Z : ∀ z ∈ R2, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0 := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hR1Z : ∀ z ∈ R1, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R1 x₁ 0 := fun z hz => Algebra.subset_adjoin (Or.inl hz)
  obtain ⟨hρi, hε⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_quotient_mem_and_square_mem φ₁ φ₂ Gn' cn cn' nn nn' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) c c' hc'₂ hcc
    (by
      have := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_forall_mem (B := k) hŶ₂ (hGnT₂ _ hπ)
      rwa [AddMonoidAlgebra.mapRingHom_single] at this)
    (fun g' hg' => by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mapRingHom_monomialInverse, ← RingHom.map_mul]
      exact hR2Z _ (hΛN' _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_monomialInverse_mem_normalizedGradedBlowup _ _ _ _ hg')))
    (fun D => φ₂ (l' D)) hl' (fun D => hR2Z _ (ht₂ D).1) (fun D => hR2Z _ (ht₂ D).2)
  obtain ⟨-, hε'⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_quotient_mem_and_square_mem φ₂ φ₁ Gn cn' cn nn' nn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R1 x₁ 0) c c' hc'₁ hcc
    (by
      have := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_forall_mem (B := k) hŶ₁ (hGnT₁ _ hπ')
      rwa [AddMonoidAlgebra.mapRingHom_single] at this)
    (fun g' hg' => by
      rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mapRingHom_monomialInverse, ← RingHom.map_mul]
      exact hR1Z _ (hΛN _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_monomialInverse_mem_normalizedGradedBlowup _ _ _ _ hg')))
    (fun D => φ₁ (l D)) hl (fun D => hR1Z _ (ht₁ D).1) (fun D => hR1Z _ (ht₁ D).2)
  have hε0 : (φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (div_ne_zero hc1 hc2)) (Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hl' D))
  refine ⟨hε, hε', hε0, ?_⟩
  have hZ2c : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn hR2c hx₂0 hx₂R
  have hZ3c := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn hZ2c hε0 hε
  have hZ23 : ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) 0 :=
    fun z hz => Algebra.subset_adjoin (Or.inl hz)
  have hρ : (single (nn' - nn) (φ₂ cn' / φ₁ cn) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) ∈
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R2 x₂ 0) ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) 0 := by
    have e : (single (nn' - nn) (φ₂ cn' / φ₁ cn) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra KB r) =
        single (nn - nn') (φ₁ cn / φ₂ cn') *
          (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse ((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D)) 0 *
            single (-(2 • (nn - nn'))) (∏ D, φ₂ (l' D) ^ (nn - nn') D)) := by
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, single_mul_single]
      have hP : (∏ D, φ₂ (l' D) ^ (nn D - nn' D)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun D _ => zpow_ne_zero _ (hl' D)
      congr 1
      · simp only [neg_zero, zero_add, two_smul]; abel
      · show φ₂ cn' / φ₁ cn = φ₁ cn / φ₂ cn' * (((φ₁ cn / φ₂ cn') ^ 2 * ∏ D, φ₂ (l' D) ^ (nn D - nn' D))⁻¹ *
          ∏ D, φ₂ (l' D) ^ (nn D - nn' D))
        field_simp
    rw [e]
    refine Subalgebra.mul_mem _ (hZ23 _ hρi) (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr rfl)) ?_)
    exact hZ23 _ (hR2Z _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_prod_pow_mem_of_weightTwoMonomials R2 (fun D => φ₂ (l' D)) hl' (fun D => (ht₂ D).1) (fun D => (ht₂ D).2) _))
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_normalizedGradedBlowup_mem φ₁ φ₂ Y Gn Gn' cn nn _ hZ3c (fun y hy => hZ23 _ (hŶ₂ _ (hY₂ y hy))) c c' (hZ23 _ hc'₂) hcc
    (fun g hg => _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.span_subset_span_of_forall_mem (B := k) (fun z hz => hZ23 _ (hŶ₂ z hz)) (hGnT₂ g hg)) (fun g' hg' => ?_)
  have e : AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse (φ₁ cn) nn =
      AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ₂ (g' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cn' nn') * single (nn' - nn) (φ₂ cn' / φ₁ cn) := by
    rw [RingHom.map_mul, _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mapRingHom_monomialInverse, mul_assoc, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single]
    congr 2
    · abel
    · field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (hZ23 _ (hR2Z _ (hΛN' _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_monomialInverse_mem_normalizedGradedBlowup _ _ _ _ hg')))) hρ

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ThirdChartComparison
