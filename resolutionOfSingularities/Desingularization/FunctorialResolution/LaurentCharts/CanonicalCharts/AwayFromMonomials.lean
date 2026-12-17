import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.PrimeLocalMembership
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
universe u

section

open AddMonoidAlgebra

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hc : c ∈ S)
    (hz : z ∈ Submodule.span S G) : c * z ∈ Submodule.span S G := by
  have e : c * z = (⟨c, hc⟩ : S) • z := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hz

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.exists_pow_mul_mem_span_of_mem_span_awayFromMonomial {S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c : K} {n : Fin r → ℤ} (hc : c ≠ 0)
    (hπ : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ S) {G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hz : z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S c n) G) : ∃ N : ℕ, (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * z ∈ Submodule.span S G := by
  induction hz using Submodule.span_induction with
  | mem y hy => exact ⟨0, by rw [pow_zero, one_mul]; exact Submodule.subset_span hy⟩
  | zero => exact ⟨0, by rw [mul_zero]; exact Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    refine ⟨N + M, ?_⟩
    have e1 : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (N + M) * (a + b) =
        (single n c) ^ M * ((single n c) ^ N * a) + (single n c) ^ N * ((single n c) ^ M * b) := by ring
    rw [e1]
    exact Submodule.add_mem _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem (S.pow_mem hπ _) hN) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem (S.pow_mem hπ _) hM)
  | smul x a _ ha =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial hc hπ _ x.2
    refine ⟨M + N, ?_⟩
    have e1 : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ (M + N) * (x • a) =
        ((single n c) ^ M * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) * ((single n c) ^ N * a) := by
      rw [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e1]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mul_mem_span_of_mem hM hN

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.single_zero_inv_mem_awayFromMonomial (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (e : K) :
    (single 0 e⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted S e 0 := by
  have : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse e (0 : Fin r → ℤ) = (single 0 e⁻¹ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse; rw [neg_zero]
  rw [← this]
  exact Algebra.subset_adjoin (Or.inr rfl)

end

section

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_map_of_map_mem (S0 : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) (ψ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
    (hS : ∀ x ∈ S0, ψ x ∈ S) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : IsIntegral S0 x) : IsIntegral S (ψ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : S0 →+* S := (ψ.comp (algebraMap S0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))).codRestrict S (fun x => hS x x.2)
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap S (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)).comp f = ψ.comp (algebraMap S0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) := rfl
  rw [hc, ← Polynomial.hom_eval₂, hpx, map_zero]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_normalizedLaurentChart_mem_of_generators (φ : K →+* K') (O : Subalgebra k K) (l : Fin r → K) (S : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r))
    (hS : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn S)
    (hO : ∀ o ∈ O, (single 0 (φ o) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ S) (hu : ∀ D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ S)
    (ht : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (φ (l D)⁻¹) ∈ S) (hti : ∀ D, _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (φ (l D)) ∈ S) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l, AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ x ∈ S := by
  intro x hx
  have hx' : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.adjoinLaurentChart O l) x := by
    simpa [_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] using hx
  refine hS _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_map_of_map_mem _ S _ (fun y hy => ?_) hx')
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (((⟨o, ho, rfl⟩ | ⟨D, rfl⟩) | ⟨D, rfl⟩) | ⟨D, rfl⟩)
    · rw [AddMonoidAlgebra.mapRingHom_single]; exact hO o ho
    · show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (single _ 1) ∈ S
      rw [AddMonoidAlgebra.mapRingHom_single, map_one]; exact hu D
    · show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (single _ _) ∈ S
      rw [AddMonoidAlgebra.mapRingHom_single]; exact ht D
    · show AddMonoidAlgebra.mapRingHom (Fin r → ℤ) φ (single _ _) ∈ S
      rw [AddMonoidAlgebra.mapRingHom_single]; exact hti D
  | algebraMap c =>
    have : (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) c) = single 0 (algebraMap k K c) := rfl
    rw [this, AddMonoidAlgebra.mapRingHom_single]; exact hO _ (O.algebraMap_mem c)
  | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.weightTwoMonomial_inv_eq_mul_ratio (D : Fin r) {a b : K'} (ha : a ≠ 0) (hb : b ≠ 0) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D a⁻¹ = (single 0 (b / a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D b⁻¹ := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial
  rw [single_mul_single, zero_add]
  congr 1
  field_simp

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.inverseSquareMonomial_eq_mul_ratio (D : Fin r) {a b : K'} (hb : b ≠ 0) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D a = (single 0 (a / b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D b := by
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial
  rw [single_mul_single, zero_add]
  congr 1
  field_simp

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.AwayFromMonomials
