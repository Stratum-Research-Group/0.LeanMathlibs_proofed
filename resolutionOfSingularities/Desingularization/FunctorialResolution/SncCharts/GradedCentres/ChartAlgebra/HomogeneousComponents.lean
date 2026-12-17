import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
open IsLocalRing AddMonoidAlgebra

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) :
    (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_monomialInverse (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
  refine ⟨-n, ?_⟩
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [coeff_single]
  intro x hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_pow_mem_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) {N : ℕ} {x : R}
    (hx : x ∈ Z ^ N) : (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n := by
  induction N generalizing x with
  | zero => simpa using _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n x.2
  | succ N ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have e : ((a * b : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (N + 1) =
          ((a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N) * ((b : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) := by
        rw [Subalgebra.coe_mul, pow_succ]; ring
      rw [e]
      exact Subalgebra.mul_mem _ (ih ha) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_mem_monomialChart R Z c n hb)
    · rw [Subalgebra.coe_add, add_mul]
      exact Subalgebra.add_mem _ ha hb

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.single_pow_mul_monomialInverse_pow {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) (M : ℕ) :
    (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ M = 1 := by
  rw [← mul_pow, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc, one_pow]

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.IsMonomialFraction (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) (c : K) (n : Fin r → ℤ) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) : Prop :=
  ∃ (N : ℕ) (x : R), x ∈ Z ^ N ∧ f = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.monomialFraction_shift (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z) {N : ℕ} {x : R} (hx : x ∈ Z ^ N)
    (M : ℕ) : x * (⟨_, hg⟩ : R) ^ M ∈ Z ^ (N + M) ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N = ((x * (⟨_, hg⟩ : R) ^ M : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ (N + M) := by
  refine ⟨?_, ?_⟩
  · rw [pow_add]; exact Ideal.mul_mem_mul hx (Ideal.pow_mem_pow hgZ M)
  · rw [Subalgebra.coe_mul, SubmonoidClass.coe_pow, pow_add]
    have h := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.single_pow_mul_monomialInverse_pow hc n M
    calc (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N * 1 := (mul_one _).symm
      _ = _ := by rw [← h]; ring

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.exists_of_mem_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (Z : Ideal R) {c : K} (n : Fin r → ℤ) (hc : c ≠ 0)
    (hg : (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hgZ : (⟨_, hg⟩ : R) ∈ Z) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r}
    (hf : f ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) : ∃ (N : ℕ) (x : R), x ∈ Z ^ N ∧ f = (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N := by
  change _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.IsMonomialFraction R Z c n f
  have h0 : ∀ y ∈ R, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.IsMonomialFraction R Z c n y := fun y hy => ⟨0, ⟨y, hy⟩, by simp, by simp⟩
  refine Algebra.adjoin_induction (hx := hf) (fun y hy => ?_) (fun a => h0 _ (R.algebraMap_mem a))
    (fun y z _ _ hy hz => ?_) (fun y z _ _ hy hz => ?_)
  · rcases hy with hy | ⟨x, hx, rfl⟩
    · exact h0 y hy
    · exact ⟨1, x, by simpa using hx, by simp⟩
  · obtain ⟨N, x, hx, rfl⟩ := hy
    obtain ⟨M, x', hx', rfl⟩ := hz
    have h1 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.monomialFraction_shift R Z n hc hg hgZ hx M
    have h2 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.monomialFraction_shift R Z n hc hg hgZ hx' N
    refine ⟨N + M, x * (⟨_, hg⟩ : R) ^ M + x' * (⟨_, hg⟩ : R) ^ N, Ideal.add_mem _ h1.1 (by
      rw [add_comm N M]; exact h2.1), ?_⟩
    rw [h1.2, h2.2, Subalgebra.coe_add, add_mul, add_comm M N]
  · obtain ⟨N, x, hx, rfl⟩ := hy
    obtain ⟨M, x', hx', rfl⟩ := hz
    refine ⟨N + M, x * x', by rw [pow_add]; exact Ideal.mul_mem_mul hx hx', ?_⟩
    rw [Subalgebra.coe_mul, pow_add]; ring

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {a b : Fin r → ℤ} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree f a) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree g b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree (f * g) (a + b) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous f a hf, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous g b hg]
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
  rw [single_mul_single]
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree
  rw [coeff_single]
  intro x hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneous_mul {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous f) (hg : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous g) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (f * g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneousOfDegree_mul ha hb⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.component_of_isHomogeneousOfDegree {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {a : Fin r → ℤ} (hh : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree h a) (m : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h m = h ∨ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component h m = 0 := by
  by_cases hm : m = a
  · subst hm; exact Or.inl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous h m hh).symm
  · right
    unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
    have : h.coeff m = 0 := by
      by_contra hne
      exact hm (hh (Finsupp.mem_support_iff.mpr hne))
    rw [this, single_zero]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.component_smul (a : k) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (m : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a • f) m = a • _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f m := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component
  rw [coeff_smul, Finsupp.smul_apply, smul_single]

def _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := {h | h ∈ A ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous h}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.component_mem_of_mem_span (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A))
    (m : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f m ∈ A := by
  induction hf using Submodule.span_induction with
  | mem h hh =>
    obtain ⟨hA, a, ha⟩ := hh
    rcases _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.component_of_isHomogeneousOfDegree ha m with e | e <;> rw [e]
    · exact hA
    · exact A.zero_mem
  | zero => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero]; exact A.zero_mem
  | add x y _ _ hx hy => rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add]; exact A.add_mem hx hy
  | smul a x _ hx => rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.component_smul]; exact A.smul_mem hx a

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.mul_mem_span_homogeneousElements (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {f g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A))
    (hg : g ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A)) : f * g ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A) := by
  have h := Submodule.mul_mem_mul hf hg
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨A.mul_mem hx.1 hy.1, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneous_mul hx.2 hy.2⟩

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.mem_span_homogeneousElements_of_components (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hc : ∀ m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component f m ∈ A) :
    f ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A) := by
  rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components f]
  exact Submodule.sum_mem _ (fun m _ => Submodule.subset_span ⟨hc m, m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component f m⟩)

end

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.algebraMap_mem_span_homogeneousElements (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (a : k) :
    algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) a ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A) := by
  refine Submodule.subset_span ⟨A.algebraMap_mem a, 0, ?_⟩
  have e : algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) a = single 0 (algebraMap k K a) := rfl
  rw [e]
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree
  rw [coeff_single]
  intro x hx
  exact Finset.mem_singleton.mp (Finsupp.support_single_subset hx)

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.mem_span_homogeneousElements_of_adjoin (A : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (S : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hS : Algebra.adjoin k S = A)
    (hgen : ∀ y ∈ S, y ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A)) {f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hf : f ∈ A) :
    f ∈ Submodule.span k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.homogeneousElements A) := by
  rw [← hS] at hf
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact hgen y hy
  | algebraMap a => exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.algebraMap_mem_span_homogeneousElements A a
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | mul y z _ _ hy hz => exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.mul_mem_span_homogeneousElements A hy hz

end

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGradedSubalgebra_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) (Z : Ideal R) (hZ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R Z)
    (c : K) (n : Fin r → ℤ) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) := by
  intro f hf m
  refine _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.component_mem_of_mem_span _ (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.mem_span_homogeneousElements_of_adjoin (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) _ rfl ?_ hf) m
  rintro y (hy | ⟨x, hx, rfl⟩)
  · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.mem_span_homogeneousElements_of_components _ y (fun m => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n (hR y hy m))
  · show (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ _
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_sum_components (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), Finset.sum_mul]
    refine Submodule.sum_mem _ (fun m _ => Submodule.subset_span ⟨?_, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.isHomogeneous_mul ⟨m, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ m⟩
      (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_monomialInverse c n)⟩)
    have h1 : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) m, hR x x.2 m⟩ : R) ∈ Z := hZ x hx m (hR x x.2 m)
    have h2 := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_mem_monomialChart R Z c n h1
    exact h2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.finiteType_monomialChart (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [Algebra.FiniteType k R] (Z : Ideal R) (c : K)
    (n : Fin r → ℤ) : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R Z c n) := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian Z : Z.FG)
  obtain ⟨T, hT⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k R).FG)
  rw [← Subalgebra.fg_iff_finiteType]
  refine ⟨T.image (R.val) ∪ G.image (fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro y hy
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image] at hy
    rcases hy with ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩
    · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R Z c n x.2
    · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_mem_monomialChart R Z c n (hG ▸ Submodule.subset_span hx)
  · set B := Algebra.adjoin k ((T.image (R.val) ∪ G.image (fun x : R => (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) : Finset _) :
      Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    have hRB : ∀ x : R, (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ B := by
      intro x
      have hx : x ∈ Algebra.adjoin k (T : Set R) := hT ▸ Algebra.mem_top
      have h2 : (R.val x) ∈ (Algebra.adjoin k (T : Set R)).map R.val := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
      rw [AlgHom.map_adjoin] at h2
      refine Algebra.adjoin_mono ?_ h2
      intro y hy
      rw [Finset.coe_union, Finset.coe_image]
      exact Or.inl hy
    rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart, Algebra.adjoin_le_iff]
    rintro y (hy | ⟨x, hx, rfl⟩)
    · exact hRB ⟨y, hy⟩
    · rw [← hG] at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        refine Algebra.subset_adjoin ?_
        rw [Finset.coe_union, Finset.coe_image, Finset.coe_image]
        exact Or.inr ⟨z, hz, rfl⟩
      | zero => simp
      | add a b _ _ ha hb =>
        show ((a + b : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ B
        rw [Subalgebra.coe_add, add_mul]; exact B.add_mem ha hb
      | smul a b _ hb =>
        show ((a • b : R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ B
        rw [smul_eq_mul, Subalgebra.coe_mul, mul_assoc]
        exact B.mul_mem (hRB a) hb

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
