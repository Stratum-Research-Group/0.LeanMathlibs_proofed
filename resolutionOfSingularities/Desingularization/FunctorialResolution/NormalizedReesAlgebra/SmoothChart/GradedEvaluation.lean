import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts.SmoothCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.GradedEvaluation
universe u

section

open Pointwise

section
variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {R' : Type*} [CommRing R']
  (φ : Q.bigradedAlgebra →+* R')

open scoped Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval (j : ℕ) (x : K) : R' := if h : x ∈ Q.piece (0, j) then φ (Q.generator h) else 0

variable {Q φ}

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem {j : ℕ} {x : K} (hx : x ∈ Q.piece (0, j)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j x = φ (Q.generator hx) := dif_pos hx

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_add {j : ℕ} {x y : K} (hx : x ∈ Q.piece (0, j)) (hy : y ∈ Q.piece (0, j)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (x + y) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j x + _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j y := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem (add_mem hx hy), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hx, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hy, ← map_add]
  congr 1
  apply Subtype.ext
  simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.single_add]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_mul {j l : ℕ} {x y : K} (hx : x ∈ Q.piece (0, j)) (hy : y ∈ Q.piece (0, l)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ (j + l) (x * y) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j x * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ l y := by
  have hxy : x * y ∈ Q.piece (0, j + l) := by
    have := Q.mul_mem_piece (0, j) (0, l) _ _ hx hy
    exact this
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hxy, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hx, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hy, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, AddMonoidAlgebra.single_mul_single]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_algebraMap_mul {j : ℕ} (t : A) {x : K} (hx : x ∈ Q.piece (0, j)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (algebraMap A K t * x) = φ (algebraMap A Q.bigradedAlgebra t) * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j x := by
  have htx : algebraMap A K t * x ∈ Q.piece (0, j) := by
    have := (Q.piece (0, j)).smul_mem t hx
    rwa [Algebra.smul_def] at this
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem htx, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem hx, ← map_mul]
  congr 1
  apply Subtype.ext
  simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_zero (j : ℕ) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (0 : K) = 0 := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem (zero_mem _)]
  have : Q.generator (zero_mem (Q.piece (0, j))) = 0 := Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial])
  rw [this, map_zero]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_pow {x : K} (hx : x ∈ Q.piece (0, 1)) : ∀ m : ℕ, 1 ≤ m → x ^ m ∈ Q.piece (0, m) ∧
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ m (x ^ m) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 x ^ m
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using hx
  | m + 2, _ => by
    have ih := gradedEval_pow hx (m + 1) (by omega)
    refine ⟨?_, ?_⟩
    · have := Q.mul_mem_piece (0, m + 1) (0, 1) _ _ ih.1 hx
      have e : ((0, m + 2) : ℕ × ℕ) = (0, m + 1) + (0, 1) := by simp
      rw [pow_succ, e]; exact this
    · rw [pow_succ, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_mul ih.1 hx, ih.2, ← pow_succ]

variable (P : Ideal R') [hP : P.IsPrime]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_gradedEval_not_mem_of_mem_span {j : ℕ} {S : Set K} {w x : K} (hw : ∀ y ∈ Submodule.span A S, w * y ∈ Q.piece (0, j))
    (hx : x ∈ Submodule.span A S) (hne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * x) ∉ P) : ∃ y ∈ S, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * y) ∉ P := by
  revert hne
  refine Submodule.span_induction (p := fun z _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * z) ∉ P → ∃ y ∈ S, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * y) ∉ P)
    ?_ ?_ ?_ ?_ hx
  · intro z hz h; exact ⟨z, hz, h⟩
  · intro h; exact absurd (by rw [mul_zero, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_zero]; exact P.zero_mem) h
  · intro y z hy hz ihy ihz h
    rw [mul_add, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_add (hw y hy) (hw z hz)] at h
    by_cases h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * y) ∈ P
    · exact ihz (fun h2 => h (P.add_mem h1 h2))
    · exact ihy h1
  · intro t z hz ih h
    rw [Algebra.smul_def, mul_left_comm, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_algebraMap_mul t (hw z hz)] at h
    exact ih (fun h2 => h (P.mul_mem_left _ h2))

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_mul_gradedEval_not_mem_of_mem_mul {j : ℕ} {M₁ M₂ : Submodule A K} {w x : K} (hw : ∀ y ∈ M₁ * M₂, w * y ∈ Q.piece (0, j))
    (hx : x ∈ M₁ * M₂) (hne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * x) ∉ P) :
    ∃ a ∈ M₁, ∃ b ∈ M₂, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * (a * b)) ∉ P := by
  revert hne
  refine Submodule.mul_induction_on' (C := fun z _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * z) ∉ P →
    ∃ a ∈ M₁, ∃ b ∈ M₂, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * (a * b)) ∉ P) ?_ ?_ hx
  · intro a ha b hb h; exact ⟨a, ha, b, hb, h⟩
  · intro y hy z hz ihy ihz h
    rw [mul_add, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_add (hw y hy) (hw z hz)] at h
    by_cases h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ j (w * y) ∈ P
    · exact ihz (fun h2 => h (P.add_mem h1 h2))
    · exact ihy h1

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_prod_eq_of_mem_set_pow (I : Ideal A) : ∀ (m : ℕ) (p : A), p ∈ (I : Set A) ^ m →
    ∃ l : Fin m → A, (∀ i, l i ∈ I) ∧ p = ∏ i, l i
  | 0, p, hp => by
    rw [pow_zero, Set.mem_one] at hp
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hp]⟩
  | m + 1, p, hp => by
    rw [pow_succ, Set.mem_mul] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := hp
    obtain ⟨l, hl, rfl⟩ := exists_prod_eq_of_mem_set_pow I m x hx
    refine ⟨Fin.snoc l y, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hy
      · simpa using hl i
    · rw [Fin.prod_univ_castSucc]; simp

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_pow_gradedEval_not_mem (I : Ideal A) (m : ℕ) (hm : 1 ≤ m) (w : K)
    (hc : ∀ y ∈ I ^ m, algebraMap A K y * w ∈ Q.piece (0, 1)) {x : A} (hx : x ∈ I ^ m)
    (hne : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K x * w) ∉ P) : ∃ y ∈ I, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K (y ^ m) * w) ∉ P := by
  classical
  have step1 : ∃ p ∈ (I : Set A) ^ m, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K p * w) ∉ P := by
    have hx' : x ∈ Submodule.span A ((I : Set A) ^ m) := by
      rw [← Submodule.pow_eq_span_pow_set]; exact hx
    revert hne
    refine Submodule.span_induction (p := fun z _ => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K z * w) ∉ P →
      ∃ p ∈ (I : Set A) ^ m, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K p * w) ∉ P) ?_ ?_ ?_ ?_ hx'
    · intro z hz h; exact ⟨z, hz, h⟩
    · intro h; exact absurd (by rw [map_zero, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_zero]; exact P.zero_mem) h
    · intro y z hy hz ihy ihz h
      have hy' : y ∈ I ^ m := by rw [Submodule.pow_eq_span_pow_set]; exact hy
      have hz' : z ∈ I ^ m := by rw [Submodule.pow_eq_span_pow_set]; exact hz
      rw [map_add, add_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_add (hc y hy') (hc z hz')] at h
      by_cases h1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K y * w) ∈ P
      · exact ihz (fun h2 => h (P.add_mem h1 h2))
      · exact ihy h1
    · intro t z hz ih h
      have hz' : z ∈ I ^ m := by rw [Submodule.pow_eq_span_pow_set]; exact hz
      rw [smul_eq_mul, map_mul, mul_assoc, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_algebraMap_mul t (hc z hz')] at h
      exact ih (fun h2 => h (P.mul_mem_left _ h2))
  obtain ⟨p, hp, hpP⟩ := step1
  obtain ⟨l, hl, rfl⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_prod_eq_of_mem_set_pow I m p hp
  have hmem : ∀ i, algebraMap A K (l i ^ m) * w ∈ Q.piece (0, 1) :=
    fun i => hc _ (Ideal.pow_mem_pow (hl i) m)
  have hmem0 : algebraMap A K (∏ i, l i) * w ∈ Q.piece (0, 1) := by
    apply hc; rw [Submodule.pow_eq_span_pow_set]; exact Submodule.subset_span hp
  have hprod : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K (∏ i, l i) * w) ^ m = ∏ i, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K (l i ^ m) * w) := by
    rw [← (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_pow (φ := φ) hmem0 m hm).2]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_pow (φ := φ) hmem0 m hm).1]
    simp_rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval_of_mem (hmem _)]
    rw [← map_prod]
    congr 1
    apply Subtype.ext
    simp only [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial, SubmonoidClass.coe_finsetProd, AddMonoidAlgebra.prod_single, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    · ext <;> simp
    · rw [map_prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Finset.prod_pow]
      simp [map_pow]
  by_contra hall
  push Not at hall
  have : ∏ i, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.gradedEval Q φ 1 (algebraMap A K (l i ^ m) * w) ∈ P :=
    Ideal.IsPrime.prod_mem_iff.2 ⟨⟨0, hm⟩, Finset.mem_univ _, hall _ (hl _)⟩
  rw [← hprod] at this
  exact hpP (hP.mem_of_pow_mem _ this)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.GradedEvaluation
