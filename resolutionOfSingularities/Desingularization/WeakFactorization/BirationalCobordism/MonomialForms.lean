import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.WeakFactorization.BirationalCobordism.HomogeneousUnitsOfNormalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies

universe u

variable {k : Type u} [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem exists_monomial_form_of_mem_closure (F : GradedExtension k K L) (Q : Subalgebra k K) (v : L) {m : L}
    (hm : m ∈ Submonoid.closure ((Q.map F.embedding : Set L) ∪ {v})) : ∃ q ∈ Q, ∃ j : ℕ, m = F.embedding q * v ^ j := by
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨q, hq, rfl⟩ := Subalgebra.mem_map.mp hx
      exact ⟨q, hq, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, Q.one_mem, 1, by simp⟩
  | one => exact ⟨1, Q.one_mem, 0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨q₁, hq₁, j₁, rfl⟩ := hx
    obtain ⟨q₂, hq₂, j₂, rfl⟩ := hy
    exact ⟨q₁ * q₂, Q.mul_mem hq₁ hq₂, j₁ + j₂, by rw [map_mul, pow_add]; ring⟩

theorem exists_sum_form_of_mem_adjoin (F : GradedExtension k K L) (Q : Subalgebra k K) (v : L) {b : L}
    (hb : b ∈ Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v})) :
    ∃ (N : ℕ) (c : Fin N → k) (q : Fin N → K) (j : Fin N → ℕ), (∀ i, q i ∈ Q) ∧
      b = ∑ i, c i • (F.embedding (q i) * v ^ j i) := by
  have hb' : b ∈ Submodule.span k (Submonoid.closure ((Q.map F.embedding : Set L) ∪ {v}) : Set L) := by
    rw [← Algebra.adjoin_eq_span]
    exact hb
  obtain ⟨N, c, g, hg⟩ := Submodule.mem_span_set'.mp hb'
  choose q hq j hj using fun i => exists_monomial_form_of_mem_closure F Q v (m := (g i : L)) (g i).2
  exact ⟨N, c, q, j, hq, by rw [← hg]; simp only [hj]⟩

private theorem exists_den_mul_mem_of_mem_localizationAt {A : Subalgebra k L} {p : Ideal A} (hp : p.IsPrime) {r : L}
    (hr : r ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ b : A, b ∉ p ∧ (b : L) * r ∈ A := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : L) ≠ 0 := by
        intro h
        apply hb
        rw [show b = 0 from Subtype.ext h]
        exact p.zero_mem
      rw [mul_inv_cancel₀ hb0]
      exact A.one_mem
  | algebraMap c => exact ⟨1, h1, by simpa using A.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨b₁, hb₁, h₁⟩ := hx
    obtain ⟨b₂, hb₂, h₂⟩ := hy
    refine ⟨b₁ * b₂, fun h => (hp.mem_or_mem h).elim hb₁ hb₂, ?_⟩
    have e : ((b₁ * b₂ : A) : L) * (x + y) = (b₂ : L) * ((b₁ : L) * x) + (b₁ : L) * ((b₂ : L) * y) := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem b₂.2 h₁) (A.mul_mem b₁.2 h₂)
  | mul x y _ _ hx hy =>
    obtain ⟨b₁, hb₁, h₁⟩ := hx
    obtain ⟨b₂, hb₂, h₂⟩ := hy
    refine ⟨b₁ * b₂, fun h => (hp.mem_or_mem h).elim hb₁ hb₂, ?_⟩
    have e : ((b₁ * b₂ : A) : L) * (x * y) = ((b₁ : L) * x) * ((b₂ : L) * y) := by
      push_cast; ring
    rw [e]
    exact A.mul_mem h₁ h₂

private theorem exists_eq_add_mul_of_mem_adjoin (F : GradedExtension k K L) (Q : Subalgebra k K) (v : L) {b : L}
    (hb : b ∈ Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v})) :
    ∃ q ∈ Q, ∃ b' ∈ Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v}), b = F.embedding q + v * b' := by
  have hQA : ∀ q ∈ Q, F.embedding q ∈ Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v}) :=
    fun q hq => Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.mpr ⟨q, hq, rfl⟩))
  have hvA : v ∈ Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v}) := Algebra.subset_adjoin (Or.inr rfl)
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨q, hq, rfl⟩ := Subalgebra.mem_map.mp hx
      exact ⟨q, hq, 0, Subalgebra.zero_mem _, by simp⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨0, Q.zero_mem, 1, Subalgebra.one_mem _, by simp⟩
  | algebraMap c => exact ⟨algebraMap k K c, Q.algebraMap_mem c, 0, Subalgebra.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨q₁, hq₁, b₁, hb₁, rfl⟩ := hx
    obtain ⟨q₂, hq₂, b₂, hb₂, rfl⟩ := hy
    exact ⟨q₁ + q₂, Q.add_mem hq₁ hq₂, b₁ + b₂, Subalgebra.add_mem _ hb₁ hb₂, by rw [map_add]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨q₁, hq₁, b₁, hb₁, rfl⟩ := hx
    obtain ⟨q₂, hq₂, b₂, hb₂, rfl⟩ := hy
    refine ⟨q₁ * q₂, Q.mul_mem hq₁ hq₂, b₁ * F.embedding q₂ + F.embedding q₁ * b₂ + v * b₁ * b₂, ?_,
      by rw [map_mul]; ring⟩
    exact Subalgebra.add_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ hb₁ (hQA q₂ hq₂))
      (Subalgebra.mul_mem _ (hQA q₁ hq₁) hb₂)) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hvA hb₁) hb₂)

private theorem eq_zero_of_map_eq_mul_of_mem_adjoin (F : GradedExtension k K L) {v : L} {σ : ℤ} (hσ : σ ≠ 0)
    (hv : v ∈ F.homogeneousPart σ) {y : K} {w : L} (hw : w ∈ Algebra.adjoin k (Set.range F.embedding ∪ {v}))
    (h : F.embedding y = v * w) : y = 0 := by
  by_contra hy
  have hinj : Function.Injective F.embedding := F.embedding.toRingHom.injective
  have hy' : F.embedding y ≠ 0 := fun h0 => hy (hinj (by rw [h0, map_zero]))
  
  have hwE : w ∈ Algebra.adjoin F.embedding.fieldRange ({v} : Set L) := by
    have hle : Algebra.adjoin k (Set.range F.embedding ∪ {v}) ≤
        (Algebra.adjoin F.embedding.fieldRange ({v} : Set L)).restrictScalars k := by
      rw [Algebra.adjoin_le_iff]
      rintro z (⟨a, rfl⟩ | hz)
      · rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
        exact Subalgebra.algebraMap_mem _ (⟨F.embedding a, AlgHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : F.embedding.fieldRange)
      · rw [Set.mem_singleton_iff] at hz
        subst hz
        rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
        exact Algebra.self_mem_adjoin_singleton _ _
    exact hle hw
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hwE
  obtain ⟨P, hP⟩ := hwE
  have hP' : Polynomial.aeval v P = w := hP
  let e0 : F.embedding.fieldRange := ⟨F.embedding y, AlgHom.mem_fieldRange.mpr ⟨y, rfl⟩⟩
  have halgv : IsAlgebraic F.embedding.fieldRange v := by
    refine ⟨Polynomial.X * P - Polynomial.C e0, ?_, ?_⟩
    · intro hQ
      have hc := congrArg (fun f => Polynomial.coeff f 0) hQ
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, zero_sub,
        Polynomial.coeff_zero, neg_eq_zero] at hc
      exact hy' (congrArg Subtype.val hc)
    · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hP']
      show v * w - F.embedding y = 0
      rw [← h]
      exact sub_self _
  unfold GradedExtension.homogeneousPart at hv
  have hv' := (F.mem_grading_iff σ v).mp hv
  unfold HasMuWeight at hv'
  obtain ⟨g, hg⟩ := hv'
  have hg0 : F.embedding g ≠ 0 := by
    intro h0
    apply hy'
    rw [h, hg, h0, zero_mul, zero_mul]
  have ht : F.gradingElement ^ σ = v * (F.embedding g)⁻¹ := by
    rw [hg, mul_comm (F.embedding g), mul_assoc, mul_inv_cancel₀ hg0, mul_one]
  have halgg : IsAlgebraic F.embedding.fieldRange (F.embedding g) :=
    isAlgebraic_algebraMap (⟨F.embedding g, AlgHom.mem_fieldRange.mpr ⟨g, rfl⟩⟩ : F.embedding.fieldRange)
  have halgt : IsAlgebraic F.embedding.fieldRange (F.gradingElement ^ σ) := by
    rw [ht]
    exact halgv.mul halgg.inv
  apply F.transcendental
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg σ
  · have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => hσ (by rw [h0]; rfl))
    rw [zpow_natCast] at halgt
    exact halgt.of_pow hn
  · have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => hσ (by rw [h0]; rfl))
    rw [zpow_neg, zpow_natCast] at halgt
    have h2 := halgt.inv
    rw [inv_inv] at h2
    exact h2.of_pow hn

theorem not_map_eq_mul_nonunit_of_degree_ne_zero (F : GradedExtension k K L) {Q : Subalgebra k K} {v : L} {σ : ℤ} (hσ : σ ≠ 0) (hv : v ∈ F.homogeneousPart σ)
    {R : Subalgebra k L} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v}))) (hvn : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R v)
    {x : K} (hx0 : x ≠ 0) {r : L} (hr : r ∈ R) (hxr : F.embedding x = v * r) : False := by
  obtain ⟨p, hp, rfl⟩ := hR
  obtain ⟨b, hbp, hbr⟩ := exists_den_mul_mem_of_mem_localizationAt hp hr
  obtain ⟨q₀, -, b', hb', hbeq⟩ := exists_eq_add_mul_of_mem_adjoin F Q v b.2
  have hsub : Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v}) ≤ Algebra.adjoin k (Set.range F.embedding ∪ {v}) := by
    apply Algebra.adjoin_mono
    rintro z (hz | hz)
    · obtain ⟨q, _, rfl⟩ := Subalgebra.mem_map.mp hz
      exact Or.inl ⟨q, rfl⟩
    · exact Or.inr hz
  have hxq : x * q₀ = 0 := by
    refine eq_zero_of_map_eq_mul_of_mem_adjoin F hσ hv (w := (b : L) * r - F.embedding x * b') ?_ ?_
    · exact Subalgebra.sub_mem _ (hsub hbr)
        (Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨x, rfl⟩)) (hsub hb'))
    · rw [map_mul, hbeq]
      linear_combination (F.embedding q₀ + v * b') * hxr
  have hq₀ : q₀ = 0 := (mul_eq_zero.mp hxq).resolve_left hx0
  rw [hq₀, map_zero, zero_add] at hbeq
  have hb0 : (b : L) ≠ 0 := by
    intro h
    apply hbp
    rw [show b = 0 from Subtype.ext h]
    exact p.zero_mem
  have hv0 : v ≠ 0 := by
    intro h
    apply hb0
    rw [hbeq, h, zero_mul]
  have hb'0 : b' ≠ 0 := by
    intro h
    apply hb0
    rw [hbeq, h, mul_zero]
  have hmemR : ∀ z ∈ Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v}),
      z ∈ _root_.Desingularization.LogRegularModels.localizationAt (Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v})) p := by
    intro z hz
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hz)
  have hbinv : (b : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt (Algebra.adjoin k ((Q.map F.embedding : Set L) ∪ {v})) p := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨b, hbp, rfl⟩)
  apply hvn
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  refine ⟨hmemR v (Algebra.subset_adjoin (Or.inr rfl)), hv0, ?_⟩
  have e : v⁻¹ = b' * (b : L)⁻¹ := by
    rw [hbeq, mul_inv, mul_left_comm, mul_inv_cancel₀ hb'0, mul_one]
  rw [e]
  exact Subalgebra.mul_mem _ (hmemR b' hb') hbinv

end

end Desingularization.WeakFactorization.BirationalCobordism
