import Desingularization.WeakFactorization.WallDivisorRadicalEq.NonzeroDegreePart
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallDivisorRadicalEq
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem le_degreeZero_localizationAt_of_avoid {F : GradedExtension k K L} {A : Subalgebra k L}
    {q : Ideal (F.degreeZero A)} {p : Ideal A}
    (hqp : ∀ d : F.degreeZero A, d ∉ q → (⟨F.embedding d, d.2⟩ : A) ∉ p) :
    _root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) q ≤
      F.degreeZero (_root_.Desingularization.LogRegularModels.localizationAt A p) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨d, hd, rfl⟩)
  · show F.embedding x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p
    exact le_localizationAt A p (show F.embedding x ∈ A from hx)
  · show F.embedding ((d : K)⁻¹) ∈ _root_.Desingularization.LogRegularModels.localizationAt A p
    rw [map_inv₀]
    exact inv_mem_localizationAt A p ⟨F.embedding d, d.2⟩ (hqp d hd)

private theorem liftedMonomial_ne_zero (F : GradedExtension k K L) (C : ToricChart k K) (m : Fin C.dim → ℤ) :
    liftedMonomial F C m ≠ 0 := by
  unfold liftedMonomial
  refine mul_ne_zero ?_ (zpow_ne_zero _ (mu_ne_zero F))
  rw [map_ne_zero]
  unfold ToricChart.monomial
  exact Units.ne_zero _

theorem exists_pow_eq_mul {F : GradedExtension k K L} {C : ToricChart k K} {R0 : Subalgebra k K} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {Wd : Wall F Y I} (hAa : C.SpansWeightIdeals F Wd R0) (hBd : C.BoundaryMonomialAt F Wd R0) {A : Subalgebra k L}
    (hA : A ∈ Wd.charts) (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {g : K} (hg : g ∈ wallDivisorIdeal F Wd.charts Wd.boundary R0) :
    ∃ n : ℕ, ∃ s ∈ monomialSpan F C R0, F.embedding g ^ n = liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) * s := by
  classical
  unfold ToricChart.BoundaryMonomialAt at hBd
  unfold wallDivisorIdeal at hg
  obtain ⟨hgR, hgW⟩ := hg
  obtain ⟨q, hq, hRq⟩ := id hR0
  have hgL : g ∈ _root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) q := hRq ▸ hgR
  obtain ⟨c0, hc0q, hc0g⟩ := exists_mul_mem_of_mem_localizationAt hq hgL
  have hmem : ∀ d : F.degreeZero A, F.embedding (d : K) ∈ A := fun d => d.2
  have hne : ∀ d : F.degreeZero A, d ∉ q → F.embedding (d : K) ≠ 0 := by
    intro d hd h0
    rw [map_eq_zero] at h0
    exact hd (by rw [show d = 0 from Subtype.ext h0]; exact q.zero_mem)
  set β := liftedMonomial F C (_root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent C) with hβ
  have hβ0 : β ≠ 0 := liftedMonomial_ne_zero F C _
  set t : L := F.embedding ((c0 : K) * g) with ht
  have htA : t ∈ A := hc0g
  let J : Ideal A :=
    { carrier := {x | ∃ n : ℕ, (x : L) * t ^ n / β ∈ A}
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : ((x + y : A) : L) * t ^ (n + m) / β = (x : L) * t ^ n / β * t ^ m + (y : L) * t ^ m / β * t ^ n := by
          push_cast; ring
        rw [this]
        exact A.add_mem (A.mul_mem hn (A.pow_mem htA m)) (A.mul_mem hm (A.pow_mem htA n))
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro a x ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have : ((a • x : A) : L) * t ^ n / β = (a : L) * ((x : L) * t ^ n / β) := by
          rw [smul_eq_mul, Subalgebra.coe_mul]; ring
        rw [this]
        exact A.mul_mem a.2 hn }
  let S : Submonoid A :=
    { carrier := {x | ∃ d : F.degreeZero A, d ∉ q ∧ (x : L) = F.embedding d}
      one_mem' := ⟨1, fun h => hq.ne_top ((Ideal.eq_top_iff_one q).mpr h), by simp⟩
      mul_mem' := by
        rintro x y ⟨d, hd, hxd⟩ ⟨e, he, hye⟩
        exact ⟨d * e, fun h => (hq.mem_or_mem h).elim hd he, by
          rw [Subalgebra.coe_mul, hxd, hye, Subalgebra.coe_mul, map_mul]⟩ }
  have hJS : ∃ x ∈ S, x ∈ J := by
    by_contra hcon
    have hdis : Disjoint (J : Set A) S := Set.disjoint_left.mpr fun x hxJ hxS => hcon ⟨x, hxS, hxJ⟩
    obtain ⟨p, hp, hJp, hpS⟩ := Ideal.exists_le_prime_disjoint J S hdis
    have hspec : _root_.Desingularization.LogRegularModels.localizationAt A p ∈ _root_.Desingularization.LogRegularModels.spec A :=
      ⟨p, hp, rfl⟩
    have hle : R0 ≤ F.degreeZero (_root_.Desingularization.LogRegularModels.localizationAt A p) := by
      rw [hRq]
      exact le_degreeZero_localizationAt_of_avoid fun d hd hdp =>
        Set.disjoint_left.mp hpS hdp ⟨d, hd, rfl⟩
    have h1 := hgW A hA hR0 _ hspec hle
    rw [hBd A hA hR0 _ hspec hle, prod_boundary_eq_liftedMonomial] at h1
    obtain ⟨-, n, hn⟩ := h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
    rw [Subalgebra.smul_def] at hr
    obtain ⟨c', hc'p, hc'r⟩ := exists_mul_mem_of_mem_localizationAt hp r.2
    refine hc'p (hJp ⟨n, ?_⟩)
    have : (c' : L) * t ^ n / β = ((c' : L) * r) * F.embedding (c0 : K) ^ n := by
      rw [ht, map_mul, mul_pow, ← hr]
      field_simp
      ring
    rw [this]
    exact A.mul_mem hc'r (A.pow_mem (hmem c0) n)
  obtain ⟨x, ⟨d, hdq, hxd⟩, n, hxn⟩ := hJS
  refine ⟨n, F.embedding ((d : K)⁻¹ * ((c0 : K)⁻¹) ^ n) * ((x : L) * t ^ n / β), ?_, ?_⟩
  · refine monomialSpan_mul_mem (algebraMap_mem_monomialSpan ?_) (mem_monomialSpan_of_mem_chart hAa hA hR0 hxn)
    rw [hRq]
    exact Subalgebra.mul_mem _ (inv_mem_localizationAt _ q d hdq)
      (Subalgebra.pow_mem _ (inv_mem_localizationAt _ q c0 hc0q) n)
  · have hd0 := hne d hdq
    have hc0 := hne c0 hc0q
    rw [hxd, ht, map_mul, map_mul, map_pow, map_inv₀, map_inv₀, mul_pow]
    calc F.embedding g ^ n = F.embedding g ^ n * ((F.embedding (d : K))⁻¹ * F.embedding (d : K)) *
            ((F.embedding (c0 : K))⁻¹ * F.embedding (c0 : K)) ^ n * (β * β⁻¹) := by
          rw [inv_mul_cancel₀ hd0, inv_mul_cancel₀ hc0, mul_inv_cancel₀ hβ0, one_pow, mul_one, mul_one, mul_one]
      _ = _ := by ring

end Desingularization.WeakFactorization.WallDivisorRadicalEq

namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.RadicalsAndLocalization Desingularization.WeakFactorization.WallDivisorRadicalEq

universe u

theorem wall_divisor_radical : WallDivisorRadicalEq.{u} := by
  unfold WallDivisorRadicalEq
  intro k K L _ _ _ _ _ _ F Y I Wd R0 Ch hR0 hCh
  obtain ⟨-, hAa, hBd, -, hsm⟩ := hCh
  have hcov := Wd.cover
  unfold GradedExtension.IsCover at hcov
  obtain ⟨-, -, hB, hW, -, -⟩ := hcov
  apply radical_eq_of_subset
  · intro g hg
    have hsp : R0 ∈ Wd.space := hR0
    rw [hW] at hsp
    obtain ⟨A, hA, hR0A⟩ : ∃ A ∈ Wd.charts, R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A) := by
      simpa using hsp
    obtain ⟨n, s, hs, hgs⟩ := exists_pow_eq_mul hAa hBd hA hR0A hg
    have hgR : g ∈ R0 := by
      unfold wallDivisorIdeal at hg
      exact hg.1
    exact ⟨hgR, n, pow_mem_span_boundary_of_eq hs hgs⟩
  · rintro h ⟨m, hm, rfl⟩
    obtain ⟨hmc, hmw, hmpos⟩ := hm
    have hmR : Ch.monomial m ∈ R0 := monomial_mem_of_weight_zero hsm hmc hmw
    refine ⟨hmR, 1, ?_⟩
    rw [pow_one]
    apply Submodule.subset_span
    unfold wallDivisorIdeal
    refine ⟨hmR, ?_⟩
    intro A hA hR0A R' hR' hle
    unfold ToricChart.BoundaryMonomialAt at hBd
    rw [hBd A hA hR0A R' hR' hle, prod_boundary_eq_liftedMonomial]
    set b := _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent Ch with hb
    have hmb : m - b ∈ Ch.exponentCone := by
      intro j hj
      have h0 := hmc j hj
      show 0 ≤ m j - b j
      rw [hb]
      unfold _root_.Desingularization.WeakFactorization.WallDivisorRadical.Chart.boundaryExponent
      split_ifs with hjb
      · have := hmpos j hjb
        omega
      · omega
    have hlift : liftedMonomial F Ch (m - b) ∈ R' := by
      have hmem : Ch.monomial (m - b) ∈ weightIdeal F Wd.charts (Ch.weight (m - b)) R0 := by
        rw [hAa]
        exact Submodule.subset_span ⟨m - b, ⟨hmb, rfl⟩, rfl⟩
      have hR'B : R' ∈ Wd.base := by
        rw [hB]
        simp only [Set.mem_iUnion]
        exact ⟨A, hA, hR'⟩
      exact gradedPiece_mul_pow_mem Wd.cover hR'B hle hmem
    have hemb : F.embedding (Ch.monomial m) = liftedMonomial F Ch b * liftedMonomial F Ch (m - b) := by
      rw [← liftedMonomial_add, add_sub_cancel]
      unfold liftedMonomial
      rw [hmw, zpow_zero, mul_one]
    refine ⟨hle hmR, 1, ?_⟩
    rw [pow_one, hemb]
    show _ ∈ Submodule.span R' {liftedMonomial F Ch b}
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨_, hlift⟩, by rw [Subalgebra.smul_def]; exact mul_comm _ _⟩

end Desingularization.WeakFactorization
