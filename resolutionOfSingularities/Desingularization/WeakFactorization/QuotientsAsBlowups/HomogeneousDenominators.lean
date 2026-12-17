import Desingularization.WeakFactorization.QuotientsAsBlowups.BlowupChartPredicates
import Desingularization.MaximalIdealGenerators.TranscendentalPowersIndependent
import Desingularization.SemistableReduction.SeriesFamilies.PointsOfLocalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem zpow_mem_of_inv_mem {A : Subalgebra k L} {w : L} (hw : w ∈ A) (hwi : w⁻¹ ∈ A) : ∀ e : ℤ, w ^ e ∈ A := by
  intro e
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · simpa using A.pow_mem hw n
  · simpa [zpow_neg, inv_pow] using A.pow_mem hwi n

theorem exists_homogeneous_denominator (F : GradedExtension k K L) {A : Subalgebra k L} (hA : F.grading.IsInvariant A) {p : Ideal A} {x : K}
    (a b : A) (hb : b ∉ p) (hx : F.embedding x = (a : L) / b) :
    ∃ (n : ℤ) (b1 : L) (hb1 : b1 ∈ A), b1 ∈ F.homogeneousPart n ∧ (⟨b1, hb1⟩ : A) ∉ p ∧ F.embedding x * b1 ∈ A := by
  classical
  have h0 : F.embedding x ∈ F.grading.pc 0 := by
    have h := (F.mem_grading_iff 0 (F.embedding x)).2 ⟨x, by simp⟩
    exact h
  have decomp : ∀ y : A, ∃ f : (Fin 1 → ℤ) →₀ L,
      (∀ l, f l ∈ F.grading.pc l ∧ f l ∈ A) ∧ (f.sum fun _ z => z) = (y : L) := by
    intro y
    have hy : (y : L) ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A :=
      hA (show (y : L) ∈ Subalgebra.toSubmodule A from y.2)
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy
    exact ⟨f, fun l => ⟨(Submodule.mem_inf.1 (hf l)).1, (Submodule.mem_inf.1 (hf l)).2⟩, hsum⟩
  obtain ⟨f, hf, hfb⟩ := decomp b
  obtain ⟨g, hg, hga⟩ := decomp a
  have hb0 : (b : L) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
  have hxb : F.embedding x * (b : L) = a := by rw [hx]; field_simp
  obtain ⟨l0, hl0⟩ : ∃ l0, (⟨f l0, (hf l0).2⟩ : A) ∉ p := by
    by_contra hcon
    push Not at hcon
    apply hb
    have : b = ∑ l ∈ f.support, (⟨f l, (hf l).2⟩ : A) := by
      apply Subtype.ext
      rw [← hfb]
      simp [Finsupp.sum]
    rw [this]
    exact Ideal.sum_mem _ (fun l _ => hcon l)
  have hd_mem : ∀ l, F.embedding x * f l - g l ∈ F.grading.pc l := fun l =>
    Submodule.sub_mem _ (by simpa using F.grading.mul 0 l _ _ h0 (hf l).1) (hg l).1
  have e1 : ∑ l ∈ f.support ∪ g.support, f l = b := by
    rw [← hfb, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_left (fun l _ hl => by simpa using hl)).symm
  have e2 : ∑ l ∈ f.support ∪ g.support, g l = a := by
    rw [← hga, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_right (fun l _ hl => by simpa using hl)).symm
  have hsum : ∑ l ∈ f.support ∪ g.support, (F.embedding x * f l - g l) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e1, e2, hxb, sub_self]
  have hl0S : l0 ∈ f.support ∪ g.support := by
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.2 fun h => hl0 ?_)
    have : (⟨f l0, (hf l0).2⟩ : A) = 0 := Subtype.ext h
    rw [this]; exact p.zero_mem
  have hl0mem : F.embedding x * f l0 - g l0 = 0 := by
    have hind := F.grading.indep l0
    rw [Submodule.disjoint_def] at hind
    apply hind _ (hd_mem l0)
    have hsplit := Finset.add_sum_erase (f.support ∪ g.support) (fun l => F.embedding x * f l - g l) hl0S
    rw [hsum] at hsplit
    have heq : F.embedding x * f l0 - g l0 =
        -∑ l ∈ (f.support ∪ g.support).erase l0, (F.embedding x * f l - g l) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl => ?_)
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl) (hd_mem l))
  refine ⟨l0 0, f l0, (hf l0).2, ?_, hl0, ?_⟩
  · have hfun : (fun _ : Fin 1 => l0 0) = l0 := funext fun i => by rw [Subsingleton.elim i 0]
    show f l0 ∈ F.grading.pc (fun _ => l0 0)
    rw [hfun]; exact (hf l0).1
  · rw [sub_eq_zero.1 hl0mem]; exact (hg l0).2

theorem quotient_mem_spec (F : GradedExtension k K L) : QuotientMemSpec F := by
  classical
  intro A R hA hw hR
  obtain ⟨w, hwA, hw0, hwi, m, hm0, hwm⟩ := hw
  obtain ⟨p, hp, rfl⟩ := hR
  let φ : F.degreeZero A →ₐ[k] A :=
    (F.embedding.comp (F.degreeZero A).val).codRestrict A (fun c => c.2)
  have := hp
  have hq : (p.comap φ).IsPrime := inferInstance
  refine ⟨p.comap φ, hq, ?_⟩
  have ht : F.gradingElement ≠ 0 := fun h => F.transcendental (by rw [h]; exact isAlgebraic_zero)
  ext c
  show F.embedding c ∈ LogRegularModels.localizationAt A p ↔ _
  rw [SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hp,
    SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hq]
  constructor
  · rintro ⟨a, b, hb, hx⟩
    obtain ⟨n, b1, hb1, hb1n, hb1p, hxb1⟩ := exists_homogeneous_denominator F hA a b hb hx
    obtain ⟨g1, hg1⟩ := (F.mem_grading_iff n b1).1 hb1n
    obtain ⟨gw, hgw⟩ := (F.mem_grading_iff m w).1 hwm
    obtain ⟨j, hj⟩ : ∃ j, m.natAbs = j + 1 := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.2 hm0)
    have hwe : w ^ (-(n * m.sign)) ∈ A := zpow_mem_of_inv_mem hwA hwi _
    have hwe' : w ^ (-(-(n * m.sign))) ∈ A := zpow_mem_of_inv_mem hwA hwi _
    have hunit : (⟨w ^ (-(n * m.sign)), hwe⟩ : A) ∉ p := by
      intro h
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : (⟨w ^ (-(n * m.sign)), hwe⟩ : A) * ⟨w ^ (-(-(n * m.sign))), hwe'⟩ = 1 := by
        apply Subtype.ext
        have hne : w ^ (-(n * m.sign)) ≠ 0 := zpow_ne_zero _ hw0
        simp only [Subalgebra.coe_mul, OneMemClass.coe_one]
        rw [zpow_neg (w) (-(n * m.sign)), mul_inv_cancel₀ hne]
      rw [← h1]; exact p.mul_mem_right _ h
    have hexp : n * ((j + 1 : ℕ) : ℤ) + m * (-(n * m.sign)) = 0 := by
      rw [← hj]
      have := Int.mul_sign_self m
      linear_combination (-n) * this
    have hd : F.embedding (g1 ^ (j + 1) * gw ^ (-(n * m.sign))) = b1 ^ (j + 1) * w ^ (-(n * m.sign)) := by
      rw [hg1, hgw, map_mul, map_pow, map_zpow₀, mul_pow, mul_zpow,
        ← zpow_natCast (F.gradingElement ^ n), ← zpow_mul, ← zpow_mul, mul_mul_mul_comm,
        ← zpow_add₀ ht, hexp, zpow_zero, mul_one]
    have hd0A : F.embedding (g1 ^ (j + 1) * gw ^ (-(n * m.sign))) ∈ A := by
      rw [hd]; exact A.mul_mem (A.pow_mem hb1 _) hwe
    have hd0p : (⟨_, hd0A⟩ : A) ∉ p := by
      have : (⟨_, hd0A⟩ : A) = (⟨b1, hb1⟩ : A) ^ (j + 1) * ⟨_, hwe⟩ := Subtype.ext (by simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact hd)
      rw [this]; intro h
      rcases hp.mem_or_mem h with h | h
      · exact hb1p (hp.mem_of_pow_mem _ h)
      · exact hunit h
    have hd0ne : g1 ^ (j + 1) * gw ^ (-(n * m.sign)) ≠ 0 := by
      intro h; apply hd0p
      have : (⟨_, hd0A⟩ : A) = 0 := Subtype.ext (by simp only [h, map_zero, ZeroMemClass.coe_zero])
      rw [this]; exact p.zero_mem
    have hnum : F.embedding (c * (g1 ^ (j + 1) * gw ^ (-(n * m.sign)))) ∈ A := by
      rw [map_mul, hd, show F.embedding c * (b1 ^ (j + 1) * w ^ (-(n * m.sign))) =
        F.embedding c * b1 * b1 ^ j * w ^ (-(n * m.sign)) by ring]
      exact A.mul_mem (A.mul_mem hxb1 (A.pow_mem hb1 j)) hwe
    refine ⟨⟨_, hnum⟩, ⟨_, hd0A⟩, hd0p, ?_⟩
    show c = c * (g1 ^ (j + 1) * gw ^ (-(n * m.sign))) / (g1 ^ (j + 1) * gw ^ (-(n * m.sign)))
    rw [mul_div_assoc, div_self hd0ne, mul_one]
  · rintro ⟨a0, b0, hb0, rfl⟩
    refine ⟨φ a0, φ b0, hb0, ?_⟩
    show F.embedding ((a0 : K) / b0) = F.embedding a0 / F.embedding b0
    exact map_div₀ _ _ _

end Desingularization.WeakFactorization.QuotientsAsBlowups
