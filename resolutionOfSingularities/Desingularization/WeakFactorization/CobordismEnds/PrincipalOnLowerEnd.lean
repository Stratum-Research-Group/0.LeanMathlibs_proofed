import Desingularization.WeakFactorization.CobordismEnds.EndPredicates
import Desingularization.WeakFactorization.CobordismEnds.PolynomialCharts
import Desingularization.WeakFactorization.QuotientsAsBlowups.NormalizedBlowupInQuotient
import Desingularization.WeakFactorization.BirationalCobordism.ChartsHaveHomogeneousUnit
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism Desingularization.WeakFactorization.QuotientsAsBlowups

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private lemma lowerEnd_rep_eq_zero (F : GradedExtension k K L) (f : ℤ →₀ K)
    (h : (f.sum fun n c => F.embedding c * F.gradingElement ^ n) = 0) : f = 0 := by
  classical
  have hT : F.gradingElement ≠ 0 := Desingularization.WeakFactorization.InvariantCharts.parameter_ne_zero F
  have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero F.grading.pc).1 F.grading.5
  let e : ℤ ↪ (Fin 1 → ℤ) := ⟨fun n _ => n, fun a b hab => congrFun hab 0⟩
  have key := hind (f.support.map e) (fun l => F.embedding (f (l 0)) * F.gradingElement ^ (l 0))
    (by
      intro l hl
      obtain ⟨n, -, rfl⟩ := Finset.mem_map.1 hl
      rw [Desingularization.WeakFactorization.InvariantCharts.component_eq_deg]
      exact (Desingularization.WeakFactorization.InvariantCharts.mem_deg_iff F _ _).2 ⟨_, rfl⟩)
    (by rw [Finset.sum_map]; exact h)
  ext n
  by_contra hn
  have h1 : F.embedding (f n) * F.gradingElement ^ n = 0 :=
    key (e n) (Finset.mem_map_of_mem e (Finsupp.mem_support_iff.2 hn))
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hn ((map_eq_zero F.embedding).1 h2)
  · exact zpow_ne_zero n hT h2

private lemma lowerEnd_rep_unique (F : GradedExtension k K L) {f g : ℤ →₀ K}
    (h : (f.sum fun n c => F.embedding c * F.gradingElement ^ n) =
      g.sum fun n c => F.embedding c * F.gradingElement ^ n) : f = g := by
  have := lowerEnd_rep_eq_zero F (f - g) (by
    rw [Finsupp.sum_sub_index (fun n a b => by rw [map_sub, sub_mul]), h, sub_self])
  exact sub_eq_zero.1 this

private lemma lowerEnd_rep_exists (F : GradedExtension k K L) {A : Subalgebra k L}
    (hA : F.grading.IsInvariant A) {a : L} (ha : a ∈ A) :
    ∃ f : ℤ →₀ K, a = (f.sum fun n c => F.embedding c * F.gradingElement ^ n) ∧
      ∀ n, F.embedding (f n) * F.gradingElement ^ n ∈ A := by
  classical
  have hmem : a ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hA ha
  refine Submodule.iSup_induction _ (motive := fun x => ∃ f : ℤ →₀ K,
    x = (f.sum fun n c => F.embedding c * F.gradingElement ^ n) ∧
      ∀ n, F.embedding (f n) * F.gradingElement ^ n ∈ A) hmem ?_ ?_ ?_
  · intro l x hx
    have hx1 : x ∈ F.homogeneousPart (l 0) := by
      rw [← Desingularization.WeakFactorization.InvariantCharts.component_eq_deg]
      exact hx.1
    have hx2 : x ∈ A := hx.2
    obtain ⟨g, rfl⟩ := (Desingularization.WeakFactorization.InvariantCharts.mem_deg_iff F _ _).1 hx1
    refine ⟨Finsupp.single (l 0) g, ?_, ?_⟩
    · rw [Finsupp.sum_single_index (by simp)]
    · intro n
      rw [Finsupp.single_apply]
      split_ifs with hn
      · subst hn
        exact hx2
      · simp
  · exact ⟨0, by simp, fun n => by simp⟩
  · rintro x y ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f + g, ?_, fun n => ?_⟩
    · rw [Finsupp.sum_add_index' (fun n => by simp) (fun n a b => by rw [map_add, add_mul])]
    · rw [Finsupp.add_apply, map_add, add_mul]
      exact A.add_mem (hf n) (hg n)

private lemma lowerEnd_exists_mul_mem {A : Subalgebra k L} {q : Ideal A} (hq : q.IsPrime) {y : L}
    (hy : y ∈ _root_.Desingularization.LogRegularModels.localizationAt A q) : ∃ b : A, b ∉ q ∧ y * b ∈ A := by
  have h1 : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : L) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact q.zero_mem)
      rw [inv_mul_cancel₀ hb0]
      exact A.one_mem
  | algebraMap r => exact ⟨1, h1, by simpa using A.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨b', hb', hyb⟩ := hy
    refine ⟨b * b', fun h => (hq.mem_or_mem h).elim hb hb', ?_⟩
    have : (x + y) * ((b * b' : A) : L) = (x * b) * b' + (y * b') * b := by
      rw [MulMemClass.coe_mul]; ring
    rw [this]
    exact A.add_mem (A.mul_mem hxb b'.2) (A.mul_mem hyb b.2)
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, hxb⟩ := hx
    obtain ⟨b', hb', hyb⟩ := hy
    refine ⟨b * b', fun h => (hq.mem_or_mem h).elim hb hb', ?_⟩
    have : (x * y) * ((b * b' : A) : L) = (x * b) * (y * b') := by
      rw [MulMemClass.coe_mul]; ring
    rw [this]
    exact A.mul_mem hxb hyb

theorem exists_spec_lift_of_quotient (F : GradedExtension k K L) {A : Subalgebra k L} (hA : F.grading.IsInvariant A)
    (hw : ∃ w ∈ A, w ≠ 0 ∧ w⁻¹ ∈ A ∧ ∃ m : ℤ, m ≠ 0 ∧ w ∈ F.homogeneousPart m)
    {P : Subalgebra k K} (hP : P ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) : ∃ R ∈ _root_.Desingularization.LogRegularModels.spec A, F.degreeZero R = P := by
  classical
  have hT : F.gradingElement ≠ 0 := Desingularization.WeakFactorization.InvariantCharts.parameter_ne_zero F
  obtain ⟨p, hp, rfl⟩ := hP
  obtain ⟨w, hwA, hw0, hwinv, m, hm0, hwm⟩ := hw
  obtain ⟨c0, hwc⟩ := (Desingularization.WeakFactorization.InvariantCharts.mem_deg_iff F m w).1 hwm
  have hc0 : c0 ≠ 0 := by
    rintro rfl
    exact hw0 (by rw [hwc, map_zero, zero_mul])
  obtain ⟨w', c, M, hw'A, hw'invA, hM, hc, hw'⟩ : ∃ (w' : L) (c : K) (M : ℕ), w' ∈ A ∧ w'⁻¹ ∈ A ∧ 0 < M ∧
      c ≠ 0 ∧ w' = F.embedding c * F.gradingElement ^ (M : ℤ) := by
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · refine ⟨w⁻¹, c0⁻¹, (-m).toNat, hwinv, by simpa using hwA, by omega, inv_ne_zero hc0, ?_⟩
      rw [Int.toNat_of_nonneg (by omega), hwc, mul_inv, map_inv₀, zpow_neg]
    · refine ⟨w, c0, m.toNat, hwA, hwinv, by omega, hc0, ?_⟩
      rw [Int.toNat_of_nonneg hpos.le]
      exact hwc
  have hw'0 : w' ≠ 0 := by
    rw [hw']
    exact mul_ne_zero ((map_ne_zero F.embedding).2 hc) (zpow_ne_zero _ hT)
  have hzpow : ∀ z : ℤ, w' ^ z ∈ A := by
    intro z
    cases z with
    | ofNat j =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact A.pow_mem hw'A j
    | negSucc j =>
      rw [zpow_negSucc, ← inv_pow]
      exact A.pow_mem hw'invA _
  let S : Submonoid A :=
    { carrier := {a | ∃ s : F.degreeZero A, s ∉ p ∧ (a : L) = F.embedding s}
      mul_mem' := by
        rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
        exact ⟨s * t, fun h => (hp.mem_or_mem h).elim hs ht, by simp [ha, hb]⟩
      one_mem' := ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h), by simp⟩ }
  let G : Set A := {a | ∃ s : F.degreeZero A, s ∈ p ∧ (a : L) = F.embedding s}
  have hQ : ∀ a ∈ Ideal.span G, ∀ (b : A) (f : ℤ →₀ K),
      ((a * b : A) : L) = (f.sum fun n c => F.embedding c * F.gradingElement ^ n) →
      ∃ s ∈ p, ((s : F.degreeZero A) : K) = f 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, hsp, hxs⟩ := hx
      intro b f hf
      obtain ⟨g, hg, hgA⟩ := lowerEnd_rep_exists F hA b.2
      have h0 : F.embedding (g 0) ∈ A := by simpa using hgA 0
      have hfs : f = (s : K) • g := by
        apply lowerEnd_rep_unique F
        rw [← hf, Finsupp.sum_smul_index (fun n => by simp), MulMemClass.coe_mul, hxs, hg,
          Finsupp.mul_sum]
        refine Finsupp.sum_congr fun n _ => ?_
        rw [map_mul, mul_assoc]
      refine ⟨s * (⟨g 0, h0⟩ : F.degreeZero A), p.mul_mem_right _ hsp, ?_⟩
      rw [hfs]
      simp
    | zero =>
      intro b f hf
      have hf0 : f = 0 := lowerEnd_rep_eq_zero F f (by rw [← hf]; simp)
      exact ⟨0, p.zero_mem, by simp [hf0]⟩
    | add x y _ _ hx hy =>
      intro b f hf
      obtain ⟨fx, hfx, -⟩ := lowerEnd_rep_exists F hA (x * b).2
      obtain ⟨fy, hfy, -⟩ := lowerEnd_rep_exists F hA (y * b).2
      obtain ⟨sx, hsx, hsx'⟩ := hx b fx hfx
      obtain ⟨sy, hsy, hsy'⟩ := hy b fy hfy
      have hf' : f = fx + fy := by
        apply lowerEnd_rep_unique F
        rw [← hf, Finsupp.sum_add_index' (fun n => by simp) (fun n c d => by rw [map_add, add_mul]),
          ← hfx, ← hfy, add_mul, AddMemClass.coe_add]
      refine ⟨sx + sy, p.add_mem hsx hsy, ?_⟩
      rw [hf', Finsupp.add_apply, ← hsx', ← hsy']
      rfl
    | smul c x _ hx =>
      intro b f hf
      exact hx (c * b) f (by rw [← hf, smul_eq_mul]; congr 1; ring)
  have hdisj : Disjoint ((Ideal.span G : Ideal A) : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    intro a haJ haS
    obtain ⟨s, hs, ha⟩ := haS
    obtain ⟨s', hs', hss'⟩ := hQ a haJ 1 (Finsupp.single 0 (s : K))
      (by rw [mul_one, ha, Finsupp.sum_single_index (by simp)]; simp)
    apply hs
    have : s' = s := Subtype.ext (by rw [hss']; simp)
    rwa [← this]
  obtain ⟨q, hq, hJq, hqS⟩ := Ideal.exists_le_prime_disjoint (Ideal.span G) S hdisj
  refine ⟨_, ⟨q, hq, rfl⟩, ?_⟩
  apply le_antisymm
  · intro x hx
    have hx' : F.embedding x ∈ _root_.Desingularization.LogRegularModels.localizationAt A q := hx
    obtain ⟨b, hbq, hxb⟩ := lowerEnd_exists_mul_mem hq hx'
    obtain ⟨fb, hfb, hfbA⟩ := lowerEnd_rep_exists F hA b.2
    obtain ⟨fa, hfa, hfaA⟩ := lowerEnd_rep_exists F hA hxb
    have hfa_eq : fa = x • fb := by
      apply lowerEnd_rep_unique F
      rw [← hfa, hfb, Finsupp.sum_smul_index (fun n => by simp), Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ => ?_
      rw [map_mul, mul_assoc]
    obtain ⟨n, hn⟩ : ∃ n, (⟨F.embedding (fb n) * F.gradingElement ^ n, hfbA n⟩ : A) ∉ q := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      apply hbq
      have hbsum : b = ∑ n ∈ fb.support, (⟨F.embedding (fb n) * F.gradingElement ^ n, hfbA n⟩ : A) := by
        apply Subtype.ext
        rw [hfb]
        simp [Finsupp.sum]
      rw [hbsum]
      exact q.sum_mem fun n _ => hall n
    have hβ : fb n ≠ 0 := by
      intro h0
      apply hn
      have : (⟨F.embedding (fb n) * F.gradingElement ^ n, hfbA n⟩ : A) = 0 := Subtype.ext (by simp [h0])
      rw [this]
      exact q.zero_mem
    have hTT : (F.gradingElement ^ n) ^ M * (F.gradingElement ^ (M : ℤ)) ^ (-n) = 1 := by
      rw [← zpow_natCast (F.gradingElement ^ n) M, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hT,
        show n * (M : ℤ) + (M : ℤ) * -n = 0 by ring, zpow_zero]
    have hu : F.embedding (fb n ^ M * c ^ (-n)) =
        (F.embedding (fb n) * F.gradingElement ^ n) ^ M * w' ^ (-n) := by
      rw [hw', mul_pow, mul_zpow, map_mul, map_pow, map_zpow₀]
      calc _ = F.embedding (fb n) ^ M * F.embedding c ^ (-n) *
            ((F.gradingElement ^ n) ^ M * (F.gradingElement ^ (M : ℤ)) ^ (-n)) := by rw [hTT, mul_one]
        _ = _ := by ring
    have hs₀A : F.embedding (fb n ^ M * c ^ (-n)) ∈ A := by
      rw [hu]
      exact A.mul_mem (A.pow_mem (hfbA n) M) (hzpow _)
    have hs₀p : (⟨fb n ^ M * c ^ (-n), hs₀A⟩ : F.degreeZero A) ∉ p := by
      intro hsp
      have hG : (⟨F.embedding (fb n ^ M * c ^ (-n)), hs₀A⟩ : A) ∈ q :=
        hJq (Ideal.subset_span ⟨⟨fb n ^ M * c ^ (-n), hs₀A⟩, hsp, rfl⟩)
      have hsplit : (⟨F.embedding (fb n ^ M * c ^ (-n)), hs₀A⟩ : A) =
          (⟨F.embedding (fb n) * F.gradingElement ^ n, hfbA n⟩ : A) ^ M * ⟨w' ^ (-n), hzpow _⟩ :=
        Subtype.ext (by rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow]; exact hu)
      rw [hsplit] at hG
      rcases hq.mem_or_mem hG with h1 | h1
      · exact hn (hq.mem_of_pow_mem _ h1)
      · apply hq.ne_top
        rw [Ideal.eq_top_iff_one]
        have hone : (1 : A) = ⟨w' ^ (-n), hzpow _⟩ * ⟨w' ^ n, hzpow _⟩ :=
          Subtype.ext (by
            rw [MulMemClass.coe_mul]
            show (1 : L) = w' ^ (-n) * w' ^ n
            rw [← zpow_add₀ hw'0, neg_add_cancel, zpow_zero])
        rw [hone]
        exact q.mul_mem_right _ h1
    have hxbn : F.embedding x * (F.embedding (fb n) * F.gradingElement ^ n) ∈ A := by
      have := hfaA n
      rw [hfa_eq, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc] at this
      exact this
    have hxs : F.embedding (x * (fb n ^ M * c ^ (-n))) ∈ A := by
      have : F.embedding (x * (fb n ^ M * c ^ (-n))) =
          (F.embedding x * (F.embedding (fb n) * F.gradingElement ^ n)) *
            ((F.embedding (fb n) * F.gradingElement ^ n) ^ (M - 1) * w' ^ (-n)) := by
        rw [map_mul, hu]
        conv_lhs => rw [← Nat.sub_add_cancel hM]
        ring
      rw [this]
      exact A.mul_mem hxbn (A.mul_mem (A.pow_mem (hfbA n) _) (hzpow _))
    have hs₀0 : fb n ^ M * c ^ (-n) ≠ 0 := mul_ne_zero (pow_ne_zero _ hβ) (zpow_ne_zero _ hc)
    have hxeq : x = (x * (fb n ^ M * c ^ (-n))) * (fb n ^ M * c ^ (-n))⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hs₀0, mul_one]
    rw [hxeq]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Subalgebra.mul_mem _
      (Algebra.subset_adjoin (Or.inl (show x * (fb n ^ M * c ^ (-n)) ∈ F.degreeZero A from hxs)))
      (Algebra.subset_adjoin (Or.inr ⟨⟨fb n ^ M * c ^ (-n), hs₀A⟩, hs₀p, rfl⟩))
  · unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨b, hb, rfl⟩)
    · show F.embedding y ∈ Algebra.adjoin k _
      exact Algebra.subset_adjoin (Or.inl hy)
    · show F.embedding (b : K)⁻¹ ∈ Algebra.adjoin k _
      rw [map_inv₀]
      have hbA : F.embedding (b : K) ∈ A := b.2
      have hbq : (⟨F.embedding b, hbA⟩ : A) ∉ q := fun h => Set.disjoint_left.1 hqS h ⟨b, hb, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨⟨F.embedding b, hbA⟩, hbq, rfl⟩)

theorem dominates_quotient_of_liesOver (F : GradedExtension k K L) {R : Subalgebra k L} {RY : Subalgebra k K} (ho : LiesOver F.embedding R RY) :
    _root_.Desingularization.LogRegularModels.Dominates (F.degreeZero R) RY := by
  obtain ⟨hle, hnu⟩ := ho
  have hmem : ∀ x : K, F.embedding x ∈ Subalgebra.map F.embedding RY ↔ x ∈ RY := by
    intro x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : y = x := (F.embedding : K →+* L).injective hxy
      exact this ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  refine ⟨fun x hx => hle ((hmem x).2 hx), ?_⟩
  rintro x ⟨hx, hxu⟩
  have hxu' : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn (Subalgebra.map F.embedding RY) (F.embedding x) := by
    rintro ⟨-, hne, hinv⟩
    refine hxu ⟨hx, fun h => hne (by simp [h]), ?_⟩
    rw [← map_inv₀] at hinv
    exact (hmem _).1 hinv
  obtain ⟨h1a, h1b⟩ := hnu ⟨(hmem x).2 hx, hxu'⟩
  refine ⟨h1a, ?_⟩
  rintro ⟨-, hne, hinv⟩
  refine h1b ⟨h1a, fun h => hne ((map_eq_zero F.embedding).1 h), ?_⟩
  have : F.embedding x⁻¹ ∈ R := hinv
  rwa [map_inv₀] at this

theorem span_eq_span_singleton_of_div_mem {R : Subalgebra k K} {S : Set K} {t : K} (ht : t ∈ S) (ht0 : t ≠ 0)
    (hS : ∀ f ∈ S, f / t ∈ R) : _root_.Desingularization.LogRegularModels.spanIn R S = _root_.Desingularization.LogRegularModels.spanIn R {t} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro f hf
    have hft : f = (⟨f / t, hS f hf⟩ : R) • t := by
      show f = f / t * t
      field_simp
    rw [hft]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.span_mono (Set.singleton_subset_iff.mpr ht)

end

theorem idealPrincipalOnLowerEnd_of_zeroWeightLiesOverIdealChart (k : Type u) [Field k] (hC : Desingularization.WeakFactorization.CobordismEnds.ZeroWeightLiesOverIdealChart k) : Desingularization.WeakFactorization.CobordismEnds.IdealPrincipalOnLowerEnd k := by
  unfold ZeroWeightLiesOverIdealChart at hC
  unfold IdealPrincipalOnLowerEnd
  intro K L _ _ _ _ F Y I a₀ b₀ J0 Jinf D hcond _hne hbasic d e hd he charts hcharts hq hw P hP
  rw [hw] at hP
  simp only [Set.mem_iUnion] at hP
  obtain ⟨A, hA, hPA⟩ := hP
  have hAfam := hcharts hA
  have hunit := chartsHaveHomogeneousUnit F Y I a₀ b₀ J0 Jinf D hcond 0 (by omega) d e hd
    (by rw [he]; push_cast; ring) A hAfam
  obtain ⟨V, hV, hVY, h, hh, hAeq⟩ := hAfam
  have hinv : F.grading.IsInvariant A := by
    rw [hAeq]
    exact (hbasic hcond V hV hVY d e hd h hh).2.1
  obtain ⟨R, hR, hRP⟩ := exists_spec_lift_of_quotient F hinv hunit hPA
  have hRq : R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (1 / 2) := by
    rw [hq]
    exact Set.mem_biUnion hA hR
  unfold quotientAtWeight weightSliceSpace at hRq
  obtain ⟨hRbl, a₁, ha₁, -, -, h1, -⟩ := hRq
  have ha₁0 : a₁ = 0 := by
    by_contra hne
    have : (1 : ℕ) ≤ a₁ := Nat.one_le_iff_ne_zero.mpr hne
    have h1a : (1 : ℚ) ≤ a₁ := by exact_mod_cast this
    linarith
  subst ha₁0
  obtain ⟨RY, hRY, hlo, t, ht, ht0, -, hdiv⟩ := hC F Y I a₀ b₀ J0 Jinf D hcond hbasic R hRbl ha₁
  have hdomP : _root_.Desingularization.LogRegularModels.Dominates P RY :=
    hRP ▸ dominates_quotient_of_liesOver F hlo
  have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra P := by
    obtain ⟨p, hp, rfl⟩ := hPA
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp
  obtain ⟨O, hOval, hOP⟩ :=
    Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hloc
  unfold IsPrincipalAt _root_.Desingularization.LogRegularModels.pullback
  refine ⟨t, span_eq_span_singleton_of_div_mem ⟨RY, hRY, hdomP, ht⟩ ht0 ?_⟩
  rintro f ⟨R', hR'Y, hdom, hf⟩
  have hsame : R' = RY :=
    hcond.1.2 R' hR'Y RY hRY O hOval ⟨hdom.1.trans hOP.1, hdom.2.trans hOP.2⟩
      ⟨hdomP.1.trans hOP.1, hdomP.2.trans hOP.2⟩
  subst hsame
  rw [← hRP]
  show F.embedding (f / t) ∈ R
  rw [map_div₀]
  exact hdiv f hf

end Desingularization.WeakFactorization.CobordismEnds
