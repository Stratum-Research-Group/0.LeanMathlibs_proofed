import Desingularization.WeakFactorization.WallCharts.CenterLocalization
import Desingularization.WeakFactorization.ChamberResolution.WeightsAndInvertedCones
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable (F : GradedExtension k K L) (Ch : ToricChart k K)

noncomputable def gradedMonomial (m : Fin Ch.dim → ℤ) : L := F.embedding (Ch.monomial m) * F.gradingElement ^ Ch.weight m

theorem parameter_ne_zero : F.gradingElement ≠ 0 := by
  intro h
  have ht := F.3
  rw [h] at ht
  exact ht isAlgebraic_zero

theorem embedding_injective : Function.Injective F.embedding := by
  exact F.embedding.toRingHom.injective

private theorem monomial_add_aux (a b : Fin Ch.dim → ℤ) : Ch.monomial (a + b) = Ch.monomial a * Ch.monomial b := by
  simp only [ToricChart.monomial, ofAdd_add, map_mul, Units.val_mul]

private theorem weight_add_aux (a b : Fin Ch.dim → ℤ) : Ch.weight (a + b) = Ch.weight a + Ch.weight b := by
  simp only [ToricChart.weight, map_add]

private theorem monomial_neg_aux (a : Fin Ch.dim → ℤ) : Ch.monomial (-a) = (Ch.monomial a)⁻¹ := by
  simp only [ToricChart.monomial, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]

private theorem weight_neg_aux (a : Fin Ch.dim → ℤ) : Ch.weight (-a) = -Ch.weight a := by
  simp only [ToricChart.weight, map_neg]

private theorem monomial_ne_zero_aux (a : Fin Ch.dim → ℤ) : Ch.monomial a ≠ 0 := by
  simp only [ToricChart.monomial]
  exact Units.ne_zero _

theorem gradedMonomial_add (a b : Fin Ch.dim → ℤ) : gradedMonomial F Ch (a + b) = gradedMonomial F Ch a * gradedMonomial F Ch b := by
  have h0 := parameter_ne_zero F
  simp only [gradedMonomial, monomial_add_aux, weight_add_aux, map_mul, zpow_add₀ h0]
  ring

theorem gradedMonomial_ne_zero (a : Fin Ch.dim → ℤ) : gradedMonomial F Ch a ≠ 0 := by
  exact mul_ne_zero ((map_ne_zero F.embedding).2 (monomial_ne_zero_aux Ch a)) (zpow_ne_zero _ (parameter_ne_zero F))

theorem gradedMonomial_neg (a : Fin Ch.dim → ℤ) : gradedMonomial F Ch (-a) = (gradedMonomial F Ch a)⁻¹ := by
  simp only [gradedMonomial, monomial_neg_aux, weight_neg_aux, map_inv₀, zpow_neg, mul_inv]

theorem gradedMonomial_of_weight_eq_zero {a : Fin Ch.dim → ℤ} (h : Ch.weight a = 0) : gradedMonomial F Ch a = F.embedding (Ch.monomial a) := by
  simp only [gradedMonomial, h, zpow_zero, mul_one]

theorem hasWeight_gradedMonomial (a : Fin Ch.dim → ℤ) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (Ch.weight a) (gradedMonomial F Ch a) := by
  exact ⟨Ch.monomial a, rfl⟩

end

section
variable (F : GradedExtension k K L)

theorem coeff_eq_zero_of_sum_eq_zero (s : Finset ℤ) (γ : ℤ → K) (h : ∑ e ∈ s, F.embedding (γ e) * F.gradingElement ^ e = 0) :
    ∀ e ∈ s, γ e = 0 := by
  classical
  let c : ℤ → F.embedding.fieldRange := fun e => ⟨F.embedding (γ e), AlgHom.mem_fieldRange.2 ⟨γ e, rfl⟩⟩
  let N : ℤ := ∑ e ∈ s, |e|
  have hN : ∀ e ∈ s, 0 ≤ e + N := by
    intro e he
    have h1 : |e| ≤ N := Finset.single_le_sum (f := fun e : ℤ => |e|) (fun i _ => abs_nonneg i) he
    have h2 := neg_abs_le e
    linarith
  let p : Polynomial F.embedding.fieldRange := ∑ e ∈ s, Polynomial.C (c e) * Polynomial.X ^ (e + N).toNat
  have hp : Polynomial.aeval F.gradingElement p = 0 := by
    have h0 := parameter_ne_zero F
    simp only [p, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    calc _ = ∑ e ∈ s, (F.embedding (γ e) * F.gradingElement ^ e) * F.gradingElement ^ N := by
          refine Finset.sum_congr rfl fun e he => ?_
          rw [← zpow_natCast, Int.toNat_of_nonneg (hN e he), zpow_add₀ h0, mul_assoc]
          rfl
      _ = 0 := by rw [← Finset.sum_mul, h, zero_mul]
  have hp0 : p = 0 := by
    by_contra hne
    exact F.3 ⟨p, hne, hp⟩
  intro e he
  have hcoeff : p.coeff (e + N).toNat = c e := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single e]
    · simp
    · intro b hb hbe
      rw [if_neg]
      intro hEq
      apply hbe
      have := hN b hb
      have := hN e he
      omega
    · intro h'
      exact absurd he h'
  rw [hp0, Polynomial.coeff_zero] at hcoeff
  have hv : F.embedding (γ e) = 0 := congrArg Subtype.val hcoeff.symm
  exact (map_eq_zero F.embedding).1 hv

def HasTermsIn (R0 : Subalgebra k K) (M : ℤ → Submodule R0 K) (y : L) : Prop :=
  ∃ s : Finset ℤ, ∃ β : ℤ → K, (∀ d, β d ∈ M d) ∧ (∀ d, d ∉ s → β d = 0) ∧ y = ∑ d ∈ s, F.embedding (β d) * F.gradingElement ^ d

variable {F} {R0 : Subalgebra k K} {M : ℤ → Submodule R0 K}

theorem sum_degree_eq_of_subset {s t : Finset ℤ} (hst : s ⊆ t) {β : ℤ → K} (hβ : ∀ d, d ∉ s → β d = 0) :
    ∑ d ∈ s, F.embedding (β d) * F.gradingElement ^ d = ∑ d ∈ t, F.embedding (β d) * F.gradingElement ^ d := by
  refine Finset.sum_subset hst fun d _ hd => ?_
  rw [hβ d hd, map_zero, zero_mul]

theorem hasTermsIn_zero : HasTermsIn F R0 M 0 := by
  exact ⟨∅, 0, fun d => Submodule.zero_mem _, fun _ _ => rfl, by simp⟩

theorem hasTermsIn_add {y y' : L} (hy : HasTermsIn F R0 M y) (hy' : HasTermsIn F R0 M y') : HasTermsIn F R0 M (y + y') := by
  obtain ⟨s, β, hβM, hβs, rfl⟩ := hy
  obtain ⟨s', β', hβM', hβs', rfl⟩ := hy'
  refine ⟨s ∪ s', β + β', fun d => (M d).add_mem (hβM d) (hβM' d), fun d hd => ?_, ?_⟩
  · simp only [Finset.mem_union, not_or] at hd
    simp [hβs d hd.1, hβs' d hd.2]
  · rw [sum_degree_eq_of_subset Finset.subset_union_left hβs,
      sum_degree_eq_of_subset Finset.subset_union_right hβs', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Pi.add_apply, map_add, add_mul]

theorem hasTermsIn_smul (c : k) {y : L} (hy : HasTermsIn F R0 M y) : HasTermsIn F R0 M (c • y) := by
  obtain ⟨s, β, hβM, hβs, rfl⟩ := hy
  refine ⟨s, fun d => c • β d, fun d => Submodule.smul_of_tower_mem _ c (hβM d), fun d hd => ?_, ?_⟩
  · simp [hβs d hd]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_smul, smul_mul_assoc]

theorem hasTermsIn_term {d : ℤ} {g : K} (hg : g ∈ M d) : HasTermsIn F R0 M (F.embedding g * F.gradingElement ^ d) := by
  classical
  refine ⟨{d}, fun e => if e = d then g else 0, fun e => ?_, fun e he => ?_, ?_⟩
  · by_cases h : e = d
    · subst h
      simpa using hg
    · simp [h]
  · rw [Finset.mem_singleton] at he
    simp [he]
  · simp

theorem hasTermsIn_of_invariant {A : Subalgebra k L} (hA : Desingularization.SemistableReduction.BallFamilies.IsMuInvariant F.embedding F.gradingElement A)
    (hh : ∀ (d : ℤ) (g : K), F.embedding g * F.gradingElement ^ d ∈ A → g ∈ M d) {y : L} (hy : y ∈ A) : HasTermsIn F R0 M y := by
  have hs := hA y hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨hxA, l, g, rfl⟩ := hx
    exact hasTermsIn_term (hh l g hxA)
  | zero => exact hasTermsIn_zero
  | add x z _ _ hx hz => exact hasTermsIn_add hx hz
  | smul a x _ hx => exact hasTermsIn_smul a hx

theorem coeff_mul_eq_of_eq_mul {g : K} {l : ℤ} {a b : L} (hab : a = F.embedding g * F.gradingElement ^ l * b) {sa sb : Finset ℤ} {α β : ℤ → K}
    (hαs : ∀ d, d ∉ sa → α d = 0) (ha : a = ∑ d ∈ sa, F.embedding (α d) * F.gradingElement ^ d)
    (hβs : ∀ d, d ∉ sb → β d = 0) (hb : b = ∑ d ∈ sb, F.embedding (β d) * F.gradingElement ^ d) :
    ∀ d ∈ sb, g * β d = α (d + l) := by
  classical
  have h0 := parameter_ne_zero F
  let t : Finset ℤ := sa ∪ sb.image (· + l)
  let β' : ℤ → K := fun e => g * β (e - l)
  have hβ' : ∀ e, e ∉ sb.image (· + l) → β' e = 0 := by
    intro e he
    have : e - l ∉ sb := by
      intro hm
      apply he
      exact Finset.mem_image.2 ⟨e - l, hm, by simp⟩
    simp [β', hβs _ this]
  have h1 : a = ∑ e ∈ sb.image (· + l), F.embedding (β' e) * F.gradingElement ^ e := by
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy), hab, hb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [β', add_sub_cancel_right, map_mul, zpow_add₀ h0]
    ring
  have h2 : ∑ e ∈ t, F.embedding (α e - β' e) * F.gradingElement ^ e = 0 := by
    have e1 := sum_degree_eq_of_subset (F := F) (Finset.subset_union_left (s₂ := sb.image (· + l))) hαs
    have e2 := sum_degree_eq_of_subset (F := F) (Finset.subset_union_right (s₁ := sa)) hβ'
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← e1, ← e2, ← ha, ← h1, sub_self]
  intro d hd
  have hdt : d + l ∈ t := Finset.mem_union_right _ (Finset.mem_image.2 ⟨d, hd, rfl⟩)
  have := coeff_eq_zero_of_sum_eq_zero F t (fun e => α e - β' e) h2 (d + l) hdt
  simp only [β', add_sub_cancel_right] at this
  exact (sub_eq_zero.1 this).symm

end

section
variable (F : GradedExtension k K L) (Ch : ToricChart k K)

theorem mul_monomial_mem_span (R0 : Subalgebra k K) {X Y : Set (Fin Ch.dim → ℤ)} {m : Fin Ch.dim → ℤ}
    (h : ∀ x ∈ X, x + m ∈ Y) {β : K} (hβ : β ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (Ch.monomial '' X)) :
    β * Ch.monomial m ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (Ch.monomial '' Y) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hβ ⊢
  rw [SetLike.mem_coe] at hβ ⊢
  induction hβ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact Submodule.subset_span ⟨y + m, h y hy, monomial_add_aux Ch y m⟩
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz
  | smul r x _ hx =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ r hx

private theorem isUnitIn_of_mul_aux {R : Subalgebra k L} {a b : L} (ha : a ∈ R) (hb : b ∈ R)
    (hab : _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R b := by
  obtain ⟨-, hne, hinv⟩ := hab
  refine ⟨hb, right_ne_zero_of_mul hne, ?_⟩
  have : b⁻¹ = a * (a * b)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hne), one_mul]
  rw [this]
  exact mul_mem ha hinv

private theorem not_isUnitIn_add_aux {R : Subalgebra k L}
    (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {x y : L}
    (hx : x ∈ R) (hy : y ∈ R) (hxu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x)
    (hyu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R y) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (x + y) := by
  rintro ⟨-, hne, hinv⟩
  have hsum : x * (x + y)⁻¹ + y * (x + y)⁻¹ = 1 := by
    rw [← add_mul, mul_inv_cancel₀ hne]
  rcases hloc (x * (x + y)⁻¹) (mul_mem hx hinv) with h | h
  · rw [mul_comm] at h
    exact hxu (isUnitIn_of_mul_aux hinv hx h)
  · have h1 : 1 - x * (x + y)⁻¹ = (x + y)⁻¹ * y := by
      rw [← hsum, mul_comm y]
      ring
    rw [h1] at h
    exact hyu (isUnitIn_of_mul_aux hinv hy h)

theorem exists_isUnitIn_gradedMonomial [Desingularization.PerfectBaseField k] {R : Subalgebra k L} (hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {R0 : Subalgebra k K}
    (hR0 : ∀ r ∈ R0, F.embedding r ∈ R) {X : Set (Fin Ch.dim → ℤ)} {d : ℤ} (hX : ∀ m ∈ X, gradedMonomial F Ch m ∈ R)
    (hXw : ∀ m ∈ X, Ch.weight m = d) {β : K} (hβ : β ∈ _root_.Desingularization.LogRegularModels.spanIn R0 (Ch.monomial '' X))
    (hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding β * F.gradingElement ^ d)) :
    ∃ m ∈ X, _root_.Desingularization.LogRegularModels.IsUnitIn R (gradedMonomial F Ch m) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hβ
  rw [SetLike.mem_coe] at hβ
  suffices H : F.embedding β * F.gradingElement ^ d ∈ R ∧
      (_root_.Desingularization.LogRegularModels.IsUnitIn R (F.embedding β * F.gradingElement ^ d) →
        ∃ m ∈ X, _root_.Desingularization.LogRegularModels.IsUnitIn R (gradedMonomial F Ch m)) from H.2 hu
  clear hu
  induction hβ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    have he : F.embedding (Ch.monomial m) * F.gradingElement ^ d = gradedMonomial F Ch m := by
      rw [gradedMonomial, hXw m hm]
    rw [he]
    exact ⟨hX m hm, fun hmu => ⟨m, hm, hmu⟩⟩
  | zero =>
    refine ⟨by simp, fun h0 => ?_⟩
    exact absurd (by simp : F.embedding 0 * F.gradingElement ^ d = 0) h0.2.1
  | add x z _ _ hx hz =>
    rw [map_add, add_mul]
    refine ⟨add_mem hx.1 hz.1, fun hxz => ?_⟩
    by_contra hno
    exact not_isUnitIn_add_aux hloc hx.1 hz.1 (fun h => hno (hx.2 h)) (fun h => hno (hz.2 h)) hxz
  | smul r x _ hx =>
    have hr : F.embedding (r : K) ∈ R := hR0 r r.2
    have he : F.embedding (r • x) * F.gradingElement ^ d = F.embedding (r : K) * (F.embedding x * F.gradingElement ^ d) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, mul_assoc]
    rw [he]
    exact ⟨mul_mem hr hx.1, fun hu' => hx.2 (isUnitIn_of_mul_aux hr hx.1 hu')⟩

end

end Desingularization.WeakFactorization.ChamberCharts
