import Desingularization.WeakFactorization.QuotientsAsBlowups.NormalityOfQuotients
import Desingularization.WeakFactorization.BirationalCobordism.Saturation.LyingOver
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mul_eq_of_pos {s δ : ℤ} {Nw q : ℕ} (hs : s = 1 ∨ s = -1) (hq : Nw = δ.natAbs * q) (h : 0 < s * δ) :
    (q : ℤ) * δ = s * Nw := by
  subst hq
  rcases hs with rfl | rfl
  · have hδ : 0 < δ := by simpa using h
    simp only [Nat.cast_mul, Int.natCast_natAbs]
    rw [abs_of_pos hδ]; ring
  · have hδ : δ < 0 := by linarith
    simp only [Nat.cast_mul, Int.natCast_natAbs]
    rw [abs_of_neg hδ]; ring

theorem mul_eq_neg_of_neg {s δ : ℤ} {Nw q : ℕ} (hs : s = 1 ∨ s = -1) (hq : Nw = δ.natAbs * q) (h : s * δ < 0) :
    (q : ℤ) * δ = -(s * Nw) := by
  subst hq
  rcases hs with rfl | rfl
  · have hδ : δ < 0 := by simpa using h
    simp only [Nat.cast_mul, Int.natCast_natAbs]
    rw [abs_of_neg hδ]; ring
  · have hδ : 0 < δ := by linarith
    simp only [Nat.cast_mul, Int.natCast_natAbs]
    rw [abs_of_pos hδ]; ring

private theorem hp_mul' {F : GradedExtension k K L} {x y : L} {m n : ℤ}
    (hx : x ∈ F.homogeneousPart m) (hy : y ∈ F.homogeneousPart n) : x * y ∈ F.homogeneousPart (m + n) :=
  F.grading.mul (fun _ => m) (fun _ => n) x y hx hy

private theorem hp_pow' {F : GradedExtension k K L} {x : L} {m : ℤ}
    (hx : x ∈ F.homogeneousPart m) : ∀ n : ℕ, x ^ n ∈ F.homogeneousPart ((n : ℤ) * m)
  | 0 => by
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact F.grading.one
  | n + 1 => by
    have h := hp_mul' (hp_pow' hx n) hx
    have e : ((n + 1 : ℕ) : ℤ) * m = (n : ℤ) * m + m := by push_cast; ring
    rw [pow_succ, e]
    exact h

private theorem emb_mem_hp_zero (F : GradedExtension k K L) (x : K) :
    F.embedding x ∈ F.homogeneousPart 0 :=
  (F.mem_grading_iff 0 _).2 (show ∃ g : K, _ = _ from ⟨x, by simp⟩)

private theorem mem_hp_of_mem_pc (F : GradedExtension k K L) {l : Fin 1 → ℤ} {y : L}
    (h : y ∈ F.grading.pc l) : y ∈ F.homogeneousPart (l 0) := by
  have hl : l = fun _ => l 0 := funext fun z => by rw [Subsingleton.elim z 0]
  rw [hl] at h
  exact h

private theorem homog_sum_eq_zero (F : GradedExtension k K L) (s : Finset (Fin 1 → ℤ)) (y : (Fin 1 → ℤ) → L)
    (hy : ∀ i ∈ s, y i ∈ F.grading.pc i) (h0 : ∑ i ∈ s, y i = 0) : ∀ i ∈ s, y i = 0 := by
  intro i hi
  have hdis := F.grading.indep i
  have hmem : y i ∈ ⨆ j, ⨆ (_ : j ≠ i), F.grading.pc j := by
    have e : y i = -∑ j ∈ s.erase i, y j := by
      rw [← Finset.add_sum_erase s y hi] at h0
      exact eq_neg_of_add_eq_zero_left h0
    rw [e]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    exact Submodule.mem_iSup_of_mem j
      (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj) (hy j (Finset.mem_of_mem_erase hj)))
  exact (Submodule.disjoint_def.1 hdis) _ (hy i hi) hmem

private theorem isUnitIn_mul' {R : Subalgebra k L} {x y : L} (hx : LogRegularModels.IsUnitIn R x)
    (hy : LogRegularModels.IsUnitIn R y) : LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem quotient_mem_blowup_chart (F : GradedExtension k K L) (hV : IntegralOverWeightedGenerators F) : QuotientInBlowupChart F := by
  intro charts A G R R0 j s Nw hs hNw hAc hAchart hInv hAG hG hR hR0 hR0R hj hu hunit hI
  have hSnorm := normal_quotient F (normal_of_mem_spec hAchart hR)
  obtain ⟨hRloc, -, hRlocz⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR
  obtain ⟨q, hq, hRq⟩ := hR
  have hu0 : F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)) ≠ 0 := hunit.2.1
  have htpow0 : F.gradingElement ^ (s * (Nw : ℤ)) ≠ 0 := (mul_ne_zero_iff.1 hu0).2
  have hu_hp : F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)) ∈ F.homogeneousPart (s * Nw) :=
    (F.mem_grading_iff _ _).2 (show ∃ g : K, _ = _ from ⟨j, rfl⟩)
  have hinj : Function.Injective F.embedding := (F.embedding : K →+* L).injective
  have unit_of : ∀ y : K, LogRegularModels.IsUnitIn R (F.embedding y) →
      LogRegularModels.IsUnitIn (F.degreeZero R) y := fun y h =>
    ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show F.embedding y⁻¹ ∈ R; rw [map_inv₀]; exact h.2.2⟩
  have hSloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (F.degreeZero R) := by
    intro x hx
    rcases hRloc _ (show F.embedding x ∈ R from hx) with h | h
    · exact Or.inl (unit_of x h)
    · exact Or.inr (unit_of (1 - x) (by rw [map_sub, map_one]; exact h))
  have hGA : ∀ y ∈ G, y ∈ A := fun y hy => by rw [hAG]; exact Algebra.subset_adjoin hy
  have hAadj : ∀ y ∈ A, y ∈ Algebra.adjoin k G := fun y hy => by rw [← hAG]; exact hy
  have hA_sub : ∀ y ∈ A, y ∈ Algebra.adjoin k (⇑F.embedding '' ↑R0 ∪ ↑A) :=
    fun y hy => Algebra.subset_adjoin (Or.inr hy)
  set B := Algebra.adjoin k ((R0 : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R0) with hB_def
  have hR0B : ∀ r ∈ R0, r ∈ B := fun r hr => by rw [hB_def]; exact Algebra.subset_adjoin (Or.inl hr)
  have hBS : B ≤ F.degreeZero R := by
    rw [hB_def]
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨g, hg, rfl⟩)
    · exact hR0R hy
    · show F.embedding (g / j) ∈ R
      have e : F.embedding (g / j) = F.embedding g * F.gradingElement ^ (s * (Nw : ℤ)) *
          (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)))⁻¹ := by
        rw [mul_mul_inv_eq_div htpow0, map_div₀]
      rw [e]
      exact R.mul_mem (hI g hg) hunit.2.2
  have hNS := normalize_le_of_normal hBS hSnorm
  have hgen : ∀ y ∈ G, ∃ δ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw) ∧
      (δ = 0 → ∃ x ∈ B, F.embedding x = y) ∧
      (0 < s * δ → ∃ x ∈ B, F.embedding x =
        y ^ (Nw / δ.natAbs) * (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)))⁻¹) ∧
      (s * δ < 0 → ∃ x ∈ B, F.embedding x =
        y ^ (Nw / δ.natAbs) * (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)))) := by
    intro y hy
    obtain ⟨δ, hyδ, hdvd⟩ := hG y hy
    refine ⟨δ, hyδ, hdvd, ?_, ?_, ?_⟩
    · rintro rfl
      obtain ⟨r, hr, hry⟩ := exists_preimage_of_deg_zero F hR0 (hA_sub y (hGA y hy)) hyδ
      exact ⟨r, hR0B r hr, hry⟩
    · intro hpos
      have hδ0 : δ ≠ 0 := by rintro rfl; simp at hpos
      have hqN : Nw = δ.natAbs * (Nw / δ.natAbs) := (Nat.mul_div_cancel' (hdvd hδ0)).symm
      have hyq := hp_pow' hyδ (Nw / δ.natAbs)
      rw [mul_eq_of_pos hs hqN hpos] at hyq
      obtain ⟨g, hg⟩ := (F.mem_grading_iff _ _).1 hyq
      have hgI : g ∈ weightIdeal F charts (s * Nw) R0 := by
        show g ∈ ((Submodule.span (↥R0) _ : Submodule (↥R0) K) : Set K)
        refine Submodule.subset_span ?_
        simp only [Set.mem_ofPred_eq]
        refine ⟨A, hAc, hR0, ?_⟩
        rw [← hg]
        exact hA_sub _ (A.pow_mem (hGA y hy) _)
      refine ⟨g / j, by rw [hB_def]; exact Algebra.subset_adjoin (Or.inr ⟨g, hgI, rfl⟩), ?_⟩
      rw [hg, mul_mul_inv_eq_div htpow0, map_div₀]
    · intro hneg
      have hδ0 : δ ≠ 0 := by rintro rfl; simp at hneg
      have hqN : Nw = δ.natAbs * (Nw / δ.natAbs) := (Nat.mul_div_cancel' (hdvd hδ0)).symm
      have hyq := hp_pow' hyδ (Nw / δ.natAbs)
      rw [mul_eq_neg_of_neg hs hqN hneg] at hyq
      have hprod := hp_mul' hyq hu_hp
      have e : -(s * (Nw : ℤ)) + s * Nw = 0 := by ring
      rw [e] at hprod
      obtain ⟨r, hr, hry⟩ := exists_preimage_of_deg_zero F hR0
        (Subalgebra.mul_mem _ (hA_sub _ (A.pow_mem (hGA y hy) _)) hu) hprod
      exact ⟨r, hR0B r hr, hry⟩
  refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.2
    ⟨hSloc, hNS, ?_⟩
  intro x hx
  obtain ⟨a, haA, b, hbA, hbU, hab⟩ := hRlocz _ (show F.embedding x ∈ R from hx)
  have hInv' : Subalgebra.toSubmodule A ≤ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hInv
  obtain ⟨sa, hsa⟩ := Submodule.mem_iSup_iff_exists_finset.1 (hInv' haA)
  obtain ⟨sb, hsb⟩ := Submodule.mem_iSup_iff_exists_finset.1 (hInv' hbA)
  have hle1 : (⨆ i ∈ sa, F.grading.pc i ⊓ Subalgebra.toSubmodule A) ≤
      ⨆ i ∈ sa ∪ sb, F.grading.pc i ⊓ Subalgebra.toSubmodule A :=
    biSup_mono fun i hi => Finset.mem_union_left sb hi
  have hle2 : (⨆ i ∈ sb, F.grading.pc i ⊓ Subalgebra.toSubmodule A) ≤
      ⨆ i ∈ sa ∪ sb, F.grading.pc i ⊓ Subalgebra.toSubmodule A :=
    biSup_mono fun i hi => Finset.mem_union_right sa hi
  obtain ⟨μa, hμa⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (hle1 hsa)
  obtain ⟨μb, hμb⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (hle2 hsb)
  have hb0 : b ≠ 0 := hbU.2.1
  have hxab : F.embedding x * b = a := by rw [hab]; field_simp
  have hcomp : ∀ i ∈ sa ∪ sb, F.embedding x * (μb i : L) - (μa i : L) = 0 := by
    apply homog_sum_eq_zero F (sa ∪ sb)
    · intro i _
      refine Submodule.sub_mem _ ?_ (Submodule.mem_inf.1 (μa i).2).1
      have h := F.grading.mul 0 i _ _ (emb_mem_hp_zero F x) (Submodule.mem_inf.1 (μb i).2).1
      rwa [zero_add] at h
    · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hμa, hμb, hxab, sub_self]
  have hbq : (⟨b, hbA⟩ : A) ∉ q := by
    rw [Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt hq,
      not_not, ← hRq]
    exact hbU
  obtain ⟨i, hi, hiq⟩ : ∃ i ∈ sa ∪ sb,
      (⟨(μb i : L), (Submodule.mem_inf.1 (μb i).2).2⟩ : A) ∉ q := by
    by_contra hcon
    push Not at hcon
    apply hbq
    have e : (⟨b, hbA⟩ : A) =
        ∑ i ∈ sa ∪ sb, (⟨(μb i : L), (Submodule.mem_inf.1 (μb i).2).2⟩ : A) := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum]
      exact hμb.symm
    rw [e]
    exact Ideal.sum_mem q hcon
  have hbiU : LogRegularModels.IsUnitIn R (μb i : L) := by
    have h1 := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_iff_not_isUnitIn_localizationAt
      hq ⟨(μb i : L), (Submodule.mem_inf.1 (μb i).2).2⟩).not.1 hiq
    rw [not_not, ← hRq] at h1
    exact h1
  have haiA : (μa i : L) ∈ A := (Submodule.mem_inf.1 (μa i).2).2
  have hbiA : (μb i : L) ∈ A := (Submodule.mem_inf.1 (μb i).2).2
  have hai_hp := mem_hp_of_mem_pc F (Submodule.mem_inf.1 (μa i).2).1
  have hbi_hp := mem_hp_of_mem_pc F (Submodule.mem_inf.1 (μb i).2).1
  have heq : F.embedding x * (μb i : L) = (μa i : L) := sub_eq_zero.1 (hcomp i hi)
  have hbi0 : (μb i : L) ≠ 0 := hbiU.2.1
  have hP_hp : (μb i : L) ^ Nw ∈ F.homogeneousPart ((s * i 0) * (s * Nw)) := by
    have h := hp_pow' hbi_hp Nw
    have e : (Nw : ℤ) * i 0 = (s * i 0) * (s * Nw) := by rcases hs with rfl | rfl <;> ring
    rwa [e] at h
  have hQ_hp : (μa i : L) * (μb i : L) ^ (Nw - 1) ∈ F.homogeneousPart ((s * i 0) * (s * Nw)) := by
    have h := hp_mul' hai_hp (hp_pow' hbi_hp (Nw - 1))
    have e : i 0 + ((Nw - 1 : ℕ) : ℤ) * i 0 = (s * i 0) * (s * Nw) := by
      rw [Nat.cast_sub (show 1 ≤ Nw from hNw)]
      rcases hs with rfl | rfl <;> push_cast <;> ring
    rwa [e] at h
  obtain ⟨x1, hx1, hx1e⟩ := hV G B (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ))) s Nw hs hNw hu0 hu_hp
    hgen (s * i 0) _ (hAadj _ (A.mul_mem haiA (A.pow_mem hbiA _))) hQ_hp
  obtain ⟨x2, hx2, hx2e⟩ := hV G B (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ))) s Nw hs hNw hu0 hu_hp
    hgen (s * i 0) _ (hAadj _ (A.pow_mem hbiA _)) hP_hp
  have hx2U : LogRegularModels.IsUnitIn R (F.embedding x2) := by
    rw [hx2e]
    exact isUnitIn_mul' (isUnitIn_pow hbiU Nw) (isUnitIn_zpow hunit _)
  refine ⟨x1, mem_normalize_of_isIntegral hx1, x2, mem_normalize_of_isIntegral hx2, unit_of x2 hx2U, ?_⟩
  have hfin : (μa i : L) * (μb i : L) ^ (Nw - 1) / (μb i : L) ^ Nw = (μa i : L) / (μb i : L) := by
    obtain ⟨n, hn⟩ : ∃ n, Nw = n + 1 := ⟨Nw - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel, pow_succ,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hbi0) hbi0) hbi0]
    ring
  apply hinj
  rw [map_div₀, hx1e, hx2e, div_eq_mul_inv, mul_mul_inv_eq_div (zpow_ne_zero _ hu0), hfin]
  exact eq_div_of_mul_eq hbi0 heq

end Desingularization.WeakFactorization.QuotientsAsBlowups
