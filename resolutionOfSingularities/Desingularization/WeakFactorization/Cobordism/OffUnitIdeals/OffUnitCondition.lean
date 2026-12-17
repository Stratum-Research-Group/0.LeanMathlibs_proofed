import Desingularization.WeakFactorization.BirationalCobordism.Saturation.SectionsAway
import Desingularization.WeakFactorization.BirationalCobordism.WeightIdeals
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.Cobordism.OffUnitIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism
universe u

section
variable {k M : Type u} [Field k] [Field M] [Algebra k M]

theorem exists_isUnitIn_of_one_mem_spanIn {R : Subalgebra k M} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) {S : Set M} (hS : S ⊆ R)
    (h1 : (1 : M) ∈ _root_.Desingularization.LogRegularModels.spanIn R S) : ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
  have hunit : ∀ x : R, IsUnit x ↔ _root_.Desingularization.LogRegularModels.IsUnitIn R (x : M) := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have hmul : ((u : R) : M) * ((u⁻¹ : Units R) : R) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
      have hne : ((u : R) : M) ≠ 0 := left_ne_zero_of_mul_eq_one hmul
      refine ⟨(u : R).2, hne, ?_⟩
      rw [inv_eq_of_mul_eq_one_right hmul]
      exact ((u⁻¹ : Units R) : R).2
    · rintro ⟨_, hne, hinv⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨(x : M)⁻¹, hinv⟩, ?_⟩
      apply Subtype.ext
      simp [mul_inv_cancel₀ hne]
  have : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases hR x x.2 with h | h
    · exact Or.inl ((hunit x).2 h)
    · right; rw [hunit]; simpa using h
  by_contra hno
  push Not at hno
  have key : ∀ x (hx : x ∈ Submodule.span R S), ∃ y ∈ IsLocalRing.maximalIdeal R, (y : M) = x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hxS =>
      refine ⟨⟨x, hS hxS⟩, ?_, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
      exact hno x hxS
    | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
    | smul r x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨r * a, Ideal.mul_mem_left _ r ha, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul]
  obtain ⟨y, hy, hy1⟩ := key 1 h1
  have : y = 1 := Subtype.ext (by simpa using hy1)
  rw [this] at hy
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hy)

end

variable (k : Type u) [Field k]

private theorem exists_composition_of_le (n : ℕ) : ∀ (d e : ℕ), e ≤ n * d →
    ∃ a : Fin d → ℕ, (∀ l, a l ≤ n) ∧ ∑ l, a l = e := by
  intro d
  induction d with
  | zero =>
    intro e he
    refine ⟨Fin.elim0, fun l => l.elim0, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    omega
  | succ d ih =>
    intro e he
    rw [Nat.mul_add, Nat.mul_one] at he
    obtain ⟨a, ha, hs⟩ := ih (e - min n e) (by omega)
    refine ⟨Fin.cons (min n e) a, Fin.forall_fin_succ.2 ⟨?_, fun j => ?_⟩, ?_⟩
    · simp only [Fin.cons_zero]; omega
    · simp only [Fin.cons_succ]; exact ha j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega

theorem off_unit_condition {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) :
    DegreeIdealsTrivialOffBoundary k F Y I a₀ b₀ J0 Jinf D := by
  intro hC a ha1 ha2 d e hd he charts hch hcov l R0 hR0 h1
  have hY := hC.is_variety
  have hI := hC.is_ideal
  obtain ⟨e₁, rfl⟩ : ∃ e₁, e = e₁ + 1 :=
    ⟨e - 1, by have := Nat.mul_pos (show 0 < a by omega) hd; omega⟩
  have he1 : e₁ + 1 + 1 ≤ (a₀ + b₀ + 1) * d := by
    have h2 : (a + 1) * d ≤ (a₀ + b₀ + 1) * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt ha2)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  rw [hcov] at hR0
  simp only [Set.mem_iUnion] at hR0
  obtain ⟨A, hAch, hR0A⟩ := hR0
  obtain ⟨V, hV, hVY, h, hprod, hAeq⟩ := hch hAch
  obtain ⟨H, hH0, rfl, hHsec, -⟩ := BirationalCobordism.Saturation.exists_section_of_isProductOfSections hprod
  have hR0loc := BirationalCobordism.isLocal_of_mem_spec hR0A
  have hnorm : ∀ (B : Subalgebra k L) (x : L), x ∈ B → x ∈ _root_.Desingularization.LogRegularModels.normalization B := by
    intro B x hx
    apply Algebra.subset_adjoin
    have := isIntegral_algebraMap (R := B) (A := L) (x := ⟨x, hx⟩)
    simpa using this
  have hVle : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec V, V ≤ R := by
    rintro R ⟨p, -, rfl⟩ x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hBR0 : F.degreeZero A ≤ R0 := by
    obtain ⟨p, -, hp⟩ := hR0A
    rw [hp]
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  have hiV : ∀ x ∈ V, F.embedding x ∈ A := by
    intro x hx
    rw [hAeq]
    apply hnorm
    apply Algebra.subset_adjoin
    exact Or.inl (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  have hVR0 : V ≤ R0 := fun x hx => hBR0 ((Subalgebra.mem_comap _ _ _).2 (hiV x hx))
  have hS0 : {f | ∃ R ∈ Y, _root_.Desingularization.LogRegularModels.Dominates R0 R ∧ f ∈ I R} ⊆ (R0 : Set K) := by
    rintro x ⟨R, hRY, hdom, hx⟩
    exact hdom.1 (BirationalCobordism.ideal_subset hY hI hRY hx)
  obtain ⟨s, ⟨R, hRY, hdom, hsI⟩, hsU⟩ := exists_isUnitIn_of_one_mem_spanIn hR0loc hS0 h1
  obtain ⟨Rc, ⟨hRc, hdomc⟩, -⟩ :=
    SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hR0loc hVR0
  obtain ⟨O, hO, hOR0⟩ :=
    SemistableReduction.BirationalAlgebra.AwaySubalgebras.exists_isValuationSubalgebra_dominates hR0loc
  have hRRc : R = Rc := hY.2 R hRY Rc (hVY hRc) O hO
    (SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hOR0 hdom)
    (SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hOR0 hdomc)
  subst hRRc
  obtain ⟨SI, -, hSIV, -, hSI⟩ := hI V hV hVY
  have hsR : s ∈ R := BirationalCobordism.ideal_subset hY hI hRY hsI
  have hsUR : _root_.Desingularization.LogRegularModels.IsUnitIn R s := by
    by_contra hns
    exact (hdom.2 ⟨hsR, hns⟩).2 hsU
  have h1R : (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R SI := by
    have hs' : s ∈ Submodule.span R SI := by
      have := hsI; rw [hSI R hRc] at this; exact this
    have hm := Submodule.smul_mem _ (⟨s⁻¹, hsUR.2.2⟩ : R) hs'
    have hc : ((⟨s⁻¹, hsUR.2.2⟩ : R) : K) * s = 1 := inv_mul_cancel₀ hsUR.2.1
    rw [Subalgebra.smul_def, smul_eq_mul, hc] at hm
    exact hm
  obtain ⟨f, hfSI, hfU⟩ := exists_isUnitIn_of_one_mem_spanIn (BirationalCobordism.isLocal_of_mem_spec hRc)
    (fun x hx => hVle R hRc (hSIV hx)) h1R
  have hfV : f ∈ V := hSIV hfSI
  have hf0 : f ≠ 0 := hfU.2.1
  have hfU0 : _root_.Desingularization.LogRegularModels.IsUnitIn R0 f :=
    BirationalCobordism.Saturation.isUnitIn_of_le hdomc.1 hfU
  have hE1 : ∀ R' ∈ _root_.Desingularization.LogRegularModels.spec (SemistableReduction.BirationalAlgebra.away V f), ∀ c,
      (1 : K) ∈ J0 c R' ∧ (1 : K) ∈ Jinf (a₀ + b₀ + 1 - c) R' := by
    intro R' hR' c
    obtain ⟨hR'V, hfR'⟩ :=
      SemistableReduction.BirationalAlgebra.AwaySubalgebras.mem_spec_and_isUnitIn_of_mem_spec_away hfV hf0 hR'
    have hI1 : (1 : K) ∈ I R' := by
      rw [hSI R' hR'V]
      have hm := Submodule.smul_mem (Submodule.span R' SI) (⟨f⁻¹, hfR'.2.2⟩ : R') (Submodule.subset_span hfSI)
      have hc : ((⟨f⁻¹, hfR'.2.2⟩ : R') : K) * f = 1 := inv_mul_cancel₀ hf0
      rw [Subalgebra.smul_def, smul_eq_mul, hc] at hm
      exact hm
    exact BirationalCobordism.one_mem_weightIdeal hC (hVY hR'V) hI1 (a₀ + b₀ + 1) c
  have hpow : ∀ c, ∃ N : ℕ, f ^ N ∈ sections V (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) c) := by
    intro c
    obtain ⟨N1, hN1⟩ := BirationalCobordism.Saturation.exists_pow_mul_mem_sections_of_away k (hC.ideal_at_zero c)
      hV hVY hfV hf0 (x := 1) ⟨one_mem _, fun R' hR' => (hE1 R' hR' c).1⟩
    obtain ⟨N2, hN2⟩ := BirationalCobordism.Saturation.exists_pow_mul_mem_sections_of_away k
      (hC.ideal_at_infinity (a₀ + b₀ + 1 - c)) hV hVY hfV hf0 (x := 1) ⟨one_mem _, fun R' hR' => (hE1 R' hR' c).2⟩
    rw [mul_one] at hN1 hN2
    refine ⟨N1 + N2, pow_mem hfV _, fun R' hR' => ⟨?_, ?_⟩⟩
    · rw [pow_add, mul_comm]
      exact BirationalCobordism.mul_mem_ideal hY (hC.ideal_at_zero c) (hVY hR') (hVle R' hR' (pow_mem hfV N2)) (hN1.2 R' hR')
    · rw [pow_add]
      exact BirationalCobordism.mul_mem_ideal hY (hC.ideal_at_infinity _) (hVY hR') (hVle R' hR' (pow_mem hfV N1)) (hN2.2 R' hR')
  choose Mp hMp using hpow
  have hcomp : ∀ e' ≤ (a₀ + b₀ + 1) * d, ∃ N : ℕ,
      f ^ N ∈ sections V (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e') := by
    intro e' he'
    obtain ⟨a', ha'le, ha'sum⟩ := exists_composition_of_le (a₀ + b₀ + 1) d e' he'
    refine ⟨∑ l, Mp (a' l), pow_mem hfV _, fun R' hR' => ?_⟩
    apply Submodule.subset_span
    refine ⟨a', ha'le, ha'sum, fun l => f ^ Mp (a' l), fun l => (hMp (a' l)).2 R' hR', ?_⟩
    rw [Finset.prod_pow_eq_pow_sum]
  have hmemA : ∀ e' ≤ (a₀ + b₀ + 1) * d, ∀ w ∈ sections V (coefficientPower (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e'),
      (F.embedding w * F.gradingElement ^ e') / (F.embedding H * F.gradingElement ^ (e₁ + 1)) ∈ A := by
    intro e' he' w hw
    rw [hAeq]
    apply hnorm
    apply Algebra.subset_adjoin
    exact Or.inr ⟨_, ⟨e', he', w, hw, rfl⟩, rfl⟩
  obtain ⟨Kp, hKp⟩ := hcomp (e₁ + 1 + 1) he1
  obtain ⟨Km, hKm⟩ := hcomp e₁ (by omega)
  have yp := hmemA _ he1 _ hKp
  have ym := hmemA _ (by omega) _ hKm
  have hHf : ∀ N : ℕ, H * f⁻¹ ^ N ∈ R0 := fun N => mul_mem (hVR0 hHsec.1) (pow_mem hfU0.2.2 N)
  have hz : F.gradingElement ≠ 0 := by
    intro hz0
    apply F.transcendental
    rw [hz0]
    exact isAlgebraic_zero
  have hiH : F.embedding H ≠ 0 := (map_ne_zero _).2 hH0
  have hif : F.embedding f ≠ 0 := (map_ne_zero _).2 hf0
  have hzT : F.gradingElement ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)) := by
    have hmul := mul_mem (Algebra.subset_adjoin (Or.inl ⟨_, hHf Kp, rfl⟩) :
        F.embedding (H * f⁻¹ ^ Kp) ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)))
      (Algebra.subset_adjoin (Or.inr yp) : _ ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)))
    convert hmul using 1
    simp only [map_mul, map_pow, map_inv₀]
    rw [inv_pow]
    field_simp
    ring
  have hzT' : F.gradingElement⁻¹ ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)) := by
    have hmul := mul_mem (Algebra.subset_adjoin (Or.inl ⟨_, hHf Km, rfl⟩) :
        F.embedding (H * f⁻¹ ^ Km) ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)))
      (Algebra.subset_adjoin (Or.inr ym) : _ ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)))
    convert hmul using 1
    simp only [map_mul, map_pow, map_inv₀]
    rw [inv_pow]
    field_simp
    ring
  have hzl : F.gradingElement ^ l ∈ Algebra.adjoin k (⇑F.embedding '' (R0 : Set K) ∪ (A : Set L)) := by
    rcases Int.eq_nat_or_neg l with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact pow_mem hzT m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hzT' m
  apply Submodule.subset_span
  refine ⟨A, hAch, hR0A, ?_⟩
  rw [map_one, one_mul]
  exact hzl

end Desingularization.WeakFactorization.Cobordism.OffUnitIdeals
