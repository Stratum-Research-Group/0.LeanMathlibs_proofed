import Desingularization.WeakFactorization.QuotientsAsBlowups.DominationOfQuotients
import Desingularization.WeakFactorization.QuotientsAsBlowups.HomogeneousDenominators
import Desingularization.WeakFactorization.QuotientsAsBlowups.MaximalIdealExtension.DominatingLocalRings
import Desingularization.WeakFactorization.QuotientsAsBlowups.HomogeneousUnitGenerator
import Desingularization.SemistableReduction.LogChartAlgebra.AwayLocalization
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

private theorem nbq_mem_hp_iff (F : GradedExtension k K L) (n : ℤ) (x : L) :
    x ∈ F.homogeneousPart n ↔ ∃ c : K, x = F.embedding c * F.gradingElement ^ n := by
  unfold GradedExtension.homogeneousPart
  exact F.mem_grading_iff n x

private theorem nbq_grad_ne_zero (F : GradedExtension k K L) : F.gradingElement ≠ 0 := by
  intro h
  apply F.transcendental
  rw [h]
  exact isAlgebraic_zero

private theorem nbq_pc_eq (F : GradedExtension k K L) (l : Fin 1 → ℤ) :
    F.grading.pc l = F.homogeneousPart (l 0) := by
  unfold GradedExtension.homogeneousPart
  congr 1
  funext i
  rw [Subsingleton.elim i 0]

private theorem nbq_isInvariant_adjoin (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1)
    (S : Set L) (hS : ∀ x ∈ S, x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S)) :
    G.IsInvariant (Algebra.adjoin k S) := by
  intro c hc
  have key := mem_iSup_span_of_mem_adjoin (k := k) (L := L)
    (fun l => (G.pc l : Set L) ∩ (Algebra.adjoin k S : Set L))
    ⟨G.one, (Algebra.adjoin k S).one_mem⟩
    (fun l l' x y hx hy => ⟨G.mul l l' x y hx.1 hy.1, (Algebra.adjoin k S).mul_mem hx.2 hy.2⟩) S
    (fun x hx => by
      have hle : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S)) ≤
          ⨆ l, Submodule.span k ((G.pc l : Set L) ∩ (Algebra.adjoin k S : Set L)) := by
        refine iSup_mono fun l => ?_
        intro z hz
        exact Submodule.subset_span ⟨(Submodule.mem_inf.1 hz).1, (Submodule.mem_inf.1 hz).2⟩
      exact hle (hS x hx))
    c hc
  have hle : (⨆ l, Submodule.span k ((G.pc l : Set L) ∩ (Algebra.adjoin k S : Set L))) ≤
      ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S) := by
    refine iSup_mono fun l => ?_
    rw [Submodule.span_le]
    intro z hz
    exact Submodule.mem_inf.2 ⟨hz.1, hz.2⟩
  exact hle key

private theorem nbq_isUnit_iff {S : Subalgebra k L} (y : S) :
    IsUnit y ↔ _root_.Desingularization.LogRegularModels.IsUnitIn S (y : L) := by
  constructor
  · rintro ⟨v, rfl⟩
    have h1 : ((v : S) : L) * (((v⁻¹ : Sˣ) : S) : L) = 1 :=
      congrArg (fun z : S => (z : L)) v.mul_inv
    refine ⟨(v : S).2, ?_, ?_⟩
    · intro h0
      rw [h0, zero_mul] at h1
      exact zero_ne_one h1
    · rw [inv_eq_of_mul_eq_one_right h1]
      exact (((v⁻¹ : Sˣ) : S)).2
  · rintro ⟨_, h0, hinv⟩
    have h : y * (⟨(y : L)⁻¹, hinv⟩ : S) = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    exact ⟨⟨y, ⟨(y : L)⁻¹, hinv⟩, h, by rw [mul_comm]; exact h⟩, rfl⟩

private theorem nbq_aux (e c t X : L) (n : ℕ) (hX : X ≠ 0) :
    e * (t * X ^ n) * (c * X)⁻¹ ^ n = e * c⁻¹ ^ n * t := by
  have h : X ^ n * X⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hX, one_pow]
  calc e * (t * X ^ n) * (c * X)⁻¹ ^ n = e * c⁻¹ ^ n * t * (X ^ n * X⁻¹ ^ n) := by
        rw [mul_inv, mul_pow]; ring
    _ = e * c⁻¹ ^ n * t := by rw [h, mul_one]

theorem normalizedBlowup_subset_side_quotient (F : GradedExtension k K L) (hV : IntegralOverWeightedGenerators F) (hQ : QuotientMemSpec F) (hL : ExistsDominatingLocalRing F) (hSp : DegreeSpanSelection F)
    {charts charts' : Set (Subalgebra k L)} {T : Subalgebra k L → Set L} {Ba Bside : _root_.Desingularization.LogRegularModels.Model k L}
    {Wa Wside : _root_.Desingularization.LogRegularModels.Model k K} {s : ℤ} {Nw : ℕ} (hs : s = 1 ∨ s = -1) (hNw : 0 < Nw)
    (hBa : Ba = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec A) (hWa : Wa = ⋃ A ∈ charts, _root_.Desingularization.LogRegularModels.spec (F.degreeZero A))
    (hBs : Bside = ⋃ A ∈ charts', _root_.Desingularization.LogRegularModels.spec A) (hWs : Wside = ⋃ A ∈ charts', _root_.Desingularization.LogRegularModels.spec (F.degreeZero A))
    (hch : ∀ A ∈ charts, Desingularization.LogRegularModels.IsAffineChart A ∧ F.grading.IsInvariant A ∧ A = Algebra.adjoin k (T A) ∧
      ∀ y ∈ T A, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw))
    (hch' : ∀ A ∈ charts', F.grading.IsInvariant A ∧ ∃ w ∈ A, w ≠ 0 ∧ w⁻¹ ∈ A ∧ ∃ m : ℤ, m ≠ 0 ∧ w ∈ F.homogeneousPart m)
    (hsat : ∀ A ∈ charts, ∀ R ∈ Ba, F.degreeZero A ≤ F.degreeZero R → R ∈ _root_.Desingularization.LogRegularModels.spec A)
    (hside : ∀ A ∈ charts, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, (R ∈ Bside ↔ ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ m : ℤ, 0 < s * m ∧ f ∈ F.homogeneousPart m)) :
    _root_.Desingularization.LogRegularModels.normalizedBlowup Wa (weightIdeal F charts (s * Nw)) ⊆ Wside := by
  intro R' hR'
  obtain ⟨R, hRW, j, hjJ, hj0, A', hA', hR'A', hdom⟩ := hR'
  have ht0 : F.gradingElement ≠ 0 := nbq_grad_ne_zero F
  have hemb_inj : Function.Injective F.embedding := (F.embedding : K →+* L).injective
  have hNwpos : (0 : ℤ) < Nw := by exact_mod_cast hNw
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  
  have hR'A'n := hR'A'
  rw [hA'] at hR'A'n
  have hR'norm : ∀ x : K, IsIntegral (↥R') x → x ∈ R' := fun x hx =>
    Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalize
      hR'A'n hx
  obtain ⟨p, hp, hR'eq⟩ := hR'A'
  have hR'loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
    rw [hR'eq]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp
  have hA'R' : A' ≤ R' := by
    rw [hR'eq]
    exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt _ _
  have hJR' : ∀ f ∈ weightIdeal F charts (s * Nw) R, f / j ∈ R' := by
    intro f hf
    apply hA'R'
    rw [hA']
    apply mem_normalize_of_isIntegral
    have hmem : f / j ∈ Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R) :=
      Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    exact isIntegral_algebraMap (R := ↥(Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * Nw) R)))
      (x := ⟨f / j, hmem⟩)
  
  have hgex : ∃ g, (∃ A1 ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A1) ∧
      F.embedding g * F.gradingElement ^ (s * (Nw : ℤ)) ∈ Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A1 : Set L))) ∧
      _root_.Desingularization.LogRegularModels.IsUnitIn R' (g / j) := by
    by_contra hcon
    have key : ∀ y ∈ Submodule.span (↥R) {g | ∃ A1 ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A1) ∧
        F.embedding g * F.gradingElement ^ (s * (Nw : ℤ)) ∈ Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A1 : Set L))},
        y / j ∈ R' ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (y / j) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact ⟨hJR' x (Submodule.subset_span hx), fun hu => hcon ⟨x, hx, hu⟩⟩
      | zero =>
        refine ⟨by rw [zero_div]; exact R'.zero_mem, ?_⟩
        rintro ⟨-, h0, -⟩
        exact h0 (zero_div j)
      | add x y _ _ hx hy =>
        rw [add_div]
        exact ⟨R'.add_mem hx.1 hy.1,
          not_isUnitIn_add hR'loc hx.1 hx.2 hy.1 hy.2⟩
      | smul r x _ hx =>
        have hr : (r : K) ∈ R' := hdom.1 r.2
        have heq : (r • x) / j = x / j * (r : K) := by
          rw [Subalgebra.smul_def, smul_eq_mul]
          ring
        rw [heq]
        exact ⟨R'.mul_mem hx.1 hr, not_isUnitIn_mul hx.1 hx.2 hr⟩
    have hj := key j hjJ
    rw [div_self hj0] at hj
    exact hj.2 (isUnitIn_one R')
  obtain ⟨g, ⟨A1, hA1, hRA1, hgu⟩, hgunit⟩ := hgex
  have hgj0 : g / j ≠ 0 := hgunit.2.1
  have hg0 : g ≠ 0 := fun h => hgj0 (by rw [h, zero_div])
  have hE : F.embedding g ≠ 0 := (map_ne_zero F.embedding).2 hg0
  have hX : F.gradingElement ^ (s * (Nw : ℤ)) ≠ 0 := zpow_ne_zero _ ht0
  obtain ⟨u, hu⟩ : ∃ u, u = F.embedding g * F.gradingElement ^ (s * (Nw : ℤ)) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hE hX
  have hu_hp : u ∈ F.homogeneousPart (s * Nw) := (nbq_mem_hp_iff F _ _).2 ⟨g, hu⟩
  have hu_inv_hp : u⁻¹ ∈ F.homogeneousPart (-(s * Nw)) :=
    (nbq_mem_hp_iff F _ _).2 ⟨g⁻¹, by rw [hu, mul_inv, map_inv₀, zpow_neg]⟩
  obtain ⟨hA1aff, hA1inv, hA1T, hA1deg⟩ := hch A1 hA1
  have hint := exists_integral_of_weight_condition F hV hs hNw hA1 hA1T hA1deg hRA1 hg0 hgu
  have hguR : u ∈ Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A1 : Set L)) := by rw [hu]; exact hgu
  have hT0g : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / g) '' weightIdeal F charts (s * ↑Nw) R) ≤ R' := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hdom.1 hx
    · show f / g ∈ R'
      have h1 := hJR' f hf
      have h2 : (g / j)⁻¹ ∈ R' := hgunit.2.2
      have : f / g = f / j * (g / j)⁻¹ := by field_simp
      rw [this]
      exact R'.mul_mem h1 h2
  have hintR' : ∀ (t : ℤ), ∀ a ∈ A1, a ∈ F.homogeneousPart (t * (s * ↑Nw)) →
      ∃ x ∈ R', F.embedding x = a * u ^ (-t) := by
    intro t a ha hadeg
    obtain ⟨x, hxint, hxe⟩ := hint t a ha hadeg
    refine ⟨x, hR'norm x (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.isIntegral_of_le hT0g hxint), ?_⟩
    rw [hxe, hu]
  
  obtain ⟨Astar, hAstar⟩ : ∃ B : Subalgebra k L, B = Algebra.adjoin k ((A1 : Set L) ∪ {u⁻¹}) := ⟨_, rfl⟩
  have hAinv : F.grading.IsInvariant Astar := by
    rw [hAstar]
    apply nbq_isInvariant_adjoin
    rintro x (hx | hx)
    · have hle : (⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A1) ≤
          ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k ((A1 : Set L) ∪ {u⁻¹})) := by
        refine iSup_mono fun l => inf_le_inf_left _ ?_
        intro z hz
        exact Algebra.subset_adjoin (Or.inl hz)
      exact hle (hA1inv hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Submodule.mem_iSup_of_mem (fun _ => -(s * (Nw : ℤ)))
        (Submodule.mem_inf.2 ⟨hu_inv_hp, Algebra.subset_adjoin (Or.inr rfl)⟩)
  have hAstar0 : ∀ c ∈ Astar, c ∈ F.homogeneousPart 0 → ∃ x ∈ R', F.embedding x = c := by
    intro c hc hc0
    rw [hAstar] at hc
    have hspan := mem_span_component_of_mem_adjoin F.grading.pc F.grading.indep
      (fun l => {y | ∃ n : ℕ, ∃ a ∈ A1, a ∈ F.homogeneousPart (l 0 + s * Nw * n) ∧ y = a * u⁻¹ ^ n})
      (by
        rintro l y ⟨n, a, ha, hadeg, rfl⟩
        rw [SetLike.mem_coe, nbq_pc_eq]
        obtain ⟨c1, rfl⟩ := (nbq_mem_hp_iff F _ a).1 hadeg
        refine (nbq_mem_hp_iff F _ _).2 ⟨c1 * g⁻¹ ^ n, ?_⟩
        rw [hu, zpow_add₀ ht0, zpow_mul, zpow_natCast, nbq_aux _ _ _ _ n hX]
        simp only [map_mul, map_pow, map_inv₀])
      ⟨0, 1, A1.one_mem, (nbq_mem_hp_iff F _ _).2 ⟨1, by simp⟩, by simp⟩
      (by
        rintro l l' x y ⟨n, a, ha, hadeg, rfl⟩ ⟨n', a', ha', hadeg', rfl⟩
        refine ⟨n + n', a * a', A1.mul_mem ha ha', ?_, by ring⟩
        obtain ⟨c1, rfl⟩ := (nbq_mem_hp_iff F _ a).1 hadeg
        obtain ⟨c2, rfl⟩ := (nbq_mem_hp_iff F _ a').1 hadeg'
        refine (nbq_mem_hp_iff F _ _).2 ⟨c1 * c2, ?_⟩
        rw [map_mul, Pi.add_apply,
          show l 0 + l' 0 + s * Nw * ((n + n' : ℕ) : ℤ) = (l 0 + s * Nw * n) + (l' 0 + s * Nw * n') by
            push_cast; ring,
          zpow_add₀ ht0 (l 0 + s * Nw * n) (l' 0 + s * Nw * n')]
        ring)
      ((A1 : Set L) ∪ {u⁻¹})
      (by
        rintro x (hx | hx)
        · have hle : (⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A1) ≤
              ⨆ l : Fin 1 → ℤ, Submodule.span k {y | ∃ n : ℕ, ∃ a ∈ A1, a ∈ F.homogeneousPart (l 0 + s * Nw * n) ∧ y = a * u⁻¹ ^ n} := by
            refine iSup_mono fun l => ?_
            intro z hz
            apply Submodule.subset_span
            refine ⟨0, z, (Submodule.mem_inf.1 hz).2, ?_, by simp⟩
            have h0 : l 0 + s * Nw * ((0 : ℕ) : ℤ) = l 0 := by simp
            rw [h0, ← nbq_pc_eq]
            exact (Submodule.mem_inf.1 hz).1
          exact hle (hA1inv hx)
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          apply Submodule.mem_iSup_of_mem (fun _ => -(s * (Nw : ℤ)))
          apply Submodule.subset_span
          exact ⟨1, 1, A1.one_mem, (nbq_mem_hp_iff F _ _).2 ⟨1, by simp⟩, by simp⟩)
      c hc 0 hc0
    have hP0 : {y | ∃ n : ℕ, ∃ a ∈ A1, a ∈ F.homogeneousPart ((0 : Fin 1 → ℤ) 0 + s * Nw * n) ∧ y = a * u⁻¹ ^ n} ⊆
        ((Subalgebra.toSubmodule (Subalgebra.map F.embedding R')) : Set L) := by
      rintro y ⟨n, a, ha, hadeg, rfl⟩
      have hadeg' : a ∈ F.homogeneousPart ((n : ℤ) * (s * Nw)) := by
        have h0 : (0 : Fin 1 → ℤ) 0 + s * Nw * (n : ℤ) = (n : ℤ) * (s * Nw) := by
          simp only [Pi.zero_apply, zero_add]
          ring
        rw [← h0]
        exact hadeg
      obtain ⟨x, hx, hxe⟩ := hintR' n a ha hadeg'
      refine Subalgebra.mem_map.2 ⟨x, hx, ?_⟩
      rw [hxe, zpow_neg, zpow_natCast, inv_pow]
    have hc' : c ∈ Subalgebra.map F.embedding R' := Submodule.span_le.2 hP0 hspan
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hc'
    exact ⟨x, hx, hxe⟩
  obtain ⟨C, hC⟩ : ∃ C : Subalgebra k L, C = Algebra.adjoin k (F.embedding '' (R' : Set K) ∪ (Astar : Set L)) :=
    ⟨_, rfl⟩
  have hCinv : F.grading.IsInvariant C := by
    rw [hC]
    apply nbq_isInvariant_adjoin
    rintro x (⟨r, hr, rfl⟩ | hx)
    · exact Submodule.mem_iSup_of_mem 0
        (Submodule.mem_inf.2 ⟨map_mem_degree_zero F r, Algebra.subset_adjoin (Or.inl ⟨r, hr, rfl⟩)⟩)
    · have hle : (⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule Astar) ≤
          ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule
            (Algebra.adjoin k (F.embedding '' (R' : Set K) ∪ (Astar : Set L))) := by
        refine iSup_mono fun l => inf_le_inf_left _ ?_
        intro z hz
        exact Algebra.subset_adjoin (Or.inr hz)
      exact hle (hAinv hx)
  have hC0 : ∀ c ∈ C, c ∈ F.homogeneousPart 0 → ∃ x ∈ R', F.embedding x = c := by
    intro c hc hc0
    rw [hC] at hc
    have hspan := hSp Astar R' hAinv 0 c hc hc0
    have hsub : {x | ∃ r ∈ R', ∃ a ∈ Astar, a ∈ F.homogeneousPart 0 ∧ x = F.embedding r * a} ⊆
        ((Subalgebra.toSubmodule (Subalgebra.map F.embedding R')) : Set L) := by
      rintro x ⟨r, hr, a, ha, ha0, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hAstar0 a ha ha0
      exact Subalgebra.mem_map.2 ⟨r * y, R'.mul_mem hr hy, by rw [map_mul]⟩
    have hc' : c ∈ Subalgebra.map F.embedding R' := Submodule.span_le.2 hsub hspan
    obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hc'
    exact ⟨x, hx, hxe⟩
  obtain ⟨S, hSloc, hCS, hSdom⟩ := hL C R' hCinv hR'loc
    (fun x hx => by rw [hC]; exact Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)) hC0
  have hAstarC : Astar ≤ C := by
    rw [hC]
    intro z hz
    exact Algebra.subset_adjoin (Or.inr hz)
  have hA1S : A1 ≤ S := fun z hz => hCS (hAstarC (by rw [hAstar]; exact Algebra.subset_adjoin (Or.inl hz)))
  have huinvS : u⁻¹ ∈ S := hCS (hAstarC (by rw [hAstar]; exact Algebra.subset_adjoin (Or.inr rfl)))
  have hembRS : ∀ r ∈ R, F.embedding r ∈ S := fun r hr =>
    hCS (by rw [hC]; exact Algebra.subset_adjoin (Or.inl ⟨r, hdom.1 hr, rfl⟩))
  have hPS : Algebra.adjoin k (F.embedding '' (R : Set K) ∪ (A1 : Set L)) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro z (⟨r, hr, rfl⟩ | hz)
    · exact hembRS r hr
    · exact hA1S hz
  have huunitS : _root_.Desingularization.LogRegularModels.IsUnitIn S u := ⟨hPS hguR, hu0, huinvS⟩
  have hembunit : ∀ y : K, _root_.Desingularization.LogRegularModels.IsUnitIn (F.degreeZero S) y →
      _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding y) := by
    rintro y ⟨hy, hy0, hyi⟩
    exact ⟨hy, (map_ne_zero F.embedding).2 hy0, by rw [← map_inv₀]; exact hyi⟩
  have hembunit' : ∀ y : K, _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding y) →
      _root_.Desingularization.LogRegularModels.IsUnitIn (F.degreeZero S) y := by
    rintro y ⟨hy, hy0, hyi⟩
    refine ⟨hy, fun h => hy0 (by rw [h, map_zero]), ?_⟩
    show F.embedding y⁻¹ ∈ S
    rw [map_inv₀]
    exact hyi
  have hR'unitS : ∀ y : K, _root_.Desingularization.LogRegularModels.IsUnitIn R' y →
      _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding y) := fun y hy =>
    hembunit y ⟨hSdom.1 hy.1, hy.2.1, hSdom.1 hy.2.2⟩
  
  have : IsLocalRing S :=
    Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isLocalRing_of_isLocalSubalgebra hSloc
  obtain ⟨p1, hp1⟩ : ∃ p1 : Ideal A1, p1 = Ideal.comap (Subalgebra.inclusion hA1S) (IsLocalRing.maximalIdeal S) :=
    ⟨_, rfl⟩
  have hp1prime : p1.IsPrime := by rw [hp1]; infer_instance
  have hp1mem : ∀ a : A1, a ∈ p1 ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S (a : L) := by
    intro a
    rw [hp1, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, nbq_isUnit_iff]
    rfl
  have hunitS : ∀ b : A1, b ∉ p1 → _root_.Desingularization.LogRegularModels.IsUnitIn S (b : L) := by
    intro b hb
    by_contra h
    exact hb ((hp1mem b).2 h)
  obtain ⟨S1, hS1⟩ : ∃ S1 : Subalgebra k L, S1 = _root_.Desingularization.LogRegularModels.localizationAt A1 p1 :=
    ⟨_, rfl⟩
  have hS1spec : S1 ∈ _root_.Desingularization.LogRegularModels.spec A1 := ⟨p1, hp1prime, hS1⟩
  have hA1S1 : A1 ≤ S1 := by
    rw [hS1]
    exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt _ _
  have hS1dom : ∀ z ∈ S1, _root_.Desingularization.LogRegularModels.IsUnitIn S z →
      _root_.Desingularization.LogRegularModels.IsUnitIn S1 z := by
    intro z hz hzu
    rw [hS1] at hz ⊢
    obtain ⟨a, b, hb, rfl⟩ :=
      (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hp1prime).1 hz
    have hbS := hunitS b hb
    have haS := isUnitIn_mul hzu hbS
    rw [div_mul_cancel₀ _ hbS.2.1] at haS
    have ha1 : a ∉ p1 := fun h => (hp1mem a).1 h haS
    have hua := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff
      hp1prime a).2 ha1
    have hub := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff
      hp1prime b).2 hb
    rw [div_eq_mul_inv]
    exact isUnitIn_mul hua (isUnitIn_inv hub)
  have hS1Ba : S1 ∈ Ba := by
    rw [hBa]
    exact Set.mem_biUnion hA1 hS1spec
  
  have hS1side : S1 ∈ Bside := by
    rw [hside A1 hA1 S1 hS1spec]
    have hspan := hSp A1 R hA1inv (s * Nw) u hguR hu_hp
    by_contra hno
    have key : ∀ y ∈ Submodule.span k {x | ∃ r ∈ R, ∃ a ∈ A1, a ∈ F.homogeneousPart (s * Nw) ∧ x = F.embedding r * a},
        y ∈ S ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn S y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, hr, a, ha, hadeg, rfl⟩ := hx
        refine ⟨S.mul_mem (hembRS r hr) (hA1S ha), fun hun => ?_⟩
        have hr0 : F.embedding r ≠ 0 := fun h0 => hun.2.1 (by rw [h0, zero_mul])
        have ha0 : a ≠ 0 := fun h0 => hun.2.1 (by rw [h0, mul_zero])
        have haS : _root_.Desingularization.LogRegularModels.IsUnitIn S a := by
          refine ⟨hA1S ha, ha0, ?_⟩
          have : a⁻¹ = F.embedding r * (F.embedding r * a)⁻¹ := by
            rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
          rw [this]
          exact S.mul_mem (hembRS r hr) hun.2.2
        have ha1 : (⟨a, ha⟩ : A1) ∉ p1 := fun h => (hp1mem _).1 h haS
        have hu1 := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff
          hp1prime ⟨a, ha⟩).2 ha1
        rw [← hS1] at hu1
        exact hno ⟨a, ha, hu1, s * Nw, by rw [← mul_assoc, hss, one_mul]; exact hNwpos, hadeg⟩
      | zero => exact ⟨S.zero_mem, fun h => h.2.1 rfl⟩
      | add x y _ _ hx hy => exact ⟨S.add_mem hx.1 hy.1, not_isUnitIn_add hSloc hx.1 hx.2 hy.1 hy.2⟩
      | smul c x _ hx =>
        rw [Algebra.smul_def]
        refine ⟨S.mul_mem (S.algebraMap_mem c) hx.1, ?_⟩
        rw [mul_comm]
        exact not_isUnitIn_mul hx.1 hx.2 (S.algebraMap_mem c)
    exact (key u hspan).2 huunitS
  have hS1W : F.degreeZero S1 ∈ Wside := by
    rw [hBs] at hS1side
    obtain ⟨A'', hA'', hS1A''⟩ := Set.mem_iUnion₂.1 hS1side
    obtain ⟨hA''inv, hA''unit⟩ := hch' A'' hA''
    rw [hWs]
    exact Set.mem_biUnion hA'' (hQ A'' S1 hA''inv hA''unit hS1A'')
  
  have hRS1 : ∀ r ∈ R, F.embedding r ∈ S1 := by
    intro r hr
    obtain ⟨q, hq, hReq⟩ := id hRA1
    rw [hReq] at hr
    obtain ⟨α, β, hβ, rfl⟩ :=
      (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hq).1 hr
    have hβR : _root_.Desingularization.LogRegularModels.IsUnitIn R (β : K) := by
      rw [hReq]
      exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hq β).2 hβ
    have hβS : _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding β) :=
      hR'unitS _ ⟨hdom.1 hβR.1, hβR.2.1, hdom.1 hβR.2.2⟩
    have hβA1 : F.embedding (β : K) ∈ A1 := β.2
    have hαA1 : F.embedding (α : K) ∈ A1 := α.2
    have hβS1 := hS1dom _ (hA1S1 hβA1) hβS
    rw [map_div₀, div_eq_mul_inv]
    exact S1.mul_mem (hA1S1 hαA1) hβS1.2.2
  have hchartle : ∀ A2 ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A2) → A2 ≤ S1 := by
    intro A2 hA2 hRA2
    have h1 : F.degreeZero A2 ≤ F.degreeZero S1 := by
      obtain ⟨q, hq, hReq⟩ := hRA2
      intro z hz
      have hzR : z ∈ R := by
        rw [hReq]
        exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt _ _ hz
      exact hRS1 z hzR
    obtain ⟨q, hq, hS1eq⟩ := hsat A2 hA2 S1 hS1Ba h1
    rw [hS1eq]
    exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt _ _
  have hmono : ∀ f ∈ weightIdeal F charts (s * Nw) R, F.embedding f * F.gradingElement ^ (s * (Nw : ℤ)) ∈ S1 :=
    monomial_mem_of_mem_coefficients F (charts := charts) (s * Nw) hRS1 (fun A2 hA2 hRA2 => by
      rw [Algebra.adjoin_le_iff]
      rintro z (⟨r, hr, rfl⟩ | hz)
      · exact hRS1 r hr
      · exact hchartle A2 hA2 hRA2 hz)
  have hjg : _root_.Desingularization.LogRegularModels.IsUnitIn R' (j / g) := by
    have h := isUnitIn_inv hgunit
    rwa [inv_div] at h
  have hvS : _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ))) := by
    have h := isUnitIn_mul huunitS (hR'unitS _ hjg)
    have : u * F.embedding (j / g) = F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)) := by
      rw [hu, map_div₀]
      field_simp
    rwa [this] at h
  have hvS1 := hS1dom _ (hmono j hjJ) hvS
  have hj0' : F.embedding j ≠ 0 := (map_ne_zero F.embedding).2 hj0
  have hT0S1 : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' weightIdeal F charts (s * ↑Nw) R) ≤ F.degreeZero S1 := by
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hRS1 z hz
    · show F.embedding (f / j) ∈ S1
      have : F.embedding (f / j) = F.embedding f * F.gradingElement ^ (s * (Nw : ℤ)) *
          (F.embedding j * F.gradingElement ^ (s * (Nw : ℤ)))⁻¹ := by
        rw [map_div₀]
        field_simp
      rw [this]
      exact S1.mul_mem (hmono f hf) hvS1.2.2
  have hA'S1 : A' ≤ F.degreeZero S1 := by
    rw [hA']
    exact normalize_le_of_normal hT0S1 (normal_quotient F (normal_of_mem_spec hA1aff hS1spec))
  have hle1 : R' ≤ F.degreeZero S1 := by
    rw [hR'eq]
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hA'S1 hz
    · have hbR' : _root_.Desingularization.LogRegularModels.IsUnitIn R' (b : K) := by
        rw [hR'eq]
        exact (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp b).2 hb
      have hbS1 := hS1dom _ (hA'S1 b.2) (hR'unitS _ hbR')
      show F.embedding ((b : K)⁻¹) ∈ S1
      rw [map_inv₀]
      exact hbS1.2.2
  
  have hle2 : F.degreeZero S1 ≤ R' := by
    intro y hy
    have hy' : F.embedding y ∈ _root_.Desingularization.LogRegularModels.localizationAt A1 p1 := by
      rw [← hS1]
      exact hy
    obtain ⟨a, b, hb, hab⟩ :=
      (Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.mem_localizationAt_iff hp1prime).1 hy'
    obtain ⟨n, b1, hb1A, hb1deg, hb1p, hcA⟩ := exists_homogeneous_denominator F hA1inv a b hb hab
    have hb1S : _root_.Desingularization.LogRegularModels.IsUnitIn S b1 := hunitS ⟨b1, hb1A⟩ hb1p
    have hb10 : b1 ≠ 0 := hb1S.2.1
    obtain ⟨β, hβ⟩ := (nbq_mem_hp_iff F n b1).1 hb1deg
    obtain ⟨M, hM⟩ : ∃ M : ℕ, Nw = M + 1 := ⟨Nw - 1, by omega⟩
    have hexp : s * n * (s * (Nw : ℤ)) = n * ((M + 1 : ℕ) : ℤ) := by
      rw [hM]
      push_cast
      linear_combination (n * ((M : ℤ) + 1)) * hss
    have hNdeg : F.embedding y * b1 * b1 ^ M ∈ F.homogeneousPart ((s * n) * (s * Nw)) := by
      refine (nbq_mem_hp_iff F _ _).2 ⟨y * β * β ^ M, ?_⟩
      rw [hexp, zpow_mul, zpow_natCast, hβ]
      simp only [map_mul, map_pow]
      ring
    have hDdeg : b1 ^ (M + 1) ∈ F.homogeneousPart ((s * n) * (s * Nw)) := by
      refine (nbq_mem_hp_iff F _ _).2 ⟨β ^ (M + 1), ?_⟩
      rw [hexp, zpow_mul, zpow_natCast, hβ]
      simp only [map_pow]
      ring
    obtain ⟨x1, hx1, hx1e⟩ := hintR' (s * n) _ (A1.mul_mem hcA (A1.pow_mem hb1A M)) hNdeg
    obtain ⟨x2, hx2, hx2e⟩ := hintR' (s * n) _ (A1.pow_mem hb1A (M + 1)) hDdeg
    have hx2S : _root_.Desingularization.LogRegularModels.IsUnitIn S (F.embedding x2) := by
      rw [hx2e]
      exact isUnitIn_mul (isUnitIn_pow hb1S (M + 1)) (isUnitIn_zpow huunitS _)
    have hx2R' : _root_.Desingularization.LogRegularModels.IsUnitIn R' x2 :=
      isUnitIn_of_dominates hSdom hx2 (hembunit' x2 hx2S)
    have hyeq : y = x1 * x2⁻¹ := by
      apply hemb_inj
      rw [map_mul, map_inv₀, hx1e, hx2e]
      have hun : u ^ (-(s * n)) ≠ 0 := zpow_ne_zero _ hu0
      field_simp
      ring
    rw [hyeq]
    exact R'.mul_mem hx1 hx2R'.2.2
  have hR'S1 : R' = F.degreeZero S1 := le_antisymm hle1 hle2
  rw [hR'S1]
  exact hS1W

end Desingularization.WeakFactorization.QuotientsAsBlowups
