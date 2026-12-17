import Desingularization.WeakFactorization.InvariantCharts.QuotientCharts
import Desingularization.WeakFactorization.InvariantCharts.TupleMonomials
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)

def adjoinQuotients (R : Subalgebra k K) (J : Set K) (t : K) : Subalgebra k K := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / t) '' J)

theorem le_of_mem_spec {V R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) : V ≤ R := by
  have hR' : ∃ p : Ideal V, p.IsPrime ∧ R = Desingularization.LogRegularModels.localizationAt V p := hR
  obtain ⟨p, -, rfl⟩ := hR'
  intro x hx
  unfold Desingularization.LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

def chartAlgebraUnnormalized (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (h : L) : Subalgebra k L :=
  Algebra.adjoin k ((V.map F.embedding : Set L) ∪ (fun f => f / h) '' homogeneousSections F.embedding F.gradingElement V E n d)

def IsMonomialQuotient (V R : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d e : ℕ) (t : K) (m : L) : Prop :=
  ∃ (r : ℕ) (v : K) (f : Fin r → K) (es : Fin r → ℕ), v ∈ V ∧ (∀ i, f i ∈ coefficientPower E n d (es i) R) ∧
    m = F.embedding (v * (∏ i, f i) / t ^ r) * F.gradingElement ^ (((∑ i, es i : ℕ) : ℤ) - ((r * e : ℕ) : ℤ))

theorem isMonomialQuotient_of_mem_closure {V R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {t : K} {h : L}
    (hh : h = F.embedding t * F.gradingElement ^ e) {m : L}
    (hm : m ∈ Submonoid.closure ((V.map F.embedding : Set L) ∪ (fun f => f / h) '' homogeneousSections F.embedding F.gradingElement V E n d)) :
    IsMonomialQuotient F V R E n d e t m := by
  have hz : F.gradingElement ≠ 0 := parameter_ne_zero F
  induction hm using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨f, hf, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := hx
      exact ⟨0, v, Fin.elim0, Fin.elim0, hv, fun i => i.elim0, by simp⟩
    · obtain ⟨e', -, g, hg, rfl⟩ := hf
      refine ⟨1, 1, fun _ => g, fun _ => e', V.one_mem, fun _ => hg.2 R hR, ?_⟩
      rw [hh]
      simp only [Finset.univ_unique, Finset.prod_const, Finset.card_singleton, Finset.sum_const,
        pow_one, one_mul, one_smul, Nat.cast_mul, Nat.cast_one]
      rw [map_div₀, zpow_sub₀ hz, zpow_natCast, zpow_natCast, mul_div_mul_comm]
  | one => exact ⟨0, 1, Fin.elim0, Fin.elim0, V.one_mem, fun i => i.elim0, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨r₁, v₁, f₁, es₁, hv₁, hf₁, rfl⟩ := ihx
    obtain ⟨r₂, v₂, f₂, es₂, hv₂, hf₂, rfl⟩ := ihy
    refine ⟨r₁ + r₂, v₁ * v₂, Fin.append f₁ f₂, Fin.append es₁ es₂, V.mul_mem hv₁ hv₂, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa only [Fin.append_left] using hf₁ i
      · simpa only [Fin.append_right] using hf₂ i
    · rw [Fin.prod_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have hexp : ((((∑ i, es₁ i) + ∑ i, es₂ i : ℕ)) : ℤ) - (((r₁ + r₂) * e : ℕ) : ℤ) =
          (((∑ i, es₁ i : ℕ) : ℤ) - ((r₁ * e : ℕ) : ℤ)) + (((∑ i, es₂ i : ℕ) : ℤ) - ((r₂ * e : ℕ) : ℤ)) := by
        push_cast; ring
      rw [hexp, zpow_add₀ hz, pow_add]
      simp only [map_mul, map_div₀, map_pow]
      ring

theorem div_pow_mem_adjoinQuotients {R : Subalgebra k K} {J : Set K} {t : K} (r : ℕ) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ J) ∧ f = ∏ i, y i}) : x / t ^ r ∈ adjoinQuotients R J t := by
  have hx' : x ∈ Submodule.span R {f | ∃ y : Fin r → K, (∀ i, y i ∈ J) ∧ f = ∏ i, y i} := hx
  clear hx
  unfold adjoinQuotients
  induction hx' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hyJ, rfl⟩ := hy
    rw [show t ^ r = ∏ _i : Fin r, t by simp, ← Finset.prod_div_distrib]
    exact Subalgebra.prod_mem _ fun i _ => Algebra.subset_adjoin (Set.mem_union_right _ ⟨y i, hyJ i, rfl⟩)
  | zero => rw [zero_div]; exact Subalgebra.zero_mem _
  | add a b _ _ ha hb => rw [add_div]; exact Subalgebra.add_mem _ ha hb
  | smul c a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ c.2)) ha

theorem quotient_chartAlgebraUnnormalized_le_adjoinQuotients {V R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {t : K} {h : L}
    (hh : h = F.embedding t * F.gradingElement ^ e)
    (hver : ∀ (r : ℕ) (x : K), x ∈ coefficientPower E n (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower E n d e R) ∧ f = ∏ i, y i}) :
    F.degreeZero (chartAlgebraUnnormalized F V E n d h) ≤ adjoinQuotients R (coefficientPower E n d e R) t := by
  classical
  have hVR := le_of_mem_spec hR
  let Φ : (ℤ →₀ K) →ₗ[k] L := Finsupp.lsum k
    (fun w => (LinearMap.mulRight k (F.gradingElement ^ w)).comp F.embedding.toLinearMap)
  have hΦs : ∀ w c, Φ (Finsupp.single w c) = F.embedding c * F.gradingElement ^ w := by
    intro w c; simp [Φ]
  have key : ∀ y ∈ chartAlgebraUnnormalized F V E n d h,
      ∃ b : ℤ →₀ K, b 0 ∈ adjoinQuotients R (coefficientPower E n d e R) t ∧ Φ b = y := by
    intro y hy
    unfold chartAlgebraUnnormalized at hy
    have hy' : y ∈ Submodule.span k (Submonoid.closure ((V.map F.embedding : Set L) ∪
        (fun f => f / h) '' homogeneousSections F.embedding F.gradingElement V E n d) : Set L) := by
      rw [← Algebra.adjoin_eq_span]; exact hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨r, v, f, es, hv, hf, rfl⟩ := isMonomialQuotient_of_mem_closure F hR hh hm
      refine ⟨Finsupp.single _ (v * (∏ i, f i) / t ^ r), ?_, hΦs _ _⟩
      rw [Finsupp.single_apply]
      split_ifs with hw
      · have hes : ∑ i, es i = r * e := by omega
        have hprod := prod_mem_coeffPower r es f hf
        rw [hes] at hprod
        have hq := div_pow_mem_adjoinQuotients (t := t) r (hver r _ hprod)
        rw [mul_div_assoc]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ (hVR hv))) hq
      · exact Subalgebra.zero_mem _
    | zero => exact ⟨0, by simpa using Subalgebra.zero_mem _, map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨ba, ha0, rfl⟩ := ha
      obtain ⟨bb, hb0, rfl⟩ := hb
      exact ⟨ba + bb, by simpa using Subalgebra.add_mem _ ha0 hb0, map_add _ _ _⟩
    | smul c a _ ha =>
      obtain ⟨ba, ha0, rfl⟩ := ha
      exact ⟨c • ba, by simpa using Subalgebra.smul_mem _ ha0 c, map_smul _ _ _⟩
  have key2 : ∀ b : ℤ →₀ K, Φ b - F.embedding (b 0) ∈ nonzeroDegrees F := by
    intro b
    refine Finsupp.induction_linear b ?_ ?_ ?_
    · simp
    · intro f g hf hg
      have hfg := Submodule.add_mem _ hf hg
      convert hfg using 1
      simp only [map_add, Finsupp.add_apply]
      abel
    · intro w c
      rw [hΦs, Finsupp.single_apply]
      split_ifs with hw
      · subst hw; simp
      · rw [map_zero, sub_zero]
        exact mem_nonzeroDegrees F hw (monomial_mem_deg F c w)
  intro x hx
  have hx' : F.embedding x ∈ chartAlgebraUnnormalized F V E n d h := hx
  obtain ⟨b, hb0, hb⟩ := key _ hx'
  have h2 := key2 b
  rw [hb] at h2
  have h3 : F.embedding x - F.embedding (b 0) ∈ F.homogeneousPart 0 :=
    Submodule.sub_mem _ (map_mem_deg_zero F x) (map_mem_deg_zero F _)
  have h4 := eq_zero_of_mem_nonzeroDegrees F h3 h2
  have hxb : x = b 0 := F.embedding.toRingHom.injective (sub_eq_zero.mp h4)
  rw [hxb]
  exact hb0

theorem isGraded_chartAlgebraUnnormalized (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {V : Subalgebra k K} {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ} {t : K} {h : L}
    (hh : h = F.embedding t * F.gradingElement ^ e) : F.grading.IsInvariant (chartAlgebraUnnormalized F V E n d h) := by
  have hR0 : Desingularization.LogRegularModels.localizationAt V ⊥ ∈ _root_.Desingularization.LogRegularModels.spec V :=
    ⟨⊥, Ideal.isPrime_bot, rfl⟩
  unfold Desingularization.LogRegularModels.TorusGrading.IsInvariant
  intro y hy
  have hy' : y ∈ Submodule.span k (Submonoid.closure ((V.map F.embedding : Set L) ∪
      (fun f => f / h) '' homogeneousSections F.embedding F.gradingElement V E n d) : Set L) := by
    rw [← Algebra.adjoin_eq_span]; exact hy
  refine Submodule.span_le.mpr ?_ hy'
  intro m hm
  have hmA : m ∈ chartAlgebraUnnormalized F V E n d h :=
    (Submonoid.closure_le (S := (chartAlgebraUnnormalized F V E n d h).toSubmonoid)).mpr
      Algebra.subset_adjoin hm
  obtain ⟨r, v, f, es, -, -, hmeq⟩ := isMonomialQuotient_of_mem_closure F hR0 hh (e := e) (t := t) hm
  have hdeg : m ∈ F.grading.pc (fun _ => ((∑ i, es i : ℕ) : ℤ) - ((r * e : ℕ) : ℤ)) := by
    rw [component_eq_deg, hmeq]
    exact monomial_mem_deg F _ _
  exact (le_iSup (fun l => F.grading.pc l ⊓ Subalgebra.toSubmodule (chartAlgebraUnnormalized F V E n d h)) _)
    ⟨hdeg, hmA⟩

theorem quotient_chartAlgebra_le_normalize_adjoinQuotients (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {V R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) {E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {n d e : ℕ}
    {t : K} {h : L} (hh : h = F.embedding t * F.gradingElement ^ e)
    (hver : ∀ (r : ℕ) (x : K), x ∈ coefficientPower E n (r * d) (r * e) R →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ y : Fin r → K, (∀ i, y i ∈ coefficientPower E n d e R) ∧ f = ∏ i, y i}) :
    F.degreeZero (chartAlgebra F.embedding F.gradingElement V E n d h) ≤ Desingularization.LogRegularModels.normalization (adjoinQuotients R (coefficientPower E n d e R) t) := by
  intro x hx
  have hA : F.grading.IsInvariant (chartAlgebraUnnormalized F V E n d h) :=
    isGraded_chartAlgebraUnnormalized F hG hh
  have hx' : F.embedding x ∈ Desingularization.LogRegularModels.normalization (chartAlgebraUnnormalized F V E n d h) := hx
  have hle : Desingularization.LogRegularModels.normalization (chartAlgebraUnnormalized F V E n d h) ≤
      (integralClosure (chartAlgebraUnnormalized F V E n d h) L).restrictScalars k :=
    Algebra.adjoin_le fun y hy => (mem_integralClosure_iff _ _).mpr hy
  have hint : IsIntegral (chartAlgebraUnnormalized F V E n d h) (F.embedding x) :=
    (mem_integralClosure_iff _ _).mp (hle hx')
  have h1 := isIntegral_comap_of_isIntegral F hG hA hint
  have hsub := quotient_chartAlgebraUnnormalized_le_adjoinQuotients F hR hh hver
  letI : Algebra ((chartAlgebraUnnormalized F V E n d h).comap F.embedding)
      (adjoinQuotients R (coefficientPower E n d e R) t) := (Subalgebra.inclusion hsub).toRingHom.toAlgebra
  haveI : IsScalarTower ((chartAlgebraUnnormalized F V E n d h).comap F.embedding)
      (adjoinQuotients R (coefficientPower E n d e R) t) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : IsIntegral (adjoinQuotients R (coefficientPower E n d e R) t) x := h1.tower_top
  unfold Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin h2

end Desingularization.WeakFactorization.InvariantCharts
