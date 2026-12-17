import Desingularization.WeakFactorization.QuotientsAsBlowups.AdjoinFractionForm
import Desingularization.WeakFactorization.InvariantCharts.QuotientCharts
import Desingularization.WeakFactorization.InvariantCharts.HomogenizedIdeals
import Desingularization.WeakFactorization.Cobordism.DegreeCharts.RatiosAndLocalization
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem isUnitIn_pow {R : Subalgebra k L} {x : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : ∀ n : ℕ, _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨h1, h2, h3⟩ := hx
  intro n
  refine ⟨R.pow_mem h1 n, pow_ne_zero n h2, ?_⟩
  rw [← inv_pow]
  exact R.pow_mem h3 n

theorem isUnitIn_inv {R : Subalgebra k L} {x : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : _root_.Desingularization.LogRegularModels.IsUnitIn R x⁻¹ := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at *
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨h3, inv_ne_zero h2, ?_⟩
  rw [inv_inv]
  exact h1

theorem isUnitIn_zpow {R : Subalgebra k L} {x : L} (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R x) : ∀ n : ℤ, _root_.Desingularization.LogRegularModels.IsUnitIn R (x ^ n) := by
  intro n
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow hx m
  | negSucc m =>
    rw [zpow_negSucc]
    exact isUnitIn_inv (isUnitIn_pow hx (m + 1))

theorem isIntegral_map_of_quotient (F : GradedExtension k K L) {R : Subalgebra k L} {x : K} (h : IsIntegral (F.degreeZero R) x) : IsIntegral R (F.embedding x) := by
  let φ : F.degreeZero R →+* R :=
    ((F.embedding.comp (F.degreeZero R).val).codRestrict R (fun y => y.2)).toRingHom
  have key := IsIntegral.map_of_comp_eq φ F.embedding.toRingHom (by ext y; rfl) h
  exact key

theorem normal_quotient (F : GradedExtension k K L) {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (F.degreeZero R) := by
  intro x hx
  exact hR _ (isIntegral_map_of_quotient F hx)

private theorem ne_zero_of_not_mem_localizing_ideal {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : M) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]
  exact p.zero_mem

private theorem one_not_mem_prime {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M} {p : Ideal A} [hp : p.IsPrime] : (1 : A) ∉ p :=
  fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)

private theorem exists_mul_mem_of_mem_localizationAt {M : Type u} [Field M] [Algebra k M] {A : Subalgebra k M} {p : Ideal A} [hp : p.IsPrime] {r : M}
    (hr : r ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) : ∃ σ : A, σ ∉ p ∧ (σ : M) * r ∈ A := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, one_not_mem_prime, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      rw [mul_inv_cancel₀ (ne_zero_of_not_mem_localizing_ideal hb)]
      exact A.one_mem
  | algebraMap c => exact ⟨1, one_not_mem_prime, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσx⟩ := hx
    obtain ⟨τ, hτ, hτy⟩ := hy
    refine ⟨σ * τ, fun h => (hp.mem_or_mem h).elim hσ hτ, ?_⟩
    have e : ((σ * τ : A) : M) * (x + y) = (τ : M) * ((σ : M) * x) + (σ : M) * ((τ : M) * y) := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem τ.2 hσx) (A.mul_mem σ.2 hτy)
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσx⟩ := hx
    obtain ⟨τ, hτ, hτy⟩ := hy
    refine ⟨σ * τ, fun h => (hp.mem_or_mem h).elim hσ hτ, ?_⟩
    have e : ((σ * τ : A) : M) * (x * y) = ((σ : M) * x) * ((τ : M) * y) := by
      push_cast; ring
    rw [e]
    exact A.mul_mem hσx hτy

theorem normal_of_mem_spec {A R : Subalgebra k L} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R := by
  obtain ⟨_, _, hAn⟩ := hA
  obtain ⟨p, hp, rfl⟩ := hR
  intro x hx
  have hle : A ≤ _root_.Desingularization.LogRegularModels.localizationAt A p := fun y hy => by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hy)
  let _ : Algebra A (_root_.Desingularization.LogRegularModels.localizationAt A p) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have _ : IsScalarTower A (_root_.Desingularization.LogRegularModels.localizationAt A p) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : IsLocalization p.primeCompl (_root_.Desingularization.LogRegularModels.localizationAt A p) := by
    refine ⟨fun y => ?_, fun z => ?_, fun {y z} h => ?_⟩
    · have hne : ((y : A) : L) ≠ 0 := ne_zero_of_not_mem_localizing_ideal y.2
      have hmem : ((y : A) : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
        unfold _root_.Desingularization.LogRegularModels.localizationAt
        exact Algebra.subset_adjoin (Or.inr ⟨y, y.2, rfl⟩)
      exact isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (by
        change ((y : A) : L) * ((y : A) : L)⁻¹ = 1
        exact mul_inv_cancel₀ hne)⟩
    · obtain ⟨σ, hσ, hσz⟩ := exists_mul_mem_of_mem_localizationAt z.2
      refine ⟨(⟨_, hσz⟩, ⟨σ, hσ⟩), Subtype.ext ?_⟩
      change (z : L) * (σ : L) = (σ : L) * z
      ring
    · have h' := congrArg (fun w : (_root_.Desingularization.LogRegularModels.localizationAt A p) => (w : L)) h
      refine ⟨1, ?_⟩
      rw [Subtype.ext (show (y : L) = z from h')]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  have hm' : ((m : A) : L) * x ∈ A := hAn _ hm
  have hne : ((m : A) : L) ≠ 0 := ne_zero_of_not_mem_localizing_ideal m.2
  have hinv : ((m : A) : L)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt A p := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨m, m.2, rfl⟩)
  have := (_root_.Desingularization.LogRegularModels.localizationAt A p).mul_mem hinv (hle hm')
  rwa [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this

theorem normalize_le_of_normal {T0 R : Subalgebra k K} (h : T0 ≤ R) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) : Desingularization.LogRegularModels.normalization T0 ≤ R := by
  unfold _root_.Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact hR x (IsIntegral.map_of_comp_eq (Subalgebra.inclusion h).toRingHom (RingHom.id K) (by ext; rfl) hx)

theorem mem_normalize_of_isIntegral {T0 : Subalgebra k K} {x : K} (h : IsIntegral T0 x) : x ∈ Desingularization.LogRegularModels.normalization T0 := by
  unfold _root_.Desingularization.LogRegularModels.normalization
  exact Algebra.subset_adjoin h

theorem mul_mul_inv_eq_div {a b m : L} (hm : m ≠ 0) : a * m * (b * m)⁻¹ = a / b := by
  rw [mul_inv, div_eq_mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hm, mul_one]

private theorem exists_embedding_mul_mem_of_mem_adjoin (F : GradedExtension k K L) {A : Subalgebra k L} {p : Ideal (F.degreeZero A)} [hp : p.IsPrime] {c : L}
    (hc : c ∈ Algebra.adjoin k ((F.embedding '' (_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p : Set K)) ∪ (A : Set L))) :
    ∃ σ : F.degreeZero A, σ ∉ p ∧ F.embedding (σ : K) * c ∈ A := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · obtain ⟨σ, hσ, hσr⟩ := exists_mul_mem_of_mem_localizationAt hr
      refine ⟨σ, hσ, ?_⟩
      rw [← map_mul]
      exact hσr
    · exact ⟨1, one_not_mem_prime, by simpa using hx⟩
  | algebraMap c => exact ⟨1, one_not_mem_prime, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσx⟩ := hx
    obtain ⟨τ, hτ, hτy⟩ := hy
    refine ⟨σ * τ, fun h => (hp.mem_or_mem h).elim hσ hτ, ?_⟩
    have hσA : F.embedding (σ : K) ∈ A := σ.2
    have hτA : F.embedding (τ : K) ∈ A := τ.2
    have e : F.embedding ((σ * τ : F.degreeZero A) : K) * (x + y) =
        F.embedding (τ : K) * (F.embedding (σ : K) * x) + F.embedding (σ : K) * (F.embedding (τ : K) * y) := by
      push_cast; rw [map_mul]; ring
    rw [e]
    exact A.add_mem (A.mul_mem hτA hσx) (A.mul_mem hσA hτy)
  | mul x y _ _ hx hy =>
    obtain ⟨σ, hσ, hσx⟩ := hx
    obtain ⟨τ, hτ, hτy⟩ := hy
    refine ⟨σ * τ, fun h => (hp.mem_or_mem h).elim hσ hτ, ?_⟩
    have e : F.embedding ((σ * τ : F.degreeZero A) : K) * (x * y) =
        (F.embedding (σ : K) * x) * (F.embedding (τ : K) * y) := by
      push_cast; rw [map_mul]; ring
    rw [e]
    exact A.mul_mem hσx hτy

theorem exists_preimage_of_deg_zero (F : GradedExtension k K L) {A : Subalgebra k L} {R0 : Subalgebra k K} (hR0 : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) {c : L}
    (hc : c ∈ Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A : Set L))) (h0 : c ∈ F.homogeneousPart 0) : ∃ r ∈ R0, F.embedding r = c := by
  obtain ⟨p, hp, rfl⟩ := hR0
  obtain ⟨σ, hσ, hσc⟩ := exists_embedding_mul_mem_of_mem_adjoin F hc
  obtain ⟨g, rfl⟩ : ∃ g, c = F.embedding g := by
    obtain ⟨g, hg⟩ := (F.mem_grading_iff 0 c).mp h0
    exact ⟨g, by rw [hg, zpow_zero, mul_one]⟩
  refine ⟨g, ?_, rfl⟩
  have hne : (σ : K) ≠ 0 := ne_zero_of_not_mem_localizing_ideal hσ
  have h1 : (σ : K)⁻¹ ∈ _root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p := by
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inr ⟨σ, hσ, rfl⟩)
  have h2 : (σ : K) * g ∈ _root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p := by
    have hm : (σ : K) * g ∈ F.degreeZero A := by
      change F.embedding ((σ : K) * g) ∈ A
      rw [map_mul]
      exact hσc
    unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Algebra.subset_adjoin (Or.inl hm)
  have := (_root_.Desingularization.LogRegularModels.localizationAt (F.degreeZero A) p).mul_mem h1 h2
  rwa [← mul_assoc, inv_mul_cancel₀ hne, one_mul] at this

end Desingularization.WeakFactorization.QuotientsAsBlowups
