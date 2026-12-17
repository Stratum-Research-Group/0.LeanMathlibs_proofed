import Desingularization.FunctorialResolution.FormalTubes.CoverConditions
import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.KaehlerMinors
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

namespace FittingPrimes

open HahnNorm

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B}
  {A : Type u} [CommRing A] [Algebra k A]

noncomputable abbrev familyFittingIdeal (F : GenericallySmoothFamily k B) : Ideal B :=
  letI := polynomialAlgebraOf (k := k) F.parameter
  fittingIdeal B (KaehlerDifferential k[X] B) F.relativeDimension

theorem fittingIdeal_eq_sup_jacobianDets (E : EtaleCoordinateChart F A) {N : ℕ} (hN : F.fittingExponent < N) :
    familyFittingIdeal F = Ideal.span (E.restriction '' E.jacobianDets N) ⊔ Ideal.span {F.parameter ^ N} := by
  have h := fittingIdeal_kaehler_eq_jacobian_minors_mod_pow k B A F E N
  rw [Ideal.map_span] at h
  have hmem : F.parameter ^ N ∈ familyFittingIdeal F := by
    have he : F.parameter ^ F.fittingExponent ∈ familyFittingIdeal F := F.9
    rw [← Nat.sub_add_cancel hN.le, pow_add]
    exact Ideal.mul_mem_left _ _ he
  rw [← h]
  exact (sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).symm

theorem hahnNorm_pow {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) : hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, hahnNorm_one]
  | succ n ih => rw [pow_succ, hahnNorm_mul, ih, pow_succ]

theorem hahnNorm_le_of_mem_span {κ : Type u} [Field κ] [Algebra k κ] (η : B →ₐ[k] HahnRing κ) (S : Set B) (M : ℝ) (hM : 0 ≤ M)
    (hS : ∀ x ∈ S, hahnNorm (η x) ≤ M) {y : B} (hy : y ∈ Ideal.span S) : hahnNorm (η y) ≤ M := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => rw [map_zero, hahnNorm_zero]; exact hM
  | add x z _ _ hx hz => rw [map_add]; exact (hahnNorm_add_le_max _ _).trans (max_le hx hz)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, hahnNorm_mul]
    calc hahnNorm (η a) * hahnNorm (η x) ≤ 1 * M :=
          mul_le_mul (hahnNorm_le_one _) hx (hahnNorm_nonneg _) zero_le_one
      _ = M := one_mul M

end FittingPrimes

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees in
private lemma fittingChart_prime_aux {B : Type u} [CommRing B] (p : B) (Fitt : Ideal B) (D : Set B) {e N : ℕ}
    (heN : e < N) (hpe : p ^ e ∈ Fitt) (hFitt : Fitt = Ideal.span D ⊔ Ideal.span {p ^ N}) {j : B}
    (hj : j ∈ Ideal.span {p} * Fitt)
    (𝔭 : Ideal (normalizedBlowupChartSubalgebra (Ideal.span {p} * Fitt) j)) (h𝔭 : 𝔭.IsPrime)
    (hp : algebraMap B (normalizedBlowupChartSubalgebra (Ideal.span {p} * Fitt) j) p ∈ 𝔭) :
    ∃ δ ∈ D, ∃ hx : algebraMap B (Localization.Away j) (p * δ) * IsLocalization.Away.invSelf j ∈
        normalizedBlowupChartSubalgebra (Ideal.span {p} * Fitt) j,
      (⟨_, hx⟩ : normalizedBlowupChartSubalgebra (Ideal.span {p} * Fitt) j) ∉ 𝔭 := by
  classical
  have memS : ∀ x ∈ Ideal.span {p} * Fitt,
      algebraMap B (Localization.Away j) x * IsLocalization.Away.invSelf j ∈
        normalizedBlowupChartSubalgebra (Ideal.span {p} * Fitt) j := by
    intro x hx
    unfold normalizedBlowupChartSubalgebra
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (A := Localization.Away j) (x := (⟨_, Algebra.subset_adjoin ⟨x, hx, rfl⟩⟩ :
      Algebra.adjoin B {y : Localization.Away j | ∃ g ∈ Ideal.span {p} * Fitt,
        y = algebraMap B (Localization.Away j) g * IsLocalization.Away.invSelf j}))
  let s : ∀ x, x ∈ Ideal.span {p} * Fitt → normalizedBlowupChartSubalgebra (Ideal.span {p} * Fitt) j :=
    fun x hx => ⟨_, memS x hx⟩
  have s_val : ∀ x hx, (s x hx : Localization.Away j) =
      algebraMap B (Localization.Away j) x * IsLocalization.Away.invSelf j := fun _ _ => rfl
  have hpf : ∀ f ∈ Fitt, p * f ∈ Ideal.span {p} * Fitt :=
    fun f hf => Ideal.mul_mem_mul (Ideal.mem_span_singleton_self p) hf
  by_contra hcon
  push_neg at hcon
  let P : Ideal B :=
    { carrier := {f | ∃ h : p * f ∈ Ideal.span {p} * Fitt, s (p * f) h ∈ 𝔭}
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        have hab : p * (a + b) ∈ Ideal.span {p} * Fitt := by
          rw [mul_add]; exact Ideal.add_mem _ ha hb
        refine ⟨hab, ?_⟩
        have : s (p * (a + b)) hab = s (p * a) ha + s (p * b) hb := by
          apply Subtype.ext
          rw [Subalgebra.coe_add, s_val _ hab, s_val _ ha, s_val _ hb, mul_add, map_add, add_mul]
        rw [this]
        exact 𝔭.add_mem ha' hb'
      zero_mem' := by
        have h0 : p * 0 ∈ Ideal.span {p} * Fitt := by rw [mul_zero]; exact Ideal.zero_mem _
        refine ⟨h0, ?_⟩
        have : s (p * 0) h0 = 0 := by
          apply Subtype.ext
          rw [s_val _ h0, mul_zero, map_zero, zero_mul]
          rfl
        rw [this]
        exact 𝔭.zero_mem
      smul_mem' := by
        rintro c a ⟨ha, ha'⟩
        have hca : p * (c • a) = c * (p * a) := by rw [smul_eq_mul]; ring
        have hmem : p * (c • a) ∈ Ideal.span {p} * Fitt := by
          rw [hca]; exact Ideal.mul_mem_left _ c ha
        refine ⟨hmem, ?_⟩
        have : s (p * (c • a)) hmem = algebraMap B _ c * s (p * a) ha := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, s_val _ hmem, s_val _ ha, hca, map_mul, mul_assoc]
          rfl
        rw [this]
        exact 𝔭.mul_mem_left _ ha' }
  have hD : D ⊆ P := by
    intro δ hδ
    have h1 : δ ∈ Fitt := by rw [hFitt]; exact Ideal.mem_sup_left (Ideal.subset_span hδ)
    exact ⟨hpf δ h1, hcon δ hδ (memS _ (hpf δ h1))⟩
  have hPN : p ^ N ∈ P := by
    have hpe1 : p * p ^ e ∈ Ideal.span {p} * Fitt := hpf _ hpe
    have hpN : p * p ^ N ∈ Ideal.span {p} * Fitt := by
      apply hpf
      rw [hFitt]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    refine ⟨hpN, ?_⟩
    have heq : p * p ^ N = p ^ (N - e) * (p * p ^ e) := by
      rw [← mul_assoc, mul_comm (p ^ (N - e)) p, mul_assoc, ← pow_add, Nat.sub_add_cancel heN.le]
    have : s (p * p ^ N) hpN = algebraMap B _ (p ^ (N - e)) * s (p * p ^ e) hpe1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, s_val _ hpN, s_val _ hpe1, heq, map_mul, mul_assoc]
      rfl
    rw [this]
    apply 𝔭.mul_mem_right
    rw [map_pow]
    exact 𝔭.pow_mem_of_mem hp _ (Nat.sub_pos_of_lt heN)
  have hFP : Fitt ≤ P :=
    hFitt.le.trans (sup_le (Ideal.span_le.mpr hD) ((Ideal.span_singleton_le_iff_mem _).mpr hPN))
  obtain ⟨f, hf, hfj⟩ := Ideal.mem_span_singleton_mul.mp hj
  obtain ⟨hpf', hmem⟩ := hFP hf
  apply h𝔭.ne_top
  rw [Ideal.eq_top_iff_one]
  have h1 : s (p * f) hpf' = 1 := by
    apply Subtype.ext
    rw [s_val _ hpf', hfj, IsLocalization.Away.mul_invSelf]
    rfl
  rwa [h1] at hmem

open FittingPrimes in
theorem fittingChart_primes_covered : FittingChartPrimesCovered.{u} := by
  intro k B A _ _ _ _ _ F E N hN j hj 𝔭 h𝔭 hp
  have hpe : F.parameter ^ F.fittingExponent ∈ familyFittingIdeal F := F.9
  obtain ⟨δ, ⟨a, ⟨g, hg, J, rfl⟩, rfl⟩, hx, hnot⟩ :=
    fittingChart_prime_aux F.parameter (familyFittingIdeal F) _ hN hpe
      (fittingIdeal_eq_sup_jacobianDets E hN) hj 𝔭 h𝔭 hp
  exact ⟨g, J, hg, hx, hnot⟩

end Desingularization.FunctorialResolution.FormalTubes
