import Desingularization.FunctorialResolution.JetTubes.JetSetup.AmbientEvaluation
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace TruncatedLifts

variable {κ : Type u} [Field κ]

lemma isUnit_of_isUnit_mk {t : HahnRing κ} (ht1 : hahnNorm t < 1) {n : ℕ} (hn0 : n ≠ 0) {a : HahnRing κ}
    (h : IsUnit (Ideal.Quotient.mk (Ideal.span {t ^ n}) a)) : IsUnit a := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : HahnRing κ ⧸ Ideal.span {t ^ n})
  have h1 : Ideal.Quotient.mk (Ideal.span {t ^ n}) (a * b) = Ideal.Quotient.mk (Ideal.span {t ^ n}) 1 := by
    rw [map_mul, hb, ← hu, Units.mul_inv, map_one]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  obtain ⟨c, hc⟩ := h1
  have htn : hahnNorm (t ^ n) < 1 := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [pow_succ, HahnNorm.hahnNorm_mul]
    calc hahnNorm (t ^ n') * hahnNorm t ≤ 1 * hahnNorm t :=
          mul_le_mul_of_nonneg_right (HahnNorm.hahnNorm_le_one _) (HahnNorm.hahnNorm_nonneg _)
      _ < 1 := by simpa using ht1
  have hnc : hahnNorm (t ^ n * c) < 1 := by
    rw [HahnNorm.hahnNorm_mul]
    calc hahnNorm (t ^ n) * hahnNorm c ≤ hahnNorm (t ^ n) * 1 :=
          mul_le_mul_of_nonneg_left (HahnNorm.hahnNorm_le_one _) (HahnNorm.hahnNorm_nonneg _)
      _ < 1 := by simpa using htn
  have hab : hahnNorm (a * b) = 1 := by
    have h2 : (1 : HahnRing κ) = a * b + -(t ^ n * c) := by rw [← hc]; ring
    have h3 := HahnNorm.hahnNorm_add_le_max (a * b) (-(t ^ n * c))
    rw [← h2, HahnNorm.hahnNorm_one, HahnNorm.hahnNorm_neg] at h3
    have h4 := HahnNorm.hahnNorm_le_one (a * b)
    rcases le_max_iff.mp h3 with h5 | h5 <;> linarith
  rw [HahnNorm.hahnNorm_mul] at hab
  have ha := HahnNorm.hahnNorm_le_one a
  have ha0 := HahnNorm.hahnNorm_nonneg a
  have hb1 := HahnNorm.hahnNorm_le_one b
  rw [HahnNorm.isUnit_iff_hahnNorm_eq_one]
  exact le_antisymm ha (by nlinarith)

end TruncatedLifts

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

section

variable {a' b' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (a' + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, b' + 1))

lemma generator_shift_mul {n n' : ℕ} {x : K} (h : x ∈ Q.piece (n, n' + 1)) :
    Q.generator (Q.piece_step n n' h) * Q.generator h₂ = Q.generator h * Q.generator (Q.piece_step 0 b' h₂) := by
  apply Subtype.ext
  simp only [MulMemClass.coe_mul, BigradedData.generator, bigradedMonomial,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  ext <;> simp
  omega

lemma chartParameter_mul :
    Q.chartParameter h₁ h₂ * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 b' h₂)) := by
  calc Q.chartParameter h₁ h₂ * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂)
      = algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 b' h₂)) *
          (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) *
            IsLocalization.Away.invSelf (Q.generator h₁ * Q.generator h₂)) := by
        simp only [BigradedData.chartParameter, map_mul]; ring
    _ = _ := by rw [IsLocalization.Away.mul_invSelf, mul_one]

def pointOfChart {Λ : Type u} [CommRing Λ] (f : Q.Chart h₁ h₂ →+* Λ) : Q.FibrePoint Λ where
  eval := f.comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))
  eval_spec := ⟨a', b', m₁, m₂, h₁, h₂, by
    simp only [RingHom.comp_apply]
    rw [← map_mul f, ← map_mul (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))]
    exact (IsLocalization.Away.algebraMap_isUnit (Q.generator h₁ * Q.generator h₂)).map f⟩

lemma pointOfChart_eval {Λ : Type u} [CommRing Λ] (f : Q.Chart h₁ h₂ →+* Λ) (s : Q.bigradedAlgebra) :
    (pointOfChart h₁ h₂ f).eval s = f (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s) := rfl

lemma pointOfChart_isParameter {Λ : Type u} [CommRing Λ] (f : Q.Chart h₁ h₂ →+* Λ) (t : Λ) (hT : f (Q.chartParameter h₁ h₂) = t) :
    (pointOfChart h₁ h₂ f).HasParameter t := by
  intro n n' m h
  rw [pointOfChart_eval, pointOfChart_eval, ← hT, ← map_mul]
  congr 1
  have hu : IsUnit (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₂)) :=
    isUnit_of_mul_isUnit_right (by
      rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (Q.generator h₁ * Q.generator h₂))
  apply hu.mul_right_cancel
  rw [mul_right_comm, chartParameter_mul, ← map_mul, ← map_mul, generator_shift_mul h₂ h]
  exact congrArg (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂)) (mul_comm _ _)

end

def chartEvaluation (i j : Fin S.jetData.rank) {κ : Type u} [Field κ] [Algebra k κ] (σ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ) (t : HahnRing κ)
    (x : Fin S.jetData.rank → HahnRing κ) (hu : IsUnit (x i * x j)) : S.TubeRing i j →ₐ[k] HahnRing κ where
  toRingHom := IsLocalization.Away.lift (S := S.TubeRing i j) (g := S.ambientEvaluation σ'.toRingHom t x)
    (MvPolynomial.X (some i) * MvPolynomial.X (some j)) (by simpa [ambientEvaluation] using hu)
  commutes' c := by
    show IsLocalization.Away.lift (S := S.TubeRing i j) (g := S.ambientEvaluation σ'.toRingHom t x) _ _
      (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C (algebraMap k (powerSubalgebra k Q.baseIdeal q) c))) =
        algebraMap k (HahnRing κ) c
    rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [ambientEvaluation]

lemma chartEvaluation_algebraMap (i j : Fin S.jetData.rank) {κ : Type u} [Field κ] [Algebra k κ] (σ' : powerSubalgebra k Q.baseIdeal q →ₐ[k] HahnRing κ) (t : HahnRing κ)
    (x : Fin S.jetData.rank → HahnRing κ) (hu : IsUnit (x i * x j)) (z : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) :
    S.chartEvaluation i j σ' t x hu (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) z) = S.ambientEvaluation σ'.toRingHom t x z := by
  show IsLocalization.Away.lift (S := S.TubeRing i j) (g := S.ambientEvaluation σ'.toRingHom t x)
    (MvPolynomial.X (some i) * MvPolynomial.X (some j)) (by simpa [ambientEvaluation] using hu)
    (algebraMap _ (S.TubeRing i j) z) = _
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
