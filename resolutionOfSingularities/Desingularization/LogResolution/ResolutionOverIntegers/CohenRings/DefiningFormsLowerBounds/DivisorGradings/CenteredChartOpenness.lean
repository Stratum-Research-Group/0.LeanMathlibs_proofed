import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.AffineChartEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction MvPolynomial
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound (exists_exp_neg_nat_lt isOpen_setOf_idealNorm_lt)

universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem isCenteredInChart_of_isUnitIn_div (S : EmbeddedPointData Λ p e t) {w₀ : LocalSeminorm Λ S.K} {a b : Fin (S.N + 1)} {R : Subalgebra Λ S.K} (hR : R ∈ S.F.X)
    (hc : w₀.IsCentredAt R) (hb : ∀ i, ∃ y : S.e.η, (y : S.KY) = S.s i / S.s b ∧ S.e.ρ y ∈ R)
    (yab : S.e.η) (hyab : (yab : S.KY) = S.s a / S.s b) (hu : IsUnitIn R (S.e.ρ yab)) : IsCentredInChart S w₀ a := by
  refine ⟨R, hR, hc, fun i => ?_⟩
  have hne : S.e.ρ yab ≠ 0 := hu.2.1
  have hU : IsUnitIn S.e.η (yab : S.KY) := by
    by_contra h
    exact hne ((S.e.ker yab).2 h)
  obtain ⟨yi, hyi, hyiR⟩ := hb i
  let z : S.e.η := yi * ⟨(yab : S.KY)⁻¹, hU.2.2⟩
  refine ⟨z, ?_, ?_⟩
  · simp only [z, Subalgebra.coe_mul, hyi, hyab]
    have := coordinates_ne_zero S a
    have := coordinates_ne_zero S b
    field_simp
  · have hinv : S.e.ρ ⟨(yab : S.KY)⁻¹, hU.2.2⟩ = (S.e.ρ yab)⁻¹ := by
      have h1 : yab * ⟨(yab : S.KY)⁻¹, hU.2.2⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hU.2.1])
      have h2 := congrArg S.e.ρ h1
      rw [map_mul, map_one] at h2
      exact (eq_inv_of_mul_eq_one_right h2)
    simp only [z, map_mul, hinv]
    exact R.mul_mem hyiR hu.2.2

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_isOpen_not_isCentredInChart (hCF : FormIdealNormContinuous Λ p κ red s t φ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (S : EmbeddedPointData.{u} Λ p e t)
    (a : Fin (S.N + 1)) (ha : ¬ IsCentredInChart S S.w a) (b : Fin (S.N + 1)) (hb : IsCentredInChart S S.w b) :
    ∃ O : Set (LocalSeminorm Λ S.K), @IsOpen _ S.F.topology O ∧ S.w ∈ O ∧ ∀ w₀ ∈ O, w₀ ∈ S.F.normSphere → ¬ IsCentredInChart S w₀ a := by
  obtain ⟨J, hJ1, hJ2, hval⟩ := hCF hB S 1 1 (X a) (isHomogeneous_X Λ a)
  refine ⟨{w' | idealNorm S.F.X J w' < 1}, isOpen_setOf_idealNorm_lt S.F J hJ1 hJ2 1, ?_, ?_⟩
  · show idealNorm S.F.X J S.w < 1
    obtain ⟨R, hR, hc, hbR⟩ := hb
    obtain ⟨yab, hyab, hyabR⟩ := hbR a
    rw [hval S.w S.hw b yab (by rw [aeval_X, hyab]) ⟨R, hR, hc, hbR⟩, idealNorm_pow_of_mem_normSphere S S.hw]
    refine max_lt ?_ (by rw [Nat.cast_one]; exact Real.exp_lt_one_iff.2 (by norm_num))
    have h1 := (hc.2 _ hyabR)
    by_contra h2
    exact ha (isCenteredInChart_of_isUnitIn_div S hR hc hbR yab hyab (by by_contra h3; exact h2 (h1.2.2 h3)))
  · intro w₀ hO hL hca
    have hca' := hca
    obtain ⟨R, hR, hc, haR⟩ := hca
    obtain ⟨yaa, hyaa, -⟩ := haR a
    have h1 : idealNorm S.F.X J w₀ < 1 := hO
    rw [hval w₀ hL a yaa (by rw [aeval_X, hyaa]) hca'] at h1
    have hy1 : yaa = 1 := Subtype.ext (by rw [hyaa, div_self (coordinates_ne_zero S a)]; rfl)
    rw [hy1, map_one, w₀.one] at h1
    exact absurd h1 (not_lt.2 (le_max_left _ _))

theorem exists_isOpen_seminorm_p_lt (hCF : FormIdealNormContinuous Λ p κ red s t φ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (S : EmbeddedPointData.{u} Λ p e t)
    (hpu : ¬ IsUnitIn S.wY.R (p : S.KY)) (b : Fin (S.N + 1)) (hb : IsCentredInChart S S.w b) {ε : ℝ} (hε : 0 < ε) :
    ∃ O : Set (LocalSeminorm Λ S.K), @IsOpen _ S.F.topology O ∧ S.w ∈ O ∧ ∀ w₀ ∈ O, w₀ ∈ S.F.normSphere → ∀ b', IsCentredInChart S w₀ b' →
      w₀.v (p : S.K) < ε := by
  obtain ⟨n, hn⟩ := exists_exp_neg_nat_lt hε
  obtain ⟨J, hJ1, hJ2, hval⟩ := hCF hB S 0 n (C (p : Λ)) (isHomogeneous_C _ _)
  let yp : S.e.η := (p : S.e.η)
  have hyp : (yp : S.KY) = aeval (fun i => S.s i / S.s b) (C (p : Λ)) := by simp [yp]
  have hρ : S.e.ρ yp = (p : S.K) := by simp [yp]
  refine ⟨{w' | idealNorm S.F.X J w' < ε}, isOpen_setOf_idealNorm_lt S.F J hJ1 hJ2 ε, ?_, ?_⟩
  · show idealNorm S.F.X J S.w < ε
    rw [hval S.w S.hw b yp hyp hb, idealNorm_pow_of_mem_normSphere S S.hw, hρ]
    obtain ⟨hle, -, hv⟩ := S.hover
    have hpR : ((yp : S.e.η) : S.KY) ∈ S.wY.R := by simp [yp]
    have h0 : S.wY.v (yp : S.KY) = 0 := (S.wY.supp _ hpR).2 (by simpa [yp] using hpu)
    rw [hv yp hpR, hρ] at h0
    rw [h0]
    exact max_lt hε hn
  · intro w₀ hO hL b' hc
    have h1 : idealNorm S.F.X J w₀ < ε := hO
    have hyp' : (yp : S.KY) = aeval (fun i => S.s i / S.s b') (C (p : Λ)) := by simp [yp]
    rw [hval w₀ hL b' yp hyp' hc, hρ] at h1
    exact lt_of_le_of_lt (le_max_left _ _) h1

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation
