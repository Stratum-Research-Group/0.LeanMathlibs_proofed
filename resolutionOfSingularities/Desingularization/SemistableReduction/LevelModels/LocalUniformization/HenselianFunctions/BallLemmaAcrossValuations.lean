import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialEquationNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointExtensionToHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselNewtonMultivariate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialEquations

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_factorization_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart w L) {ψ : Ω} (h : C.IsMonomial ψ) :
    ∃ (γ : k) (e : Ω) (a b : Fin C.r → ℕ), γ ≠ 0 ∧ e ∈ C.R ∧ w e = 1 ∧
      ψ * ∏ l, C.x l ^ b l = algebraMap k Ω γ * e * ∏ l, C.x l ^ a l := by
  obtain ⟨γ, hγ, e, he, he1, z, rfl⟩ := h
  refine ⟨γ, e, fun l => (z l).toNat, fun l => (-z l).toNat, hγ, he, he1, ?_⟩
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  have hx := C.boundaryCoord_ne_zero l
  have hz : z l = ((z l).toNat : ℤ) - ((-z l).toNat : ℤ) := (Int.toNat_sub_toNat_neg (z l)).symm
  rw [hz, zpow_sub₀ hx, zpow_natCast, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

theorem exists_common_factorization_of_isMonomial_or_mem {L : IntermediateField k Ω} (C : ValuationChart w L) (τ ν : Ω)
    (h : (C.IsMonomial τ ∧ ν = τ) ∨ (τ ∈ C.R ∧ ν = 1)) :
    ∃ (γ : k) (u c : Ω) (a b : Fin C.r → ℕ), γ ≠ 0 ∧ u ∈ C.R ∧ c ∈ C.R ∧ w c = 1 ∧
      τ * ∏ l, C.x l ^ b l = algebraMap k Ω γ * u * ∏ l, C.x l ^ a l ∧
      ν * ∏ l, C.x l ^ b l = algebraMap k Ω γ * c * ∏ l, C.x l ^ a l := by
  rcases h with ⟨hm, rfl⟩ | ⟨hτ, rfl⟩
  · obtain ⟨γ, e, a, b, hγ, he, he1, hf⟩ := exists_factorization_of_isMonomial C hm
    exact ⟨γ, e, e, a, b, hγ, he, he, he1, hf, hf⟩
  · exact ⟨1, τ, 1, 0, 0, one_ne_zero, hτ, C.R.one_mem, map_one w, by simp, by simp⟩

theorem valuation_sub_mul_div_le_of_error_le (pu pc pT pN tgt Ma Mb : Ω) (δ : ℝ≥0) (hMa : Ma ≠ 0) (hpc : w pc = 1)
    (hT : pT * Mb = pu * Ma) (hN : pN * Mb = pc * Ma) (ht : w (tgt - pT) ≤ δ * w pN) :
    w (pu - tgt * Mb / Ma) ≤ δ := by
  have hMa' : 0 < w Ma := (Valuation.pos_iff w).2 hMa
  have e1 : (pu - tgt * Mb / Ma) * Ma = -((tgt - pT) * Mb) := by
    field_simp; linear_combination -hT
  have e2 : w ((pu - tgt * Mb / Ma) * Ma) ≤ δ * w Ma := by
    rw [e1, Valuation.map_neg, map_mul]
    calc w (tgt - pT) * w Mb ≤ δ * w pN * w Mb := mul_le_mul' ht le_rfl
      _ = δ * w Ma := by rw [mul_assoc, ← map_mul, hN, map_mul, hpc, one_mul]
  rw [map_mul] at e2
  exact le_of_mul_le_mul_right e2 hMa'

theorem eq_target_of_cross_mul_eq (qT qu Ma' Mb' Ma Mb q tgt : Ω) (hT : qT * Mb' = qu * Ma')
    (hq : qu * Ma' * Mb = q * Ma * Mb') (hqd : q = tgt * Mb / Ma) (hMa : Ma ≠ 0) (hMb : Mb ≠ 0)
    (hMb' : Mb' ≠ 0) : qT = tgt := by
  subst hqd
  have : qT * Mb' * Mb = tgt * Mb' * Mb := by
    rw [hT, hq]; field_simp
  exact mul_right_cancel₀ hMb' (mul_right_cancel₀ hMb this)

end

section
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums

theorem algHom_map_monomial_factorization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {L : IntermediateField k Ω} (C : ValuationChart w L) (φ : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] Ω) (γ : k) (hγ : γ ≠ 0) (f g : C.R)
    (a b : Fin C.r → ℕ) (h : (f : Ω) * ∏ l, C.x l ^ b l = algebraMap k Ω γ * g * ∏ l, C.x l ^ a l) :
    φ f * ∏ l, φ ⟨C.x l, (C.x_mem l).1⟩ ^ b l = φ g * (algebraMap k Ω γ * ∏ l, φ ⟨C.x l, (C.x_mem l).1⟩ ^ a l) := by
  have := IntegralPolynomialSystems.map_algebraMap_mul_of_eq φ γ hγ (g * ∏ l, (⟨C.x l, (C.x_mem l).1⟩ : C.R) ^ a l)
    (f * ∏ l, (⟨C.x l, (C.x_mem l).1⟩ : C.R) ^ b l) (by simpa [mul_assoc] using h)
  simp only [map_mul, map_prod, map_pow] at this
  rw [this]; ring

theorem ballLemmaAcrossValuationsFor_of_isGround {k : Type u} [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (hw : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ}
    (a : Fin N → Ω) (FF : Fin n → ParameterFamily K a) (ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1) :
    BallLemmaAcrossValuationsFor p K a FF ℓA := by
  classical
  intro X Y m b Qb R₁ hR e d τ ν hd hτ hν hj hMono hMu hMb J hJ P hPpt π ζ δ hπ1 hπδ hζ hδ
  have hH : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselNewtonMultivariate k Ω (normValuation Ω) := HenselianValuations.henselNewtonMultivariate_of_isAdmissibleBase (Or.inr hw) (HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField (Or.inr hw))
  have hKV : K ≤ adjoinParams (adjoinParams K ![Y.u]) b := le_trans le_sup_left le_sup_left
  have hCV : ∀ f ∈ X.C₁.R, f ∈ adjoinParams (adjoinParams K ![Y.u]) b := fun f hf => hKV (X.C₁.mem_field_of_mem_ring hf)
  let gV : X.C₁.R → adjoinParams (adjoinParams K ![Y.u]) b := fun f => ⟨f, hCV f f.2⟩
  have hP1 : ∀ f, normValuation Ω (P f) ≤ 1 := fun f => normValuation_le_one_iff.2 (hPpt.1 f).1
  have hPc : ∀ f : R₁.R, normValuation Ω (P f) ≤ 1 ∧ (normValuation Ω f < 1 → normValuation Ω (P f) < 1) := fun f =>
    ⟨hP1 f, fun h => normValuation_lt_one_iff.2 ((hPpt.1 f).2 (normValuation_lt_one_iff.1 h))⟩
  have hPx : ∀ l, P ⟨R₁.x l, (R₁.x_mem l).1⟩ ≠ 0 := fun l h0 => by
    have := hPpt.2 l ⟨R₁.x l, (R₁.x_mem l).1⟩ rfl
    rw [h0, norm_zero, eq_comm, norm_eq_zero] at this
    exact R₁.boundaryCoord_ne_zero l this
  have hrow : ∀ i, (R₁.IsMonomial (τ i : Ω) ∧ (ν i : Ω) = τ i) ∨ ((τ i : Ω) ∈ R₁.R ∧ (ν i : Ω) = 1) := by
    rintro ((l | j) | j)
    · left
      have h1 := hτ (.inl l) (gV ⟨X.C₁.x l, (X.C₁.x_mem l).1⟩) rfl
      have h2 := hν (.inl l) (gV ⟨X.C₁.x l, (X.C₁.x_mem l).1⟩) rfl
      rw [h1, h2]
      exact ⟨hMono _ (X.C₁.x_mem l).1 (X.C₁.isMonomial_boundaryCoord l), rfl⟩
    · right
      have h1 := hτ (.inr j) (gV ⟨X.C₁.coord (.inr j), X.C₁.coord_mem _⟩) rfl
      have h2 := hν (.inr j) (1 : adjoinParams (adjoinParams K ![Y.u]) b) rfl
      rw [h1, h2, map_one]
      exact ⟨hR (gV ⟨X.C₁.coord (.inr j), X.C₁.coord_mem _⟩) (X.C₁.coord_mem (.inr j)), rfl⟩
    · left
      obtain ⟨h1, h2⟩ := hj j
      rw [h2, h1]
      refine ⟨?_, rfl⟩
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hMu
      · simpa using hMb j'
  choose γγ uu cc aa bb hγγ huu hcc hcc1 htt hnn using fun i => exists_common_factorization_of_isMonomial_or_mem R₁ (τ i : Ω) (ν i : Ω) (hrow i)
  have hγΩ : ∀ i, algebraMap k Ω (γγ i) ≠ 0 := fun i => (map_ne_zero _).2 (hγγ i)
  set tgt : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := Sum.elim (fun j => π ⟨X.C₁.coord j, X.C₁.coord_mem j⟩) ζ with htgtdef
  set MP : (Fin R₁.r → ℕ) → Ω := fun z => ∏ l, P ⟨R₁.x l, (R₁.x_mem l).1⟩ ^ z l with hMPdef
  have hMP0 : ∀ z, MP z ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hPx l)
  set q : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := fun i =>
    if (τ i : Ω) ∈ R₁.R then tgt i * MP (bb i) / (algebraMap k Ω (γγ i) * MP (aa i)) else P ⟨uu i, huu i⟩ with hqdef
  have hunit : ∀ i, normValuation Ω (P ⟨cc i, hcc i⟩) = 1 := fun i => by
    have c0 : cc i ≠ 0 := fun h0 => by have := hcc1 i; rw [h0, map_zero] at this; exact zero_ne_one this
    exact IntegralPolynomialSystems.valuation_apply_eq_one_of_mul_eq_one (normValuation Ω) P hP1 ⟨cc i, hcc i⟩ ⟨(cc i)⁻¹, R₁.inv_mem_of_valuation_eq_one (hcc i) (hcc1 i)⟩
      (Subtype.ext (by simp [c0]))
  have hbound : ∀ i (h : (τ i : Ω) ∈ R₁.R), ∃ Nv : R₁.R, (Nv : Ω) = ν i ∧
      normValuation Ω (tgt i - P ⟨τ i, h⟩) ≤ δ * normValuation Ω (P Nv) := by
    rintro (j | j) h
    · have hn := hν j (gV ⟨X.C₁.logScale j, IntegralPolynomialSystems.logScale_mem_ring X.C₁ j⟩) rfl
      refine ⟨⟨Qb (gV ⟨X.C₁.logScale j, IntegralPolynomialSystems.logScale_mem_ring X.C₁ j⟩), hR _ (IntegralPolynomialSystems.logScale_mem_ring X.C₁ j)⟩, hn.symm, ?_⟩
      exact hπδ j ⟨X.C₁.coord j, X.C₁.coord_mem j⟩ ⟨X.C₁.logScale j, IntegralPolynomialSystems.logScale_mem_ring X.C₁ j⟩ (gV ⟨X.C₁.coord j, X.C₁.coord_mem j⟩)
        (gV ⟨X.C₁.logScale j, IntegralPolynomialSystems.logScale_mem_ring X.C₁ j⟩) ⟨τ (.inl j), h⟩ _ rfl rfl rfl rfl
        (hτ j (gV ⟨X.C₁.coord j, X.C₁.coord_mem j⟩) rfl) rfl
    · refine ⟨⟨τ (.inr j), h⟩, by simp only [(hj j).1, (hj j).2], ?_⟩
      exact hζ j ⟨τ (.inr j), h⟩ (hj j).1
  have huq : ∀ i, normValuation Ω (P ⟨uu i, huu i⟩ - q i) ≤ δ := by
    intro i
    by_cases h : (τ i : Ω) ∈ R₁.R
    · simp only [hqdef, if_pos h]
      obtain ⟨Nv, hNv, hb⟩ := hbound i h
      refine valuation_sub_mul_div_le_of_error_le _ _ (P ⟨τ i, h⟩) (P Nv) _ _ _ δ (mul_ne_zero (hγΩ i) (hMP0 _)) (hunit i)
        (algHom_map_monomial_factorization R₁ P (γγ i) (hγγ i) ⟨τ i, h⟩ ⟨uu i, huu i⟩ (aa i) (bb i) (htt i))
        (algHom_map_monomial_factorization R₁ P (γγ i) (hγγ i) Nv ⟨cc i, hcc i⟩ (aa i) (bb i) (by rw [hNv]; exact hnn i)) hb
    · simp only [hqdef, if_neg h, sub_self, map_zero]; exact zero_le
  set τ' : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange := fun i => (γγ i)⁻¹ • τ i with hτ'def
  set ν' : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Qb.fieldRange := fun i => (γγ i)⁻¹ • ν i with hν'def
  have hdiv : ∀ (i : X.C₁.CoordinateIndex ⊕ Fin (m + 1)) (z y A B : Ω), z * B = algebraMap k Ω (γγ i) * y * A →
      (algebraMap k Ω (γγ i)⁻¹ * z) * B = y * A := fun i z y A B h => by
    rw [mul_assoc, h, map_inv₀, mul_assoc, inv_mul_cancel_left₀ (hγΩ i)]
  have htt' : ∀ i, (τ' i : Ω) * ∏ l, R₁.x l ^ bb i l = uu i * ∏ l, R₁.x l ^ aa i l := fun i => by
    simp only [hτ'def, IntermediateField.coe_smul, Algebra.smul_def]; exact hdiv i _ _ _ _ (htt i)
  have hnn' : ∀ i, (ν' i : Ω) * ∏ l, R₁.x l ^ bb i l = cc i * ∏ l, R₁.x l ^ aa i l := fun i => by
    simp only [hν'def, IntermediateField.coe_smul, Algebra.smul_def]; exact hdiv i _ _ _ _ (hnn i)
  have hJ' : (J : Ω) = Matrix.det (Matrix.of fun i j => d (e j) (τ' i) / (ν' i : Ω)) := by
    rw [hJ]; congr 1; ext i j
    simp only [Matrix.of_apply, hτ'def, hν'def, Derivation.map_smul, IntermediateField.coe_smul]
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (inv_ne_zero (hγγ i)))]
  obtain ⟨Q', hQu, hQx, hQ1, hQb⟩ := exists_point_near_solving_monomial_eq hw (GroundFields.chartHasStandardPresentation hw) (GroundFields.dualDerivationsExist hw) (GroundFields.existsUniquePointWithCoordinates_of_isGround hw) hH
    R₁ e d hd τ' ν' uu cc aa bb huu hcc hcc1 htt' hnn' J hJ' P hPc hPx q δ huq hδ
  have hval : ∀ i (h : (τ i : Ω) ∈ R₁.R), Q' ⟨τ i, h⟩ = tgt i := by
    intro i h
    refine eq_target_of_cross_mul_eq (Q' ⟨τ i, h⟩) (Q' ⟨uu i, huu i⟩) (algebraMap k Ω (γγ i) * ∏ l, Q' ⟨R₁.x l, (R₁.x_mem l).1⟩ ^ aa i l)
      (∏ l, Q' ⟨R₁.x l, (R₁.x_mem l).1⟩ ^ bb i l) (algebraMap k Ω (γγ i) * MP (aa i)) (MP (bb i)) (q i) (tgt i)
      (algHom_map_monomial_factorization R₁ Q' (γγ i) (hγγ i) ⟨τ i, h⟩ ⟨uu i, huu i⟩ (aa i) (bb i) (htt i))
      (by linear_combination algebraMap k Ω (γγ i) * hQu i) (by simp only [hqdef, if_pos h])
      (mul_ne_zero (hγΩ i) (hMP0 _)) (hMP0 _) (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hQx l))
  have hCVs : X.C₁.R ≤ (adjoinParams (adjoinParams K ![Y.u]) b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) := fun f hf => hCV f hf
  let ιR : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] R₁.R :=
    ((Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp (Subalgebra.inclusion hCVs)).codRestrict R₁.R (fun f => hR (gV f) f.2)
  let Φ : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := Q'.comp ιR
  have hΦ : ∀ f, Φ f = Q' ⟨Qb (gV f), hR (gV f) f.2⟩ := fun f => rfl
  have hGV : ∀ f : X.C₁.R, ‖π f - P ⟨Qb (gV f), hR (gV f) f.2⟩‖ < 1 := fun f =>
    hπ1 f (gV f) ⟨Qb (gV f), hR (gV f) f.2⟩ rfl rfl
  have hπle : ∀ f, normValuation Ω (π f) ≤ 1 := fun f =>
    normValuation_le_one_iff.2 (norm_le_one_of_norm_sub_lt_one (normValuation_le_one_iff.1 (hP1 _)) (hGV f))
  have hΦπ : ∀ f, normValuation Ω (Φ f - π f) < 1 := fun f => by
    rw [hΦ]
    have e1 : Q' ⟨Qb (gV f), hR (gV f) f.2⟩ - π f = (Q' ⟨Qb (gV f), hR (gV f) f.2⟩ - P ⟨Qb (gV f), hR (gV f) f.2⟩) -
        (π f - P ⟨Qb (gV f), hR (gV f) f.2⟩) := by ring
    rw [e1]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hQ1 _) (normValuation_lt_one_iff.2 (hGV f)))
  obtain ⟨-, θ₁, G₁, hstd⟩ := GroundFields.chartHasStandardPresentation hw K X.C₁
  have htΦ : ∀ i, π (RootsNearChartPoints.coordInChartRing X.C₁ i) = Φ (RootsNearChartPoints.coordInChartRing X.C₁ i) := fun i => by
    have h1 := hτ i (gV ⟨X.C₁.coord i, X.C₁.coord_mem i⟩) rfl
    have hm : (τ (.inl i) : Ω) ∈ R₁.R := by rw [h1]; exact hR _ (X.C₁.coord_mem i)
    rw [hΦ]
    have e2 : (⟨Qb (gV (RootsNearChartPoints.coordInChartRing X.C₁ i)), hR (gV (RootsNearChartPoints.coordInChartRing X.C₁ i)) (RootsNearChartPoints.coordInChartRing X.C₁ i).2⟩ : R₁.R) =
        ⟨τ (.inl i), hm⟩ := Subtype.ext h1.symm
    rw [e2, hval _ hm]; rfl
  have hprodR : RootsNearChartPoints.boundaryProductInChartRing X.C₁ * ∏ l, RootsNearChartPoints.coordInChartRing X.C₁ (.inl l) =
      algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) X.C₁.R ⟨X.C₁.π, X.C₁.pi_lt.le⟩ := Subtype.ext (by
    have h1 : ((RootsNearChartPoints.boundaryProductInChartRing X.C₁ * ∏ l, RootsNearChartPoints.coordInChartRing X.C₁ (.inl l) : X.C₁.R) : Ω) = X.C₁.x0 * ∏ l, X.C₁.x l := by
      simp [RootsNearChartPoints.boundaryProductInChartRing, RootsNearChartPoints.coordInChartRing, ValuationChart.coord]
    rw [h1, X.C₁.prod_eq]; rfl)
  have hprodA : ∀ A : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω,
      A (RootsNearChartPoints.boundaryProductInChartRing X.C₁) * ∏ l, A (RootsNearChartPoints.coordInChartRing X.C₁ (.inl l)) = algebraMap k Ω X.C₁.π := fun A => by
    rw [← map_prod, ← map_mul, hprodR, AlgHom.commutes]; rfl
  have hx0Φ : π (RootsNearChartPoints.boundaryProductInChartRing X.C₁) = Φ (RootsNearChartPoints.boundaryProductInChartRing X.C₁) := by
    have h1 := hprodA π
    have h2 := hprodA Φ
    simp only [← htΦ] at h2
    have h0 : ∏ l, π (RootsNearChartPoints.coordInChartRing X.C₁ (.inl l)) ≠ 0 :=
      right_ne_zero_of_mul (by rw [h1]; exact (map_ne_zero _).2 X.C₁.pi_ne)
    exact mul_right_cancel₀ h0 (h1.trans h2.symm)
  have hπΦ : π = Φ := RootsNearChartPoints.eq_of_map_generatorsInChartRing_eq (normValuation Ω) π hstd hπle π Φ (fun o => by
      rcases o with _ | i
      · exact hx0Φ
      · exact htΦ i)
    (fun f => by simp) hΦπ
  refine ⟨Q', fun f g g' hg hg' => ?_, fun j G hG => ?_, fun f => normValuation_lt_one_iff.1 (hQ1 f), fun i f n hf hn => hQb i f n hf hn⟩
  · have e3 : g' = ⟨Qb (gV f), hR (gV f) f.2⟩ := Subtype.ext (by rw [hg']; congr 1; exact Subtype.ext hg)
    rw [e3, ← hΦ, hπΦ]
  · have hm : (τ (.inr j) : Ω) ∈ R₁.R := by rw [(hj j).1, ← hG]; exact G.2
    have e4 : G = ⟨τ (.inr j), hm⟩ := Subtype.ext (by rw [hG, (hj j).1])
    rw [e4, hval _ hm]; rfl

end

theorem ballLemma_across_valuations : BallLemmaAcrossValuations.{u} := by
  intro kk _ _ gr κ _ _ _ _ p _ _ _ _ K hK _ N a _ n FF nA ℓA
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation (AbsorbingWords.RealHahnSeriesField κ)) := hK.2.1
  haveI : IsAlgClosed gr.Eb := hw.1
  exact ballLemmaAcrossValuationsFor_of_isGround (k := gr.Eb) (Ω := AbsorbingWords.RealHahnSeriesField κ) hw p K a FF ℓA

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialEquations
