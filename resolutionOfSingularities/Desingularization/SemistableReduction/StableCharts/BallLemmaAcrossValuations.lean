import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.JacobianBallApproximation
import Desingularization.SemistableReduction.StableCharts.PushedEmbeddings
import Desingularization.SemistableReduction.StableCharts.PointExtensionToHenselization
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
import Desingularization.SemistableReduction.AbhyankarInequality.MultivariateHensel
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts

universe u
namespace Desingularization.SemistableReduction.FormalFlows.BallLemma

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_unit_mul_prod_pow_of_isMonomial {L : IntermediateField k Ω} (C : MonomialChart w L) {ψ : Ω} (h : C.IsMonomial ψ) :
    ∃ (e : Ω) (a b : Fin C.r → ℕ), e ∈ C.R ∧ w e = 1 ∧ ψ * ∏ l, C.x l ^ b l = e * ∏ l, C.x l ^ a l := by
  obtain ⟨e, he, he1, z, rfl⟩ := h
  refine ⟨e, fun l => (z l).toNat, fun l => (-z l).toNat, he, he1, ?_⟩
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  have hx := C.monomialCoordinates_ne_zero l
  have hz : z l = ((z l).toNat : ℤ) - ((-z l).toNat : ℤ) := (Int.toNat_sub_toNat_neg (z l)).symm
  rw [hz, zpow_sub₀ hx, zpow_natCast, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero _ hx)]

theorem exists_common_monomial_factorization {L : IntermediateField k Ω} (C : MonomialChart w L) (τ ν : Ω)
    (h : (C.IsMonomial τ ∧ ν = τ) ∨ (τ ∈ C.R ∧ ν = 1)) :
    ∃ (u c : Ω) (a b : Fin C.r → ℕ), u ∈ C.R ∧ c ∈ C.R ∧ w c = 1 ∧
      τ * ∏ l, C.x l ^ b l = u * ∏ l, C.x l ^ a l ∧ ν * ∏ l, C.x l ^ b l = c * ∏ l, C.x l ^ a l := by
  rcases h with ⟨hm, rfl⟩ | ⟨hτ, rfl⟩
  · obtain ⟨e, a, b, he, he1, hf⟩ := exists_unit_mul_prod_pow_of_isMonomial C hm
    exact ⟨e, e, a, b, he, he, he1, hf, hf⟩
  · exact ⟨τ, 1, 0, 0, hτ, C.R.one_mem, map_one w, by simp, by simp⟩

theorem valuation_sub_mul_div_le (pu pc pT pN tgt Ma Mb : Ω) (δ : ℝ≥0) (hMa : Ma ≠ 0) (hpc : w pc = 1)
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

theorem eq_of_mul_eq_of_eq_mul_div (qT qu Ma' Mb' Ma Mb q tgt : Ω) (hT : qT * Mb' = qu * Ma')
    (hq : qu * Ma' * Mb = q * Ma * Mb') (hqd : q = tgt * Mb / Ma) (hMa : Ma ≠ 0) (hMb : Mb ≠ 0)
    (hMb' : Mb' ≠ 0) : qT = tgt := by
  subst hqd
  have : qT * Mb' * Mb = tgt * Mb' * Mb := by
    rw [hT, hq]; field_simp
  exact mul_right_cancel₀ hMb' (mul_right_cancel₀ hMb this)

end

section
open Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence

theorem map_mul_prod_pow_eq_of_mul_prod_pow_eq {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {L : IntermediateField k Ω} (C : MonomialChart w L) (φ : C.R →ₐ[k] Ω) (f g : C.R) (a b : Fin C.r → ℕ)
    (h : (f : Ω) * ∏ l, C.x l ^ b l = g * ∏ l, C.x l ^ a l) :
    φ f * ∏ l, φ ⟨C.x l, (C.x_mem l).1⟩ ^ b l = φ g * ∏ l, φ ⟨C.x l, (C.x_mem l).1⟩ ^ a l := by
  have e : f * ∏ l, (⟨C.x l, (C.x_mem l).1⟩ : C.R) ^ b l = g * ∏ l, (⟨C.x l, (C.x_mem l).1⟩ : C.R) ^ a l :=
    Subtype.ext (by simpa using h)
  have := congrArg φ e
  simpa only [map_mul, map_prod, map_pow] using this

theorem ballLemmaAcrossValuationsAt_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [IsAlgClosed Ω] (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) (p : ℕ) (K : IntermediateField k Ω) {N n nA : ℕ}
    (a : Fin N → Ω) (FF : Fin n → IsometricFamily K a) (ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1) :
    BallLemmaAcrossValuationsAt p K a FF ℓA := by
  classical
  intro X Y m b Qb R₁ hR e d τ ν hd hτ hν hj hMono hMu hMb J hJ P hPpt π ζ δ hπ1 hπδ hζ hδ
  have hH : Desingularization.SemistableReduction.ImmediateExtensions.NewtonHenselSquareSystem k Ω (normValuation Ω) := ImmediateExtensions.newtonHenselSquareSystem_of_isTrivialOnBase hw (ImmediateExtensions.HenselizationPropositions.henselizationIsImmediateIdempotent hw)
  have hKV : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) b := le_trans le_sup_left le_sup_left
  have hCV : ∀ f ∈ X.C₁.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) b := fun f hf => hKV (X.C₁.mem_field_of_mem_localRing hf)
  let gV : X.C₁.R → adjoinTuple (adjoinTuple K ![Y.u]) b := fun f => ⟨f, hCV f f.2⟩
  have hP1 : ∀ f, normValuation Ω (P f) ≤ 1 := fun f => normValuation_le_one_iff.2 (hPpt.1 f).1
  have hPc : ∀ f : R₁.R, normValuation Ω (P f) ≤ 1 ∧ (normValuation Ω f < 1 → normValuation Ω (P f) < 1) := fun f =>
    ⟨hP1 f, fun h => normValuation_lt_one_iff.2 ((hPpt.1 f).2 (normValuation_lt_one_iff.1 h))⟩
  have hPx : ∀ l, P ⟨R₁.x l, (R₁.x_mem l).1⟩ ≠ 0 := fun l h0 => by
    have := hPpt.2 l ⟨R₁.x l, (R₁.x_mem l).1⟩ rfl
    rw [h0, norm_zero, eq_comm, norm_eq_zero] at this
    exact R₁.monomialCoordinates_ne_zero l this
  have hrow : ∀ i, (R₁.IsMonomial (τ i : Ω) ∧ (ν i : Ω) = τ i) ∨ ((τ i : Ω) ∈ R₁.R ∧ (ν i : Ω) = 1) := by
    rintro ((l | j) | j)
    · left
      have h1 := hτ (.inl l) (gV ⟨X.C₁.x l, (X.C₁.x_mem l).1⟩) rfl
      have h2 := hν (.inl l) (gV ⟨X.C₁.x l, (X.C₁.x_mem l).1⟩) rfl
      rw [h1, h2]
      exact ⟨hMono _ (X.C₁.x_mem l).1 (X.C₁.isMonomial_monomialCoordinates l), rfl⟩
    · right
      have h1 := hτ (.inr j) (gV ⟨X.C₁.coordinates (.inr j), X.C₁.coordinates_mem _⟩) rfl
      have h2 := hν (.inr j) (1 : adjoinTuple (adjoinTuple K ![Y.u]) b) rfl
      rw [h1, h2, map_one]
      exact ⟨hR (gV ⟨X.C₁.coordinates (.inr j), X.C₁.coordinates_mem _⟩) (X.C₁.coordinates_mem (.inr j)), rfl⟩
    · left
      obtain ⟨h1, h2⟩ := hj j
      rw [h2, h1]
      refine ⟨?_, rfl⟩
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa using hMu
      · simpa using hMb j'
  choose uu cc aa bb huu hcc hcc1 htt hnn using fun i => exists_common_monomial_factorization R₁ (τ i : Ω) (ν i : Ω) (hrow i)
  set tgt : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := Sum.elim (fun j => π ⟨X.C₁.coordinates j, X.C₁.coordinates_mem j⟩) ζ with htgtdef
  set MP : (Fin R₁.r → ℕ) → Ω := fun z => ∏ l, P ⟨R₁.x l, (R₁.x_mem l).1⟩ ^ z l with hMPdef
  have hMP0 : ∀ z, MP z ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hPx l)
  set q : X.C₁.CoordinateIndex ⊕ Fin (m + 1) → Ω := fun i =>
    if (τ i : Ω) ∈ R₁.R then tgt i * MP (bb i) / MP (aa i) else P ⟨uu i, huu i⟩ with hqdef
  have hunit : ∀ i, normValuation Ω (P ⟨cc i, hcc i⟩) = 1 := fun i => by
    have c0 : cc i ≠ 0 := fun h0 => by have := hcc1 i; rw [h0, map_zero] at this; exact zero_ne_one this
    exact IntegralPolynomials.valuation_eq_one_of_mul_eq_one (normValuation Ω) P hP1 ⟨cc i, hcc i⟩ ⟨(cc i)⁻¹, R₁.inv_mem (hcc i) (hcc1 i)⟩
      (Subtype.ext (by simp [c0]))
  have hbound : ∀ i (h : (τ i : Ω) ∈ R₁.R), ∃ Nv : R₁.R, (Nv : Ω) = ν i ∧
      normValuation Ω (tgt i - P ⟨τ i, h⟩) ≤ δ * normValuation Ω (P Nv) := by
    rintro (j | j) h
    · have hn := hν j (gV ⟨X.C₁.logNormalizer j, IntegralPolynomials.logNormalizer_mem X.C₁ j⟩) rfl
      refine ⟨⟨Qb (gV ⟨X.C₁.logNormalizer j, IntegralPolynomials.logNormalizer_mem X.C₁ j⟩), hR _ (IntegralPolynomials.logNormalizer_mem X.C₁ j)⟩, hn.symm, ?_⟩
      exact hπδ j ⟨X.C₁.coordinates j, X.C₁.coordinates_mem j⟩ ⟨X.C₁.logNormalizer j, IntegralPolynomials.logNormalizer_mem X.C₁ j⟩ (gV ⟨X.C₁.coordinates j, X.C₁.coordinates_mem j⟩)
        (gV ⟨X.C₁.logNormalizer j, IntegralPolynomials.logNormalizer_mem X.C₁ j⟩) ⟨τ (.inl j), h⟩ _ rfl rfl rfl rfl
        (hτ j (gV ⟨X.C₁.coordinates j, X.C₁.coordinates_mem j⟩) rfl) rfl
    · refine ⟨⟨τ (.inr j), h⟩, by simp only [(hj j).1, (hj j).2], ?_⟩
      exact hζ j ⟨τ (.inr j), h⟩ (hj j).1
  have huq : ∀ i, normValuation Ω (P ⟨uu i, huu i⟩ - q i) ≤ δ := by
    intro i
    by_cases h : (τ i : Ω) ∈ R₁.R
    · simp only [hqdef, if_pos h]
      obtain ⟨Nv, hNv, hb⟩ := hbound i h
      refine valuation_sub_mul_div_le _ _ (P ⟨τ i, h⟩) (P Nv) _ _ _ δ (hMP0 _) (hunit i)
        (map_mul_prod_pow_eq_of_mul_prod_pow_eq R₁ P ⟨τ i, h⟩ ⟨uu i, huu i⟩ (aa i) (bb i) (htt i))
        (map_mul_prod_pow_eq_of_mul_prod_pow_eq R₁ P Nv ⟨cc i, hcc i⟩ (aa i) (bb i) (by rw [hNv]; exact hnn i)) hb
    · simp only [hqdef, if_neg h, sub_self, map_zero]; exact zero_le
  obtain ⟨Q', hQu, hQx, hQ1, hQb⟩ := exists_point_near_of_dist_lt_jacobian_sq hw (TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw) (TrivialOnBase.dualDerivationsExistUnique_of_isTrivialOnBase hw) (TrivialOnBase.existsUniquePointOfCoordinates_of_isTrivialOnBase hw) hH
    R₁ e d hd τ ν uu cc aa bb huu hcc hcc1 htt hnn J hJ P hPc hPx q δ huq hδ
  have hval : ∀ i (h : (τ i : Ω) ∈ R₁.R), Q' ⟨τ i, h⟩ = tgt i := by
    intro i h
    refine eq_of_mul_eq_of_eq_mul_div (Q' ⟨τ i, h⟩) (Q' ⟨uu i, huu i⟩) (∏ l, Q' ⟨R₁.x l, (R₁.x_mem l).1⟩ ^ aa i l)
      (∏ l, Q' ⟨R₁.x l, (R₁.x_mem l).1⟩ ^ bb i l) (MP (aa i)) (MP (bb i)) (q i) (tgt i)
      (map_mul_prod_pow_eq_of_mul_prod_pow_eq R₁ Q' ⟨τ i, h⟩ ⟨uu i, huu i⟩ (aa i) (bb i) (htt i)) (hQu i) (by simp only [hqdef, if_pos h])
      (hMP0 _) (hMP0 _) (Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hQx l))
  have hCVs : X.C₁.R ≤ (adjoinTuple (adjoinTuple K ![Y.u]) b).toSubalgebra := fun f hf => hCV f hf
  let ιR : X.C₁.R →ₐ[k] R₁.R :=
    (Qb.comp (Subalgebra.inclusion hCVs)).codRestrict R₁.R (fun f => hR (gV f) f.2)
  let Φ : X.C₁.R →ₐ[k] Ω := Q'.comp ιR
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
  obtain ⟨-, θ₁, G₁, hstd⟩ := TrivialOnBase.chartHasMonicStandardPresentation_of_isTrivialOnBase hw K X.C₁
  have hπΦ : π = Φ := ChartPolynomialRoot.eq_of_coordsInChart_eq_of_near (normValuation Ω) π hstd hπle π Φ (fun i => by
      have h1 := hτ i (gV ⟨X.C₁.coordinates i, X.C₁.coordinates_mem i⟩) rfl
      have hm : (τ (.inl i) : Ω) ∈ R₁.R := by rw [h1]; exact hR _ (X.C₁.coordinates_mem i)
      rw [hΦ]
      have e2 : (⟨Qb (gV (ChartPolynomialRoot.coordsInChart X.C₁ i)), hR (gV (ChartPolynomialRoot.coordsInChart X.C₁ i)) (ChartPolynomialRoot.coordsInChart X.C₁ i).2⟩ : R₁.R) =
          ⟨τ (.inl i), hm⟩ := Subtype.ext h1.symm
      rw [e2, hval _ hm]; rfl)
    (fun f => by simp) hΦπ
  refine ⟨Q', fun f g g' hg hg' => ?_, fun j G hG => ?_, fun f => normValuation_lt_one_iff.1 (hQ1 f), fun i f n hf hn => hQb i f n hf hn⟩
  · have e3 : g' = ⟨Qb (gV f), hR (gV f) f.2⟩ := Subtype.ext (by rw [hg']; congr 1; exact Subtype.ext hg)
    rw [e3, ← hΦ, hπΦ]
  · have hm : (τ (.inr j) : Ω) ∈ R₁.R := by rw [(hj j).1, ← hG]; exact G.2
    have e4 : G = ⟨τ (.inr j), hm⟩ := Subtype.ext (by rw [hG, (hj j).1])
    rw [e4, hval _ hm]; rfl

end

theorem ballLemmaAcrossValuations : BallLemmaAcrossValuations.{u} := by
  intro k κ _ _ _ _ _ p _ _ _ K hK _ N a _ n FF nA ℓA
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : ImmediateExtensions.IsTrivialOnBase k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) := fun c hc => hK.2.1 c hc
  exact ballLemmaAcrossValuationsAt_of_isTrivialOnBase (k := k) (Ω := Desingularization.AbsorbingWords.RealHahnSeries κ) hw p K a FF ℓA

end Desingularization.SemistableReduction.FormalFlows.BallLemma
