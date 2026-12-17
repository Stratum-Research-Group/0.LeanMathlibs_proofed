import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PowDivByMonomial
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_aeval_eq_of_mem_sup_adjoin (R : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) {N : ℕ} (a : Fin N → Ω) {f : Ω}
    (hf : f ∈ R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a)) :
    ∃ F : MvPolynomial (Fin N) R, MvPolynomial.aeval a F = f := by
  have h : f ∈ Algebra.adjoin (groundValuationRing k (normValuation Ω)) ((R : Set Ω) ∪ Set.range a) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]; exact hf
  clear hf
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by rw [MvPolynomial.aeval_C]; rfl⟩
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C ⟨_, R.algebraMap_mem r⟩, by rw [MvPolynomial.aeval_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, rfl⟩ := hx
    obtain ⟨G, rfl⟩ := hy
    exact ⟨F + G, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨F, rfl⟩ := hx
    obtain ⟨G, rfl⟩ := hy
    exact ⟨F * G, map_mul _ _ _⟩

variable {L : IntermediateField k Ω}

def chartRingToField (C : ValuationChart (normValuation Ω) L) : C.R →+* L := (algebraMap C.R Ω).codRestrict L fun x => C.mem_field_of_mem_ring x.2

theorem comp_chartRingToField (C : ValuationChart (normValuation Ω) L) (φ : L →+* Ω) (hφ : ∀ x : L, φ x = x) :
    φ.comp (chartRingToField C) = algebraMap C.R Ω :=
  RingHom.ext fun _ => hφ _

theorem normValuation_coeff_le_aeval (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    (F : MvPolynomial (Fin N) C.R) (d : Fin N →₀ ℕ) :
    normValuation Ω ((F.coeff d : C.R) : Ω) ≤ normValuation Ω (MvPolynomial.aeval a F) := by
  have h := hGa.2 (MvPolynomial.map (chartRingToField C) F) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map, comp_chartRingToField C _ (fun _ => rfl)] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h
  rw [MvPolynomial.aeval_def]
  exact h

theorem eq_zero_of_aeval_eq_zero_of_isGaussTuple (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    {F : MvPolynomial (Fin N) C.R} (hF : MvPolynomial.aeval a F = 0) : F = 0 := by
  ext d
  have h := normValuation_coeff_le_aeval C hGa F d
  rw [hF, map_zero, le_zero_iff, Valuation.zero_iff] at h
  rw [MvPolynomial.coeff_zero_apply]
  exact h

theorem exists_normValuation_coeff_eq_one (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hGa : IsGaussTuple (normValuation Ω) L.val a 1)
    {H : MvPolynomial (Fin N) C.R} (hH : normValuation Ω (MvPolynomial.aeval a H) = 1) :
    ∃ d, normValuation Ω ((H.coeff d : C.R) : Ω) = 1 := by
  by_contra hc'
  have hc : ∀ d, normValuation Ω ((H.coeff d : C.R) : Ω) ≠ 1 := fun d hd => hc' ⟨d, hd⟩
  have hlt : normValuation Ω (MvPolynomial.aeval a H) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
    have h1 : normValuation Ω (∏ i, a i ^ d i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i _ => by rw [map_pow, hGa.1 i, Pi.one_apply, one_pow]
    rw [map_mul, h1, mul_one]
    exact lt_of_le_of_ne (C.valuation_le_one (H.coeff d).2) (hc d)
  exact absurd hH hlt.ne

theorem gaussNormDividesCoeffs_of_mcCoyTheoremUnitCoeff (hM : McCoyTheoremUnitCoeff.{u}) : GaussNormDividesCoeffs k Ω := by
  intro L C N a j hGa p μ E hp hμR hμ0 hmem e he
  obtain ⟨g, hg, h, hh, hh1, hgh⟩ := mem_centerSubalgebra.1 hmem
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  obtain ⟨G, rfl⟩ := exists_aeval_eq_of_mem_sup_adjoin C.R a hg
  obtain ⟨H, rfl⟩ := exists_aeval_eq_of_mem_sup_adjoin C.R a hh
  obtain ⟨c, hc⟩ : ∃ c : ℕ → C.R, c = fun e => ⟨p e, hp e⟩ := ⟨_, rfl⟩
  have hcp : ∀ e, ((c e : C.R) : Ω) = p e := fun e => by rw [hc]
  obtain ⟨μ', hμ'⟩ : ∃ μ' : C.R, (μ' : Ω) = μ := ⟨⟨μ, hμR⟩, rfl⟩
  obtain ⟨PP, hPP⟩ : ∃ PP : MvPolynomial (Fin N) C.R,
      PP = ∑ e ∈ Finset.range E, MvPolynomial.C (c e) * MvPolynomial.X j ^ e := ⟨_, rfl⟩
  have hPa : MvPolynomial.aeval a PP = ∑ e ∈ Finset.range E, p e * a j ^ e := by
    rw [hPP]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    exact Finset.sum_congr rfl fun e _ => by rw [← hcp e]; rfl
  have hid : PP * H = MvPolynomial.C μ' * G := by
    rw [← sub_eq_zero]
    apply eq_zero_of_aeval_eq_zero_of_isGaussTuple C hGa
    rw [map_sub, map_mul, map_mul, MvPolynomial.aeval_C, hPa, sub_eq_zero]
    have h2 := (div_eq_div_iff hμ0 hh0).1 hgh
    rw [h2, mul_comm]
    congr 1
    exact hμ'.symm
  obtain ⟨dd, hdd⟩ := exists_normValuation_coeff_eq_one C hGa hh1
  have hu : IsUnit (H.coeff dd) := by
    have hne : ((H.coeff dd : C.R) : Ω) ≠ 0 := by
      intro h0; rw [h0, map_zero] at hdd; exact zero_ne_one hdd
    exact IsUnit.of_mul_eq_one ⟨_, C.inv_mem_of_valuation_eq_one (H.coeff dd).2 hdd⟩
      (Subtype.ext (mul_inv_cancel₀ hne))
  obtain ⟨φ, hφ⟩ : ∃ φ : C.R →+* C.R ⧸ Ideal.span {μ'}, φ = Ideal.Quotient.mk _ := ⟨_, rfl⟩
  have hφμ : φ μ' = 0 := by
    rw [hφ]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self μ')
  obtain ⟨Pq, hPq⟩ : ∃ Pq : Polynomial (C.R ⧸ Ideal.span {μ'}),
      Pq = ∑ e ∈ Finset.range E, Polynomial.monomial e (φ (c e)) := ⟨_, rfl⟩
  have hmap : MvPolynomial.map φ PP =
      Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin N) (C.R ⧸ Ideal.span {μ'})) Pq := by
    rw [hPP, hPq]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hz : Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin N) (C.R ⧸ Ideal.span {μ'})) Pq *
      MvPolynomial.map φ H = 0 := by
    rw [← hmap, ← map_mul, hid, map_mul, MvPolynomial.map_C, hφμ, map_zero, zero_mul]
  have hP0 := hM _ N j Pq (MvPolynomial.map φ H) dd
    (by rw [MvPolynomial.coeff_map]; exact hu.map φ) hz
  have hce : φ (c e) = 0 := by
    have h3 := congrArg (fun q => Polynomial.coeff q e) hP0
    rw [hPq] at h3
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, Polynomial.coeff_zero] at h3
    rwa [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 he)] at h3
  rw [hφ] at hce
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hce)
  have hb' : p e = b * μ := by rw [← hcp e, ← hb, ← hμ']; rfl
  rw [hb', mul_div_cancel_right₀ _ hμ0]
  exact b.2

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CoefficientSlices
