import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ResidueReduction
noncomputable section
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem existsUnitMultipleWithBoundedCoefficients_of_existsCoprimeFactorOfSimpleRoot [IsAlgClosed Ω] (hB : ExistsCoprimeFactorOfSimpleRoot.{u}) : ExistsUnitMultipleWithBoundedCoefficients Ω w := by
  intro O' n y θ G N h1 h2 h3 hy hθ hGm hG0 hG1
  by_cases hN0 : evalSubring O' y θ N = 0
  · exact ⟨1, 0, by simp, by simp [hN0], fun M _ i β => by simp⟩
  have hm : 0 < w (evalSubring O' y θ N) := (Valuation.pos_iff w).2 hN0
  by_cases hz : ∃ z : Ω, 0 < w z ∧ w z < 1
  swap
  · refine ⟨1, N, by simp, by simp, fun M hM i β => ?_⟩
    have hle := hM y θ hy (by simp) hG0
    have h1' : 1 ≤ w (evalSubring O' y θ N) := not_lt.1 fun hlt => hz ⟨_, hm, hlt⟩
    exact (h1 _ (Subtype.mem _)).trans (h1'.trans hle)
  obtain ⟨z, hz0, hz1⟩ := hz
  have hyle : ∀ j, w (y j) ≤ 1 := fun j => (hy j).le
  obtain ⟨I, hI⟩ : ∃ I, I = normLtOneIdeal w O' h1 := ⟨_, rfl⟩
  haveI : I.IsMaximal := hI ▸ normLtOneIdeal_isMaximal h2
  letI : Field (O' ⧸ I) := Ideal.Quotient.field I
  have hred0 : ∀ {F : (MvPolynomial (Fin n) O')[X]}, reduction I F = 0 → maxCoeffNorm w (mapSubring O' F) < 1 := fun {F} h => by
    subst hI; exact (reduction_eq_zero_iff.1 h).maxCoeffNorm_lt_one
  have hunit : ∀ {η : MvPolynomial (Fin n) O'}, MvPolynomial.map (Ideal.Quotient.mk I) η ≠ 0 →
      ∃ β, w ((η.coeff β : O') : Ω) = 1 := fun {η} h => by subst hI; exact exists_valuation_coeff_eq_one h
  obtain ⟨φ, hφ⟩ : ∃ φ : (MvPolynomial (Fin n) (O' ⧸ I))[X] →+* IsLocalRing.ResidueField w.valuationSubring,
      ∀ F, φ (reduction _ F) = 0 ↔ w (evalSubring O' y θ F) < 1 := by subst hI; exact exists_ringHom_reduction_eq_zero_iff h1 hyle hθ
  have hredG : (reduction I G).Monic := hGm.map _
  have hder : reduction I (derivative G) = derivative (reduction I G) := by simp [reduction, Polynomial.derivative_map]
  obtain ⟨G₁b, Sb, hGb, hφS, ⟨ab, bb, ρb, hρb, hbez⟩, hU⟩ := hB (O' ⧸ I) _ n φ (reduction I G) hredG
    ((hφ G).2 (by rw [hG0, map_zero]; exact zero_lt_one)) (by
      rw [← hder]; intro h
      have := (hφ _).1 h
      rw [hG1] at this; exact lt_irrefl _ this)
  obtain ⟨S, rfl⟩ := reduction_surjective I Sb
  obtain ⟨a, rfl⟩ := reduction_surjective I ab
  obtain ⟨b, rfl⟩ := reduction_surjective I bb
  obtain ⟨ρ, rfl⟩ := MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := I)) ρb
  have hS1 : w (evalSubring O' y θ S) = 1 := le_antisymm (by rw [evalSubring_eq_evalField_mapSubring]; exact (coeffsBounded_mapSubring h1 S).valuation_evalField_le hyle hθ)
    (not_lt.1 fun h => hφS ((hφ S).2 h))
  obtain ⟨e, he⟩ : ∃ e, e = C ρ * S - b * S ^ 2 - a * G := ⟨_, rfl⟩
  have hre : reduction I e = 0 := by
    rw [he]; simp only [map_sub, map_mul, map_pow, reduction_C]
    rw [hGb]; linear_combination (-(reduction I S)) * hbez
  have hδ := hred0 hre
  obtain ⟨βρ, hβρ⟩ := hunit hρb
  have hGi : (mapSubring O' G).Monic := hGm.map _
  have hGi1 : CoeffsBounded w (mapSubring O' G) 1 := coeffsBounded_mapSubring h1 G
  have hiO_mod : ∀ F, mapSubring O' (F %ₘ G) = mapSubring O' F %ₘ mapSubring O' G := fun F => Polynomial.map_modByMonic _ hGm
  obtain ⟨Nl, hNl⟩ : ∃ Nl : ℕ → (MvPolynomial (Fin n) O')[X], ∀ l, Nl l = (S ^ l * N) %ₘ G := ⟨_, fun _ => rfl⟩
  have hstep : ∀ l, Nl (l + 1) = (S * Nl l) %ₘ G := fun l => by
    rw [hNl, hNl, pow_succ', mul_assoc]; exact mul_modByMonic_eq_mul_modByMonic_modByMonic hGm S _
  obtain ⟨lam, hlam⟩ : ∃ lam : ℕ → ℝ≥0, ∀ l, lam l = maxCoeffNorm w (mapSubring O' (Nl l)) := ⟨_, fun _ => rfl⟩
  have hl1 : ∀ l, lam (l + 1) ≤ lam l := fun l => by
    rw [hlam, hlam]
    refine maxCoeffNorm_le ?_
    rw [hstep, hiO_mod, map_mul]
    have := CoeffsBounded.modByMonic hGi hGi1 ((coeffsBounded_mapSubring h1 S).mul (coeffsBounded_maxCoeffNorm (w := w) (mapSubring O' (Nl l))))
    rwa [one_mul] at this
  have hkey : ∀ l, C ρ * Nl (l + 1) = (b * Nl (l + 2)) %ₘ G + (e * Nl l) %ₘ G := fun l => by
    have e1 : C ρ * (S ^ (l + 1) * N) = b * (S ^ (l + 2) * N) + e * (S ^ l * N) + G * (a * (S ^ l * N)) := by
      rw [he]; ring
    have e2 : C ρ * Nl (l + 1) = (C ρ * (S ^ (l + 1) * N)) %ₘ G := by
      rw [hNl, ← Polynomial.smul_eq_C_mul, ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic]
    rw [e2, e1, Polynomial.add_modByMonic, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hGm).2 (dvd_mul_right _ _), add_zero, mul_modByMonic_eq_mul_modByMonic_modByMonic hGm b, mul_modByMonic_eq_mul_modByMonic_modByMonic hGm e, ← hNl, ← hNl]
  have hl2 : ∀ l, lam (l + 1) ≤ max (lam (l + 2)) (maxCoeffNorm w (mapSubring O' e) * lam l) := fun l => by
    rw [hlam, hlam, hlam]
    refine maxCoeffNorm_le (CoeffsBounded.of_C_mul (ρ := MvPolynomial.map O'.subtype ρ) (β₀ := βρ)
      (by rw [MvPolynomial.coeff_map]; exact hβρ) ?_)
    have e3 : C (MvPolynomial.map O'.subtype ρ) * mapSubring O' (Nl (l + 1)) = mapSubring O' (C ρ * Nl (l + 1)) := by simp [mapSubring]
    rw [e3, hkey, map_add, hiO_mod, hiO_mod, map_mul, map_mul]
    refine CoeffsBounded.add (CoeffsBounded.mono ?_ (le_max_left _ _)) (CoeffsBounded.mono ?_ (le_max_right _ _))
    · have := CoeffsBounded.modByMonic hGi hGi1 ((coeffsBounded_mapSubring h1 b).mul (coeffsBounded_maxCoeffNorm (w := w) (mapSubring O' (Nl (l + 2)))))
      rwa [one_mul] at this
    · exact CoeffsBounded.modByMonic hGi hGi1 ((coeffsBounded_maxCoeffNorm (w := w) (mapSubring O' e)).mul (coeffsBounded_maxCoeffNorm (w := w) (mapSubring O' (Nl l))))
  have hev : ∀ l, evalSubring O' y θ (Nl l) = evalSubring O' y θ S ^ l * evalSubring O' y θ N := fun l => by
    rw [hNl, map_modByMonic_eq_of_map_eq_zero _ hG0, map_mul, map_pow]
  have hl3 : ∀ l, w (evalSubring O' y θ N) ≤ lam l := fun l => by
    have : w (evalSubring O' y θ (Nl l)) = w (evalSubring O' y θ N) := by rw [hev, map_mul, map_pow, hS1, one_pow, one_mul]
    rw [← this, evalSubring_eq_evalField_mapSubring, hlam]; exact (coeffsBounded_maxCoeffNorm _).valuation_evalField_le hyle hθ
  obtain ⟨l, hl⟩ := exists_succ_succ_eq_of_antitone lam hδ hm hl1 hl2 hl3
  obtain ⟨F, hF⟩ : ∃ F, F = Nl (l + 1) := ⟨_, rfl⟩
  have hlamF : 0 < maxCoeffNorm w (mapSubring O' F) := by rw [hF, ← hlam]; exact hm.trans_le (hl3 _)
  have hF0 : mapSubring O' F ≠ 0 := by
    intro h0; rw [h0] at hlamF; simp [maxCoeffNorm] at hlamF
  obtain ⟨i₀, β₀, hc0, hc⟩ := exists_coeff_ne_zero_valuation_eq_maxCoeffNorm (w := w) hF0
  rw [coeff_coeff_mapSubring] at hc0 hc
  obtain ⟨c, hcc⟩ : ∃ c : Ω, c = (((F.coeff i₀).coeff β₀ : O') : Ω) := ⟨_, rfl⟩
  have hcO : c ∈ O' := hcc ▸ Subtype.mem _
  rw [← hcc] at hc0 hc
  have hwc : w c ≠ 0 := (w.ne_zero_iff).2 hc0
  have hwc0 : 0 < w c := pos_iff_ne_zero.2 hwc
  obtain ⟨H, hH⟩ : ∃ H, H = C (MvPolynomial.C c⁻¹) * mapSubring O' F := ⟨_, rfl⟩
  have hHc : ∀ i β, (H.coeff i).coeff β = (((F.coeff i).coeff β : O') : Ω) / c := fun i β => by
    rw [hH, coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_coeff_mapSubring, div_eq_inv_mul]
  have hcf : ∀ i β, w (((F.coeff i).coeff β : O') : Ω) ≤ w c := fun i β => by
    rw [hc, ← coeff_coeff_mapSubring]; exact coeffsBounded_maxCoeffNorm _ i β
  obtain ⟨H', hH'⟩ := exists_coeffsSmall_sub_mapSubring O' H fun i β => by
    rw [hHc]; exact h3 _ (Subtype.mem _) c hcO hc0 (hcf i β)
  have hδ2 := hH'.maxCoeffNorm_lt_one
  have eF : mapSubring O' F = C (MvPolynomial.C c) * H := by
    rw [hH, ← mul_assoc, ← C_mul, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0]; simp
  have hnd : ¬ reduction I G ∣ reduction I S * reduction I H' := by
    intro hd
    have hr : reduction I ((S * H') %ₘ G) = 0 := by
      have e0 : reduction I ((S * H') %ₘ G) = (reduction I (S * H')) %ₘ reduction I G := Polynomial.map_modByMonic _ hGm
      rw [e0, map_mul]; exact (Polynomial.modByMonic_eq_zero_iff_dvd hredG).2 hd
    have hδ1 := hred0 hr
    have e4 : mapSubring O' (Nl (l + 2)) = C (MvPolynomial.C c) *
        ((mapSubring O' S * mapSubring O' H') %ₘ mapSubring O' G + (mapSubring O' S * (H - mapSubring O' H')) %ₘ mapSubring O' G) := by
      rw [hstep (l + 1), hiO_mod, map_mul, ← hF, eF, ← Polynomial.add_modByMonic, ← mul_add, add_sub_cancel, mul_left_comm,
        ← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul]
    have hb : CoeffsBounded w (mapSubring O' (Nl (l + 2))) (w c * max (maxCoeffNorm w (mapSubring O' ((S * H') %ₘ G))) (maxCoeffNorm w (H - mapSubring O' H'))) := by
      rw [e4]
      refine CoeffsBounded.C_mul (MvCoeffsBounded.const c) (CoeffsBounded.add (CoeffsBounded.mono ?_ (le_max_left _ _)) (CoeffsBounded.mono ?_ (le_max_right _ _)))
      · have e8 : mapSubring O' ((S * H') %ₘ G) = (mapSubring O' S * mapSubring O' H') %ₘ mapSubring O' G := by rw [hiO_mod, map_mul]
        rw [← e8]; exact coeffsBounded_maxCoeffNorm _
      · have := CoeffsBounded.modByMonic hGi hGi1 ((coeffsBounded_mapSubring h1 S).mul (coeffsBounded_maxCoeffNorm (w := w) (H - mapSubring O' H')))
        rwa [one_mul] at this
    have hlt : lam (l + 2) < lam (l + 1) := by
      calc lam (l + 2) ≤ w c * max (maxCoeffNorm w (mapSubring O' ((S * H') %ₘ G))) (maxCoeffNorm w (H - mapSubring O' H')) := by
            rw [hlam]; exact maxCoeffNorm_le hb
        _ < w c * 1 := mul_lt_mul_of_pos_left (max_lt hδ1 hδ2) hwc0
        _ = lam (l + 1) := by rw [mul_one, hc, hlam, hF]
    exact hlt.ne hl
  obtain ⟨a'b, b'b, ηb, hηb, hbez'⟩ := hU (reduction I H') hnd
  obtain ⟨a', rfl⟩ := reduction_surjective I a'b
  obtain ⟨b', rfl⟩ := reduction_surjective I b'b
  obtain ⟨η, rfl⟩ := MvPolynomial.map_surjective _ (Ideal.Quotient.mk_surjective (I := I)) ηb
  obtain ⟨e', he'⟩ : ∃ e', e' = b' * S * H' - C η * S + a' * G := ⟨_, rfl⟩
  have hre' : reduction I e' = 0 := by
    rw [he']; simp only [map_sub, map_add, map_mul, reduction_C]
    rw [hGb]; linear_combination (reduction I S) * hbez'
  have hδ4 := hred0 hre'
  obtain ⟨β₁, hβ₁⟩ := hunit hηb
  refine ⟨S ^ (l + 1), F, by rw [map_pow, map_pow, hS1, one_pow], by rw [hF, hev, map_pow], fun M hM i β => (hcf i β).trans ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hε : max (max (maxCoeffNorm w (H - mapSubring O' H')) (maxCoeffNorm w (mapSubring O' e'))) (M / w c) < 1 :=
    max_lt (max_lt hδ2 hδ4) ((div_lt_one hwc0).2 hlt)
  obtain ⟨y', hy', hbig⟩ := exists_valuation_lt_one_lt_valuation_eval hz0 hz1 (MvPolynomial.map O'.subtype η) β₁
    (by rw [MvPolynomial.coeff_map]; exact hβ₁) hε
  have hy'le : ∀ j, w (y' j) ≤ 1 := fun j => (hy' j).le
  have hcy : ∀ j, SameResidue w (y j) (y' j) := fun j => ⟨hyle j, hy'le j, (w.map_sub _ _).trans_lt (max_lt (hy j) (hy' j))⟩
  have hg : w (((mapSubring O' G).map (MvPolynomial.eval y')).eval θ) < 1 := by
    have e5 : ((mapSubring O' G).map (MvPolynomial.eval y')).eval θ = evalSubring O' y' θ G := by
      rw [evalSubring_eq_evalField_mapSubring, Polynomial.eval_map]; rfl
    rw [e5]
    have := (sameResidue_evalSubring h1 hcy ⟨hθ, hθ, by simp⟩ G).2.2
    rwa [hG0, zero_sub, Valuation.map_neg] at this
  obtain ⟨Θ', hΘ0, hΘ1⟩ := exists_root_valuation_sub_lt_one _ (hGi.map _) θ hg
  have hroot : evalSubring O' y' Θ' G = 0 := by rw [evalSubring_eq_evalField_mapSubring, ← hΘ0, Polynomial.eval_map]; rfl
  have hΘle : w Θ' ≤ 1 := by
    have e0 : Θ' = (Θ' - θ) + θ := by ring
    rw [e0]; exact (w.map_add _ _).trans (max_le hΘ1.le hθ)
  have hcθ : SameResidue w θ Θ' := ⟨hθ, hΘle, by rw [← Valuation.map_neg, neg_sub]; exact hΘ1⟩
  have hMp := hM y' Θ' hy' hΘ1 hroot
  have hS' : w (evalSubring O' y' Θ' S) = 1 := by
    have := (sameResidue_evalSubring h1 hcy hcθ S).2.2
    rw [← hS1]
    refine w.map_eq_of_sub_lt ?_
    rw [hS1, ← Valuation.map_neg, neg_sub]; exact this
  obtain ⟨ηv, hηv⟩ : ∃ ηv, ηv = MvPolynomial.eval y' (MvPolynomial.map O'.subtype η) := ⟨_, rfl⟩
  rw [← hηv] at hbig
  have hCη : evalSubring O' y' Θ' (C η) = ηv := by
    rw [hηv, MvPolynomial.eval_map]; simp [evalSubring]
  have hE : evalSubring O' y' Θ' b' * evalSubring O' y' Θ' S * evalSubring O' y' Θ' H' = ηv * evalSubring O' y' Θ' S + evalSubring O' y' Θ' e' := by
    rw [he']; simp only [map_sub, map_add, map_mul, hroot, hCη]; ring
  have hle1 : ∀ P, w (evalSubring O' y' Θ' P) ≤ 1 := fun P => by rw [evalSubring_eq_evalField_mapSubring]; exact (coeffsBounded_mapSubring h1 P).valuation_evalField_le hy'le hΘle
  have he'le : w (evalSubring O' y' Θ' e') ≤ maxCoeffNorm w (mapSubring O' e') := by rw [evalSubring_eq_evalField_mapSubring]; exact (coeffsBounded_maxCoeffNorm _).valuation_evalField_le hy'le hΘle
  have hη1 : maxCoeffNorm w (mapSubring O' e') < w ηv := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hbig
  have hη2 : maxCoeffNorm w (H - mapSubring O' H') < w ηv := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hbig
  have hη3 : M / w c < w ηv := lt_of_le_of_lt (le_max_right _ _) hbig
  have hH'ge : w ηv ≤ w (evalSubring O' y' Θ' H') := by
    have e6 : w (ηv * evalSubring O' y' Θ' S + evalSubring O' y' Θ' e') = w ηv := by
      rw [w.map_add_eq_of_lt_left (by rw [map_mul, hS', mul_one]; exact he'le.trans_lt hη1), map_mul, hS', mul_one]
    rw [← e6, ← hE, map_mul, map_mul, hS', mul_one]
    exact mul_le_of_le_one_left' (hle1 b')
  have hHv : w (evalField y' Θ' H) = w (evalSubring O' y' Θ' H') := by
    have e7 : evalField y' Θ' H = evalSubring O' y' Θ' H' + evalField y' Θ' (H - mapSubring O' H') := by
      rw [evalSubring_eq_evalField_mapSubring, ← map_add]; congr 1; ring
    rw [e7]
    exact w.map_add_eq_of_lt_left (((coeffsBounded_maxCoeffNorm _).valuation_evalField_le hy'le hΘle).trans_lt (hη2.trans_le hH'ge))
  have hFv : evalSubring O' y' Θ' F = c * evalField y' Θ' H := by
    rw [evalSubring_eq_evalField_mapSubring, eF, map_mul]; congr 1; simp [evalField]
  have hFN : evalSubring O' y' Θ' F = evalSubring O' y' Θ' S ^ (l + 1) * evalSubring O' y' Θ' N := by
    rw [hF, hNl, map_modByMonic_eq_of_map_eq_zero _ hroot, map_mul, map_pow]
  have hNv : w (evalSubring O' y' Θ' N) = w c * w (evalSubring O' y' Θ' H') := by
    have := congrArg w hFN
    rw [hFv, map_mul, map_mul, map_pow, hS', one_pow, one_mul, hHv] at this
    exact this.symm
  have h9 : M < w (evalSubring O' y' Θ' N) := by
    rw [hNv, mul_comm]
    exact ((div_lt_iff₀ hwc0).1 hη3).trans_le (mul_le_mul' hH'ge le_rfl)
  exact absurd hMp (not_le.2 h9)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueMonomialDecomposition
