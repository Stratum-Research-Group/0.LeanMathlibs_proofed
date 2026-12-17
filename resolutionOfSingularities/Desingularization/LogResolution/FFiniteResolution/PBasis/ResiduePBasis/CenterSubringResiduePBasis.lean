import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.CenterResidueField
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

universe u

section
variable (p : ℕ) [hp : Fact p.Prime]
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)
  [Algebra κ (Desingularization.restrict w L).valuationSubring] [IsScalarTower κ (Desingularization.restrict w L).valuationSubring L]
  (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

theorem coe_sum_pMonomial_mul_pow_intermediateField {ι : Type} [Fintype ι] [DecidableEq ι]
    (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring)) (u : ι → k1)
    (c : (ι → Fin p) → k1) :
    ((∑ I, pMonomial p u I * c I ^ p : k1) : ResidueField (Desingularization.restrict w L).valuationSubring) =
      ∑ I, pMonomial p (fun i => (u i : ResidueField (Desingularization.restrict w L).valuationSubring)) I *
        (c I : ResidueField (Desingularization.restrict w L).valuationSubring) ^ p := by
  have := k1.val.toRingHom.map_finsetSum (fun I => pMonomial p u I * c I ^ p) Finset.univ
  simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at this
  exact this

theorem centerSubring_residuePBasis_of_isPBasis {ι : Type} [Fintype ι] [DecidableEq ι]
    (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring))
    (hin : ∀ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x ∈ k1)
    (hon : ∀ y ∈ k1, ∃ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x = y)
    (u : ι → centerLocalizationSubring w D) (hpb : IsPBasis p (fun i => (⟨centerLocalizationToResidueField w L D hD (u i), hin _⟩ : k1))) :
    (∀ i, ((u i : centerLocalizationSubring w D) : Ω) ∈ centerLocalizationSubring w D ∧ w (u i : Ω) = 1) ∧
    (∀ g ∈ centerLocalizationSubring w D, ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ centerLocalizationSubring w D) ∧
      w (g - ∑ I, (∏ i, (u i : Ω) ^ (I i : ℕ)) * a I ^ p) < 1) ∧
    ∀ a : (ι → Fin p) → Ω, (∀ I, a I ∈ centerLocalizationSubring w D) →
      w (∑ I, (∏ i, (u i : Ω) ^ (I i : ℕ)) * a I ^ p) < 1 → ∀ I, w (a I) < 1 := by
  have hind := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.isPIndependent_of_isPBasis p hpb
  refine ⟨fun i => ⟨(u i).2, ?_⟩, ?_, ?_⟩
  · refine (centerResidueMap_ne_zero_iff w L D hD (u i)).1 fun h0 => ne_zero_of_isPIndependent p hind i ?_
    exact Subtype.ext h0
  · intro g hg
    obtain ⟨c, hc, -⟩ := hpb ⟨centerLocalizationToResidueField w L D hD ⟨g, hg⟩, hin _⟩
    choose A hA using fun I => hon (c I : ResidueField (Desingularization.restrict w L).valuationSubring) (c I).2
    refine ⟨fun I => (A I : Ω), fun I => (A I).2, ?_⟩
    have h0 : centerLocalizationToResidueField w L D hD (⟨g, hg⟩ - ∑ I, pMonomial p u I * A I ^ p) = 0 := by
      have hc' := congrArg (fun y : k1 => (y : ResidueField (Desingularization.restrict w L).valuationSubring)) hc
      simp only at hc'
      rw [coe_sum_pMonomial_mul_pow_intermediateField] at hc'
      rw [map_sub, map_sum]
      simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial, hA]
      rw [hc']
      exact sub_self _
    rw [centerResidueMap_eq_zero_iff] at h0
    have e : ((⟨g, hg⟩ - ∑ I, pMonomial p u I * A I ^ p : centerLocalizationSubring w D) : Ω) =
        g - ∑ I, (∏ i, (u i : Ω) ^ (I i : ℕ)) * (A I : Ω) ^ p := by
      rw [show ((⟨g, hg⟩ - ∑ I, pMonomial p u I * A I ^ p : centerLocalizationSubring w D) : Ω) =
        g - ((∑ I, pMonomial p u I * A I ^ p : centerLocalizationSubring w D) : Ω) from rfl, coe_sum_pMonomial_mul_pow_centerSubring]; rfl
    rwa [e] at h0
  · intro a ha hs I
    let A : (ι → Fin p) → centerLocalizationSubring w D := fun I => ⟨a I, ha I⟩
    have h0 : centerLocalizationToResidueField w L D hD (∑ I, pMonomial p u I * A I ^ p) = 0 := by
      rw [centerResidueMap_eq_zero_iff, coe_sum_pMonomial_mul_pow_centerSubring]; exact hs
    rw [map_sum] at h0
    simp only [map_mul, map_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.map_pMonomial] at h0
    have h1 : (∑ I, pMonomial p (fun i => (⟨centerLocalizationToResidueField w L D hD (u i), hin _⟩ : k1)) I *
        (⟨centerLocalizationToResidueField w L D hD (A I), hin _⟩ : k1) ^ p) = 0 := by
      apply Subtype.ext
      rw [coe_sum_pMonomial_mul_pow_intermediateField]
      exact h0
    have h2 := hind _ h1 I
    have h3 : centerLocalizationToResidueField w L D hD (A I) = 0 := congrArg Subtype.val h2
    exact (centerResidueMap_eq_zero_iff w L D hD (A I)).1 h3

end

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω)
  [Algebra κ (Desingularization.restrict w L).valuationSubring] [IsScalarTower κ (Desingularization.restrict w L).valuationSubring L]
  (D : Subalgebra κ Ω) (hD : ∀ x ∈ D, x ∈ L ∧ w x ≤ 1)

theorem exists_mvPolynomial_valuation_lt_one_of_isAlgebraic (k1 : IntermediateField κ (ResidueField (Desingularization.restrict w L).valuationSubring))
    (hon : ∀ y ∈ k1, ∃ x : centerLocalizationSubring w D, centerLocalizationToResidueField w L D hD x = y)
    (halg : ∀ y : ResidueField (Desingularization.restrict w L).valuationSubring, IsAlgebraic k1 y) (W : Fin 0 → L) :
    ∀ g ∈ (L : Set Ω), w g ≤ 1 → ∃ P : MvPolynomial (Option (Fin 0)) Ω, (∀ m, P.coeff m ∈ centerLocalizationSubring w D) ∧
      (∃ m, w (P.coeff m) = 1) ∧
      w (MvPolynomial.eval (fun o => Option.elim o g (fun i => (W i : Ω))) P) < 1 := by
  classical
  intro g hgL hg1
  let G : unitBallSubring w L := ⟨g, hgL, hg1⟩
  obtain ⟨q, hq0, hq⟩ := halg (unitBallResidue w L G)
  choose A hA using fun i => hon ((q.coeff i : k1) : ResidueField (Desingularization.restrict w L).valuationSubring)
    (q.coeff i).2
  let n := q.natDegree
  let P : MvPolynomial (Option (Fin 0)) Ω :=
    ∑ i ∈ Finset.range (n + 1), MvPolynomial.monomial (Finsupp.single none i) ((A i : Ω))
  have hcoeff : ∀ m, P.coeff m =
      ∑ i ∈ Finset.range (n + 1), if Finsupp.single none i = m then (A i : Ω) else 0 := by
    intro m
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine ⟨P, fun m => ?_, ⟨Finsupp.single none n, ?_⟩, ?_⟩
  · rw [hcoeff]
    exact Subring.sum_mem _ fun i _ => by
      split_ifs
      · exact (A i).2
      · exact Subring.zero_mem _
  · rw [hcoeff, Finset.sum_eq_single n]
    · rw [if_pos rfl]
      refine (centerResidueMap_ne_zero_iff w L D hD (A n)).1 ?_
      rw [hA]
      intro h0
      apply hq0
      have : q.leadingCoeff = 0 := Subtype.ext h0
      exact Polynomial.leadingCoeff_eq_zero.1 this
    · intro i _ hi
      rw [if_neg]
      intro h; apply hi
      have := congrArg (fun f => f none) h
      simpa using this
    · intro h; exact absurd (Finset.self_mem_range_succ n) h
  · have he : MvPolynomial.eval (fun o => Option.elim o g (fun i => (W i : Ω))) P =
        ∑ i ∈ Finset.range (n + 1), (A i : Ω) * g ^ i := by
      simp [P, MvPolynomial.eval_monomial, Finsupp.prod_single_index]
    rw [he]
    let S : unitBallSubring w L := ∑ i ∈ Finset.range (n + 1), centerLocalizationToUnitBall w L D hD (A i) * G ^ i
    have hS : (S : Ω) = ∑ i ∈ Finset.range (n + 1), (A i : Ω) * g ^ i := by
      have := map_sum (unitBallSubring w L).subtype (fun i => centerLocalizationToUnitBall w L D hD (A i) * G ^ i) (Finset.range (n + 1))
      simp only [map_mul, map_pow] at this
      exact this
    rw [← hS, ← unitBallResidue_eq_zero_iff]
    have : unitBallResidue w L S = Polynomial.aeval (unitBallResidue w L G) q := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [S, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def]
      congr 1
      show centerLocalizationToResidueField w L D hD (A i) = _
      rw [hA]
      rfl
    rw [this, hq]

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
