import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.TorusCoaction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.TorusCoactionNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous MvPolynomial DirectSum
universe u

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem exists_map_eq_of_coeff_mem_range {K : Type u} [Field K] {j : ℕ} (A : Type u) [CommRing A] [Algebra A K]
    (p : MvPolynomial (Fin j) K) (h : ∀ m, p.coeff m ∈ Set.range (algebraMap A K)) :
    ∃ q : MvPolynomial (Fin j) A, MvPolynomial.map (algebraMap A K) q = p := by
  have : p ∈ Set.range (MvPolynomial.map (σ := Fin j) (algebraMap A K)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact h m
  exact this

theorem pow_mul_mul_div_pow_eq {L : Type u} [Field L] (i d : ℕ) (T c α β : L) (hβ : β ≠ 0) :
    T ^ d * c * (T * α / β) ^ i = T ^ (i + d) / β ^ (i + d) * (c * α ^ i * β ^ d) := by
  have hb : β ^ i ≠ 0 := pow_ne_zero _ hβ
  have hd : β ^ d ≠ 0 := pow_ne_zero _ hβ
  rw [div_pow, mul_pow, pow_add, pow_add]
  field_simp

theorem isHomogeneous_normalization {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading k K j) {A : Subalgebra k K} (hA : G.IsHomogeneous A) (hfrac : IsFractionField A) :
    G.IsHomogeneous (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := by
  classical
  intro x hx
  have hxI : IsIntegral A x := mem_normalization_iff_isIntegral.1 hx
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hle : (⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A) ≤ ⨆ l, G.pc l := iSup_mono fun l => inf_le_left
  have hAS : ∀ {z : K}, z ∈ A → ∃ r : DirectSumPieces G, inclusion G r = z := fun hz =>
    exists_inclusion_eq_of_mem_iSup G (hle (hA (show _ ∈ Subalgebra.toSubmodule A from hz)))
  obtain ⟨f, hfm, hf0⟩ := hxI
  set n := f.natDegree with hn
  choose rc hrc using fun i => hAS (f.coeff i).2
  obtain ⟨ra, hra⟩ := hAS ha
  obtain ⟨rb, hrb⟩ := hAS hb
  have eK : a ^ n + ∑ i ∈ Finset.range n, ((f.coeff i : A) : K) * a ^ i * b ^ (n - i) = 0 := by
    have e0 := hf0
    rw [hfm.as_sum, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum] at e0
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow] at e0
    have e1 := congrArg (fun z => b ^ n * z) e0
    simp only [mul_zero, mul_add, Finset.mul_sum] at e1
    rw [← e1]
    congr 1
    · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hb0)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := le_of_lt (Finset.mem_range.1 hi)
      rw [← Nat.add_sub_cancel' hi', pow_add, Nat.add_sub_cancel_left, div_pow]
      field_simp
      rw [mul_comm]; rfl
  have eR : ra ^ n + ∑ i ∈ Finset.range n, rc i * ra ^ i * rb ^ (n - i) = 0 := by
    apply inclusion_injective G
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, hra, hrb, hrc]
    exact eK
  set α := coaction G ra with hα
  set β := coaction G rb with hβ
  have eL : α ^ n + ∑ i ∈ Finset.range n, coaction G (rc i) * α ^ i * β ^ (n - i) = 0 := by
    have := congrArg (coaction G) eR
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using this
  set M : ℕ := negativeDegreeBound G ra + negativeDegreeBound G rb + ∑ i ∈ Finset.range n, negativeDegreeBound G (rc i) with hM
  have bM : ∀ r : DirectSumPieces G, negativeDegreeBound G r ≤ M → ∀ l ∈ r.support, ∀ i, -(M : ℤ) ≤ l i := by
    intro r hr l hl i
    have := neg_negativeDegreeBound_le G r hl i
    have h2 : (negativeDegreeBound G r : ℤ) ≤ M := by exact_mod_cast hr
    omega
  obtain ⟨pa, hpa1, hpa2, hpa3⟩ := exists_mvPolynomial_lift_coaction G ra M (bM ra (by omega))
  obtain ⟨pb, hpb1, hpb2, hpb3⟩ := exists_mvPolynomial_lift_coaction G rb M (bM rb (by omega))
  have hcM : ∀ i ∈ Finset.range n, negativeDegreeBound G (rc i) ≤ M := by
    intro i hi
    have := Finset.single_le_sum (f := fun i => negativeDegreeBound G (rc i)) (fun _ _ => Nat.zero_le _) hi
    omega
  choose! pcf hpcf using fun i (hi : i ∈ Finset.range n) => exists_mvPolynomial_lift_coaction G (rc i) M (bM (rc i) (hcM i hi))
  set T : RationalFunctionField K j := laurentMonomial (constVector M) with hT
  have hT0 : T ≠ 0 := laurentMonomial_ne_zero _
  have hMv : ∀ i, 0 ≤ (constVector M : Fin j → ℤ) i := fun i => by simp [constVector]
  set Tp : MvPolynomial (Fin j) K := monomial (degreeToExponent (constVector M)) 1 with hTp
  have hTpL : algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j) Tp = T := by
    rw [hTp, algebraMap_monomial, exponentToDegree_degreeToExponent hMv, map_one, map_one, one_mul]
  have hpb0 : pb ≠ 0 := by
    intro h; apply hb0; rw [← hrb, ← hpb3, h, map_zero]
  have hβ0 : β ≠ 0 := by
    intro h; apply hpb0
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [hpb1, show coaction G rb = β from rfl, h, mul_zero, map_zero]
  set Y : RationalFunctionField K j := T * α / β with hY
  have eY : Y ^ n + ∑ i ∈ Finset.range n, T ^ (n - i) * coaction G (rc i) * Y ^ i = 0 := by
    have e2 : Y ^ n + ∑ i ∈ Finset.range n, T ^ (n - i) * coaction G (rc i) * Y ^ i =
        T ^ n / β ^ n * (α ^ n + ∑ i ∈ Finset.range n, coaction G (rc i) * α ^ i * β ^ (n - i)) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [hY, div_pow, mul_pow]; field_simp
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ n := le_of_lt (Finset.mem_range.1 hi)
        rw [pow_mul_mul_div_pow_eq i (n - i) T _ α β hβ0, Nat.add_sub_cancel' hi']
    rw [e2, eL, mul_zero]
  have hcA : ∀ i ∈ Finset.range n, ∀ m, (pcf i).coeff m ∈ Set.range (algebraMap A K) := by
    intro i hi m
    rw [(hpcf i hi).2.1 m]
    exact ⟨⟨_, piece_coe_mem_of_isHomogeneous G hA (rc i) (by rw [hrc]; exact (f.coeff i).2) _⟩, rfl⟩
  choose! qc hqc using fun i (hi : i ∈ Finset.range n) => exists_map_eq_of_coeff_mem_range A (pcf i) (hcA i hi)
  set TpA : MvPolynomial (Fin j) A := monomial (degreeToExponent (constVector M)) 1 with hTpA
  have hTpA' : MvPolynomial.map (algebraMap A K) TpA = Tp := by
    rw [hTpA, MvPolynomial.map_monomial, map_one]
  set Fa : Polynomial (MvPolynomial (Fin j) A) := Polynomial.X ^ n +
    ∑ i ∈ Finset.range n, Polynomial.C (TpA ^ (n - i - 1) * qc i) * Polynomial.X ^ i with hFa
  have hFam : Fa.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Finset.sum_range (fun i => Polynomial.C (TpA ^ (n - i - 1) * qc i) * Polynomial.X ^ i)]
    exact Polynomial.degree_sum_fin_lt _
  have hgc : ∀ i ∈ Finset.range n, (algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j)).comp
      (algebraMap (MvPolynomial (Fin j) A) (MvPolynomial (Fin j) K)) (TpA ^ (n - i - 1) * qc i) =
      T ^ (n - i) * coaction G (rc i) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.1 hi
    rw [RingHom.comp_apply, MvPolynomial.algebraMap_def, map_mul, map_pow, hTpA', hqc i hi, map_mul, map_pow,
      hTpL, (hpcf i hi).1, ← mul_assoc, ← pow_succ, Nat.sub_one_add_one (by omega)]
  have heval : Polynomial.eval₂ ((algebraMap (MvPolynomial (Fin j) K) (RationalFunctionField K j)).comp
      (algebraMap (MvPolynomial (Fin j) A) (MvPolynomial (Fin j) K))) Y Fa = 0 := by
    rw [hFa, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [← eY]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hgc i hi]
  have hYint : IsIntegral (MvPolynomial (Fin j) K) Y :=
    ⟨Fa.map (algebraMap (MvPolynomial (Fin j) A) (MvPolynomial (Fin j) K)), hFam.map _,
      by rw [Polynomial.eval₂_map]; exact heval⟩
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.isIntegral_iff.1 hYint
  have hpint : IsIntegral (MvPolynomial (Fin j) A) p := by
    refine ⟨Fa, hFam, ?_⟩
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [Polynomial.hom_eval₂, map_zero, hp]
    exact heval
  have hcoefI := MvPolynomial.isIntegral_iff_isIntegral_coeff.1 hpint
  have hprod : p * pb = Tp * pa := by
    apply IsFractionRing.injective (MvPolynomial (Fin j) K) (RationalFunctionField K j)
    rw [map_mul, map_mul, hp, hpb1, hTpL, hpa1, hY]
    change T * α / β * (T * β) = T * (T * α)
    field_simp
  have hhom := coeff_mem_piece_of_mul_eq G (-(constVector M)) (-(constVector M) - constVector M) p.support.card p pb (Tp * pa) le_rfl hpb0 hprod
    (fun m => by rw [hpb2]; exact mem_piece_of_eq G (sub_eq_add_neg _ _) (rb _).2)
    (fun m => by
      rw [hTp, coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul, hpa2]
        refine mem_piece_of_eq G ?_ (ra _).2
        rw [exponentToDegree_sub hle, exponentToDegree_degreeToExponent hMv]; abel
      · exact (G.pc _).zero_mem)
  have hev := congrArg (eval fun _ => (1 : K)) hprod
  rw [map_mul, map_mul, hpb3, hpa3, hra, hrb] at hev
  have hT1 : eval (fun _ => (1 : K)) Tp = 1 := by simp [hTp, eval_monomial]
  rw [hT1, one_mul] at hev
  have hx1 : a / b = ∑ m ∈ p.support, p.coeff m := by
    rw [div_eq_iff hb0, ← hev, MvPolynomial.eval_eq]
    simp
  rw [hx1]
  exact Submodule.sum_mem _ fun m _ => Submodule.mem_iSup_of_mem _
    (Submodule.mem_inf.2 ⟨hhom m, mem_normalization_iff_isIntegral.2 (hcoefI m)⟩)

theorem normalizationIsHomogeneous (k : Type u) [CommRing k] : NormalizationIsHomogeneous k :=
  fun {_} _ _ {_} {G} {_} hA _ hfrac => isHomogeneous_normalization G hA hfrac

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.TorusCoactionNormalization

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe v

theorem normalizationIsHomogeneous_of_isNoetherianRing (k : Type v) [CommRing k] [IsDomain k] [IsNoetherianRing k] (hN : NormalizationIsFiniteChart k) :
    NormalizationIsHomogeneous k :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.TorusCoactionNormalization.normalizationIsHomogeneous k

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
