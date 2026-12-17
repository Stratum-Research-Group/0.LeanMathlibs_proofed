import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.ValuationPBasis

section
variable {K : Type u} [Field K] {v : Valuation K ℝ≥0}

theorem multiplicativelyIndependentValues_of_isValueGroupModPBasis {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {x : Fin m → K}
    (hx : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x) : Desingularization.MultiplicativelyIndependentValues v x := by
  obtain ⟨hx0, -, hx3⟩ := hx
  refine ⟨hx0, ?_⟩
  have hv0 : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx0 i
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hdiv : ∀ a : Fin m → ℤ, ∏ i, v (x i) ^ a i = 1 → ∀ i, (p : ℤ) ∣ a i := by
    intro a ha
    let r : Fin m → Fin p := fun i => ⟨(a i % p).toNat, by
      have h1 := Int.emod_nonneg (a i) hpos.ne'
      have h2 := Int.emod_lt_of_pos (a i) hpos
      omega⟩
    let q : Fin m → ℤ := fun i => a i / p
    have hrq : ∀ i, ((r i : ℕ) : ℤ) = a i - p * q i := fun i => by
      have h1 := Int.emod_nonneg (a i) hpos.ne'
      simp only [r, q, Int.toNat_of_nonneg h1]
      exact Int.emod_def _ _
    let z : K := ∏ i, x i ^ (-q i)
    have hz : z ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
    have hvz : v z ^ p = ∏ i, v (x i) ^ ((r i : ℕ) : ℤ) := by
      simp only [z, map_prod, map_zpow₀, hrq]
      rw [← Finset.prod_pow]
      have : ∏ i, v (x i) ^ (a i - p * q i) = (∏ i, v (x i) ^ a i) * ∏ i, (v (x i) ^ (-q i)) ^ p := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hv0 i)]
        congr 1; ring
      rw [this, ha, one_mul]
    have h0 := hx3 r z (by rw [hvz]; simp)
    intro i
    have hri : ((r i : ℕ) : ℤ) = 0 := by simp [h0]
    rw [hrq] at hri
    exact ⟨q i, by linarith⟩
  have hall : ∀ N : ℕ, ∀ a : Fin m → ℤ, ∏ i, v (x i) ^ a i = 1 → ∀ i, ((p : ℤ) ^ N) ∣ a i := by
    intro N
    induction N with
    | zero => intro a _ i; simp
    | succ N ih =>
      intro a ha i
      have hd := hdiv a ha
      let a' : Fin m → ℤ := fun i => a i / p
      have ha' : ∀ i, a i = p * a' i := fun i => (Int.mul_ediv_cancel' (hd i)).symm
      have h1 : ∏ i, v (x i) ^ a' i = 1 := by
        have h2 : (∏ i, v (x i) ^ a' i) ^ p = 1 := by
          rw [← Finset.prod_pow]
          rw [← ha]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [← zpow_natCast, ← zpow_mul, ha' i]
          ring_nf
        exact (pow_eq_one_iff_of_nonneg (by positivity) hp.out.ne_zero).1 h2
      obtain ⟨c, hc⟩ := ih a' h1 i
      exact ⟨c, by rw [ha' i, hc, pow_succ]; ring⟩
  intro a ha
  funext i
  have h := hall ((a i).natAbs + 1) a ha i
  refine Int.eq_zero_of_abs_lt_dvd h ?_
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have h3 : |a i| < (2 : ℤ) ^ ((a i).natAbs + 1) := by
    rw [Int.abs_eq_natAbs]
    have := Nat.lt_two_pow_self (n := (a i).natAbs + 1)
    exact_mod_cast (Nat.lt_succ_self _).trans this
  exact h3.trans_le (pow_le_pow_left₀ (by norm_num) h2 _)

theorem eq_of_valuation_monomial_eq {m : ℕ} {x : Fin m → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) {β β' : Fin m →₀ ℕ}
    (h : v (∏ i, x i ^ β i) = v (∏ i, x i ^ β' i)) : β = β' := by
  have hv0 : ∀ i, v (x i) ≠ 0 := fun i => by simpa using hx.1 i
  have h1 : ∏ i, v (x i) ^ ((β i : ℤ) - β' i) = 1 := by
    have : ∏ i, v (x i) ^ ((β i : ℤ) - β' i) = (∏ i, v (x i) ^ β i) * (∏ i, v (x i) ^ β' i)⁻¹ := by
      rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [zpow_sub₀ (hv0 i), zpow_natCast, zpow_natCast, div_eq_mul_inv]
    rw [this]
    simp only [map_prod, map_pow] at h
    rw [h, mul_inv_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hv0 i)
  have h2 := hx.2 _ h1
  ext i
  have := congrFun h2 i
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact_mod_cast this

set_option maxHeartbeats 600000 in
theorem valuation_sum_value_monomials_eq_sup {m : ℕ} {x : Fin m → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) (S : Finset (Fin m →₀ ℕ)) (hS : S.Nonempty)
    (y : (Fin m →₀ ℕ) → K) (hy : ∀ β ∈ S, v (y β) = 1) :
    v (∑ β ∈ S, y β * ∏ i, x i ^ β i) = S.sup' hS fun β => v (∏ i, x i ^ β i) := by
  classical
  obtain ⟨β0, hβ0, hmax⟩ := S.exists_max_image (fun β => v (∏ i, x i ^ β i)) hS
  have hval : ∀ β ∈ S, v (y β * ∏ i, x i ^ β i) = v (∏ i, x i ^ β i) := fun β hβ => by
    rw [map_mul, hy β hβ, one_mul]
  rw [Valuation.map_sum_eq_of_lt v hβ0, hval β0 hβ0]
  · apply le_antisymm
    · exact Finset.le_sup' (s := S) (fun β => v (∏ i, x i ^ β i)) hβ0
    · exact Finset.sup'_le hS (fun β => v (∏ i, x i ^ β i)) hmax
  · intro β hβ
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hβ
    rw [hval β hβ.1, hval β0 hβ0]
    exact lt_of_le_of_ne (hmax β hβ.1) fun h => hβ.2 (eq_of_valuation_monomial_eq hx h)

variable (kap : Subfield K)

theorem algebraicIndependent_of_multiplicativelyIndependentValues (htr : ∀ c ∈ kap, c ≠ 0 → v c = 1) {m : ℕ} {x : Fin m → K} (hx : Desingularization.MultiplicativelyIndependentValues v x) :
    AlgebraicIndependent kap x := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have hS : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hne (MvPolynomial.support_eq_empty.1 h)
  have h1 : MvPolynomial.aeval x P = ∑ β ∈ P.support, ((MvPolynomial.coeff β P : kap) : K) * ∏ i, x i ^ β i := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have h2 := valuation_sum_value_monomials_eq_sup hx P.support hS (fun β => ((MvPolynomial.coeff β P : kap) : K)) fun β hβ =>
    htr _ (MvPolynomial.coeff β P).2 (by
      have := (MvPolynomial.mem_support_iff.1 hβ)
      exact_mod_cast this)
  rw [← h1, hP, map_zero] at h2
  obtain ⟨β, hβ, -⟩ := P.support.exists_max_image (fun β => v (∏ i, x i ^ β i)) hS
  have h3 := Finset.le_sup' (fun β => v (∏ i, x i ^ β i)) hβ
  rw [← h2] at h3
  have h4 : v (∏ i, x i ^ β i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [map_pow]; exact pow_ne_zero _ (by simpa using hx.1 i)
  exact h4 (le_antisymm h3 (by positivity))

theorem algebraicIndependent_of_algebraicIndependentResidues {m : ℕ} {W : Fin m → K} (hW : Desingularization.AlgebraicIndependentResidues kap v W) : AlgebraicIndependent kap W := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  have := hW P hne
  rw [hP, map_zero] at this
  exact zero_ne_one this

theorem valuation_sum_residue_value_monomials_eq_sup (htr : ∀ c ∈ kap, c ≠ 0 → v c = 1) {b r : ℕ} {W : Fin b → K} {x : Fin r → K}
    (hW : Desingularization.AlgebraicIndependentResidues kap v W) (hx : Desingularization.MultiplicativelyIndependentValues v x) (c : ((Fin b →₀ ℕ) × (Fin r →₀ ℕ)) →₀ K)
    (hck : ∀ ab, c ab ∈ kap) (hc : c ≠ 0) :
    v (c.sum fun ab y => y * (∏ i : Fin b, W i ^ ab.1 i) * ∏ i : Fin r, x i ^ ab.2 i) =
      c.support.sup' (Finsupp.support_nonempty_iff.mpr hc) fun ab => v (∏ i : Fin r, x i ^ ab.2 i) := by
  classical
  set B := c.support.image Prod.snd with hBdef
  have hB : B.Nonempty := (Finsupp.support_nonempty_iff.mpr hc).image _
  let Pβ : (Fin r →₀ ℕ) → MvPolynomial (Fin b) kap := fun β =>
    ∑ ab ∈ c.support.filter (fun ab => ab.2 = β), MvPolynomial.monomial ab.1 (⟨c ab, hck ab⟩ : kap)
  have hsum : (c.sum fun ab y => y * (∏ i : Fin b, W i ^ ab.1 i) * ∏ i : Fin r, x i ^ ab.2 i) =
      ∑ β ∈ B, MvPolynomial.aeval W (Pβ β) * ∏ i, x i ^ β i := by
    rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := B)
      (fun ab h => Finset.mem_image_of_mem _ h)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Pβ, map_sum, MvPolynomial.aeval_monomial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [(Finset.mem_filter.1 hab).2, Finsupp.prod_pow]
    rfl
  have hne : ∀ β ∈ B, Pβ β ≠ 0 := by
    intro β hβ h0
    obtain ⟨ab0, hab0, rfl⟩ := Finset.mem_image.1 hβ
    have h1 := congrArg (MvPolynomial.coeff ab0.1) h0
    rw [MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ab0] at h1
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at h1
      have h2 : c ab0 = 0 := congrArg Subtype.val h1
      exact (Finsupp.mem_support_iff.1 hab0) h2
    · intro ab hab hne'
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact hne' (Prod.ext h (Finset.mem_filter.1 hab).2)
    · intro h
      exact absurd (Finset.mem_filter.2 ⟨hab0, (rfl : ab0.2 = ab0.2)⟩) h
  rw [hsum, valuation_sum_value_monomials_eq_sup hx B hB _ fun β hβ => hW _ (hne β hβ)]
  exact Finset.sup'_image hB _

private theorem trdeg_finite_of_essFiniteType {F E : Type u} [Field F] [Field E] [Algebra F E] [Algebra.EssFiniteType F E] :
    Algebra.trdeg F E < Cardinal.aleph0 := by
  haveI : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra F E) E :=
    IsLocalization.isAlgebraic E (Algebra.EssFiniteType.submonoid F E)
  refine lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk F
    ((Algebra.EssFiniteType.finset F E : Finset E) : Set E) (alg := this)) ?_
  exact Cardinal.lt_aleph0_of_finite _

theorem essFiniteType_of_exists_finset_closure_eq_top (hfg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤) :
    Algebra.EssFiniteType kap K := by
  obtain ⟨S, hS⟩ := hfg
  rw [← IntermediateField.fg_top_iff]
  refine ⟨S, ?_⟩
  apply IntermediateField.toSubfield_injective
  rw [IntermediateField.adjoin_toSubfield, IntermediateField.top_toSubfield]
  convert hS using 3
  ext c
  simp only [Set.mem_range, Subtype.exists]
  constructor
  · rintro ⟨a, b, rfl⟩; exact b
  · intro h; exact ⟨c, h, rfl⟩

theorem card_le_trdeg_of_algebraicIndependent {m : ℕ} {x : Fin m → K} (hx : AlgebraicIndependent kap x) (D : ℕ)
    (hD : Algebra.trdeg kap K = D) : m ≤ D := by
  have h := hx.lift_cardinalMk_le_trdeg
  rw [hD] at h
  simpa using h

theorem pos_of_rationalRank_add_residueTrdeg_lt_trdeg {p : ℕ} [Fact p.Prime] [CharP K p] [CharP kap p]
    (hfg : ∃ S : Finset K, Subfield.closure ((kap : Set K) ∪ (S : Set K)) = ⊤)
    (htr : ∀ c ∈ kap, c ≠ 0 → v c = 1) {e b c : ℕ} (hk : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p kap e)
    {M : ℕ} (hK : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (e + b + c + M)) {W : Fin b → K} {x : Fin c → K} (hW : Desingularization.AlgebraicIndependentResidues kap v W)
    (hx : Desingularization.MultiplicativelyIndependentValues v x) (hcork : ((Desingularization.rationalRank v + Desingularization.residueTrdeg kap v : ℕ) : Cardinal.{u}) < Algebra.trdeg kap K) :
    0 < M := by
  haveI := essFiniteType_of_exists_finset_closure_eq_top kap hfg
  obtain ⟨D, hD⟩ := Cardinal.lt_aleph0.1 (trdeg_finite_of_essFiniteType (F := kap) (E := K))
  have h1 := Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg p kap K e D hk hD
  have h2 := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite p K (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.frobeniusFiniteOfHasPDegree p K _ hK)).2 _ _ hK h1
  have hbD : b ≤ Desingularization.residueTrdeg kap v := by
    refine le_csSup ⟨D, fun m ⟨W', hW'⟩ => card_le_trdeg_of_algebraicIndependent kap (algebraicIndependent_of_algebraicIndependentResidues kap hW') D hD⟩ ⟨W, hW⟩
  have hcD : c ≤ Desingularization.rationalRank v := by
    refine le_csSup ⟨D, fun m ⟨x', hx'⟩ => card_le_trdeg_of_algebraicIndependent kap (algebraicIndependent_of_multiplicativelyIndependentValues kap htr hx') D hD⟩ ⟨x, hx⟩
  rw [hD] at hcork
  have h3 : Desingularization.rationalRank v + Desingularization.residueTrdeg kap v < D := by exact_mod_cast hcork
  omega

end
end Desingularization.LogResolution.DeckTransformations.ValuationPBasis
