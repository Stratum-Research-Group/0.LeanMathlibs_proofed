import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap
open scoped NNReal

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable abbrev normValuationSubring (P : Type u) [NormedField P] [IsUltrametricDist P] : ValuationSubring P :=
  (NormedField.valuation (K := P)).valuationSubring

lemma mem_normValuationSubring {x : P} : x ∈ (normValuationSubring P) ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm,
    NNReal.coe_one]

lemma isUnit_normValuationSubring_iff (x : (normValuationSubring P)) : IsUnit x ↔ ‖(x : P)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((w : (normValuationSubring P)) : P) * ((w⁻¹ : (normValuationSubring P)ˣ) : (normValuationSubring P)) = 1 := by
      have := congrArg (fun y : (normValuationSubring P) => (y : P)) (Units.mul_inv w)
      exact this
    have ha := mem_normValuationSubring.1 (w : (normValuationSubring P)).2
    have hb := mem_normValuationSubring.1 ((w⁻¹ : (normValuationSubring P)ˣ) : (normValuationSubring P)).2
    have := congrArg norm h1
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg ((w : (normValuationSubring P)) : P), norm_nonneg (((w⁻¹ : (normValuationSubring P)ˣ) : (normValuationSubring P)) : P)]
  · intro h
    have hx0 : (x : P) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    have hm : (x : P)⁻¹ ∈ (normValuationSubring P) := mem_normValuationSubring.2 (by rw [norm_inv, h, inv_one])
    refine IsUnit.of_mul_eq_one (b := (⟨_, hm⟩ : (normValuationSubring P))) ?_
    apply Subtype.ext
    change (x : P) * (x : P)⁻¹ = 1
    exact mul_inv_cancel₀ hx0

noncomputable def residue (x : P) : Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (normValuationSubring P) ⟨x, mem_normValuationSubring.2 h⟩ else 0

lemma residue_coe (x : (normValuationSubring P)) : residue (x : P) = IsLocalRing.residue (normValuationSubring P) x := by
  have h : ‖(x : P)‖ ≤ 1 := mem_normValuationSubring.1 x.2
  simp only [residue, h, dif_pos]

lemma residue_eq_zero_iff {x : P} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  have e := residue_coe (⟨x, mem_normValuationSubring.2 hx⟩ : (normValuationSubring P))
  change residue x = _ at e
  rw [e, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_normValuationSubring_iff]
  change ¬ ‖x‖ = 1 ↔ ‖x‖ < 1
  constructor
  · intro h; exact lt_of_le_of_ne hx h
  · intro h h'; rw [h'] at h; exact lt_irrefl _ h

noncomputable def residuePolynomial {m : ℕ} (h : Fin m → P) : Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  ∑ i, Polynomial.C (residue (h i)) * Polynomial.X ^ (i : ℕ)

lemma residue_sum_mul_pow {m : ℕ} (h : Fin m → P) (hh : ∀ i, ‖h i‖ ≤ 1) (z : P) (hz : ‖z‖ ≤ 1) :
    residue (∑ i, h i * z ^ (i : ℕ)) = (residuePolynomial h).eval (residue z) := by
  let hO : Fin m → (normValuationSubring P) := fun i => ⟨h i, mem_normValuationSubring.2 (hh i)⟩
  let zO : (normValuationSubring P) := ⟨z, mem_normValuationSubring.2 hz⟩
  have e : (∑ i, h i * z ^ (i : ℕ)) = ((∑ i, hO i * zO ^ (i : ℕ) : (normValuationSubring P)) : P) := by
    push_cast; rfl
  rw [e, residue_coe, residuePolynomial, Polynomial.eval_finsetSum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
  rw [show residue (h i) = IsLocalRing.residue (normValuationSubring P) (hO i) from residue_coe (hO i),
    show residue z = IsLocalRing.residue (normValuationSubring P) zO from residue_coe zO]

lemma residuePolynomial_ne_zero {m : ℕ} (h : Fin m → P) (i0 : Fin m) (h1 : h i0 = 1) : residuePolynomial h ≠ 0 := by
  intro h0
  have := congrArg (fun q => Polynomial.coeff q (i0 : ℕ)) h0
  simp only [residuePolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  rw [Finset.sum_eq_single i0] at this
  · rw [if_pos rfl, h1] at this
    have h11 : residue (1 : P) = 1 := by
      have := residue_coe (1 : (normValuationSubring P)); rw [map_one] at this; exact this
    rw [h11] at this; exact one_ne_zero this
  · intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e.symm)
  · intro h; exact absurd (Finset.mem_univ _) h

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def residueRootSet (K' : Subfield P) : Set (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  ⋃ x : (Σ m : ℕ, Fin m → K'), {r | (∃ i, x.2 i = 1) ∧ (∀ i, ‖((x.2 i : K') : P)‖ ≤ 1) ∧
    (residuePolynomial fun i => ((x.2 i : K') : P)).eval r = 0}

lemma mk_residueRootSet_lt (K' : Subfield P) (hK : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hℵ : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) : Cardinal.mk (residueRootSet K') < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  refine lt_of_le_of_lt (Cardinal.mk_iUnion_le _) ?_
  have h1 : Cardinal.mk (Σ m : ℕ, Fin m → K') ≤ Cardinal.mk (List K') := by
    refine Cardinal.mk_le_of_injective (f := fun x => List.ofFn x.2) ?_
    intro x y hxy
    exact List.ofFn_inj'.1 hxy
  have h2 : (⨆ x : (Σ m : ℕ, Fin m → K'), Cardinal.mk {r : Desingularization.NonarchimedeanAnalysis.NormResidueField P | (∃ i, x.2 i = 1) ∧
      (∀ i, ‖((x.2 i : K') : P)‖ ≤ 1) ∧ (residuePolynomial fun i => ((x.2 i : K') : P)).eval r = 0}) ≤ Cardinal.aleph0 := by
    refine ciSup_le' fun x => ?_
    by_cases hx : ∃ i, x.2 i = 1
    · obtain ⟨i0, hi0⟩ := hx
      have hne : (residuePolynomial fun i => ((x.2 i : K') : P)) ≠ 0 :=
        residuePolynomial_ne_zero _ i0 (by rw [hi0]; rfl)
      have hfin := Polynomial.finite_setOfPred_isRoot hne
      refine Cardinal.mk_le_aleph0_iff.2 ?_
      refine (hfin.subset ?_).countable.to_subtype
      intro r hr; exact hr.2.2
    · have : {r : Desingularization.NonarchimedeanAnalysis.NormResidueField P | (∃ i, x.2 i = 1) ∧ (∀ i, ‖((x.2 i : K') : P)‖ ≤ 1) ∧
          (residuePolynomial fun i => ((x.2 i : K') : P)).eval r = 0} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; intro h; exact hx h.1
      rw [this]; simp
  have h3 : Cardinal.mk (List K') < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (Cardinal.mk_list_le_max _) (max_lt hℵ hK)
  exact lt_of_le_of_lt (mul_le_mul' h1 h2) (Cardinal.mul_lt_of_lt hℵ.le h3 hℵ)

theorem exists_norm_sum_mul_pow_eq_iSup (K' : Subfield P) (hK : Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hℵ : Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (a : P) (ha : a ∈ K') :
    ∃ Y : P, ∀ (m : ℕ) (g : Fin m → K'), ‖∑ i, (g i : P) * Y ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ) := by
  have hlt := mk_residueRootSet_lt K' hK hℵ
  have hex : ∃ r : Desingularization.NonarchimedeanAnalysis.NormResidueField P, r ∉ residueRootSet K' := by
    by_contra hc
    push Not at hc
    have : residueRootSet K' = Set.univ := Set.eq_univ_of_forall hc
    rw [this, Cardinal.mk_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨r, hr⟩ := hex
  obtain ⟨z0, hz0⟩ := Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal (normValuationSubring P)) r
  set z : P := (z0 : P) with hzdef
  have hz1 : ‖z‖ ≤ 1 := mem_normValuationSubring.1 z0.2
  have hrz : residue z = r := by rw [hzdef, residue_coe]; exact hz0
  refine ⟨a * z, fun m g => ?_⟩
  have hbdd : BddAbove (Set.range fun i : Fin m => ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ)) := (Set.finite_range _).bddAbove
  have hnn : 0 ≤ ⨆ i : Fin m, ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ) :=
    Real.iSup_nonneg fun i => mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  apply le_antisymm
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hnn fun i _ => ?_
    refine le_trans ?_ (le_ciSup hbdd i)
    rw [norm_mul, mul_pow, norm_mul, norm_pow, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖a‖ ^ (i : ℕ) * ‖z‖ ^ (i : ℕ) ≤ ‖a‖ ^ (i : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hz1) (pow_nonneg (norm_nonneg _) _)
      _ = ‖a‖ ^ (i : ℕ) := mul_one _
  · rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · rw [Real.iSup_of_isEmpty]; exact norm_nonneg _
    obtain ⟨i0, hi0⟩ := Finite.exists_max fun i : Fin m => ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ)
    have hsup : (⨆ i : Fin m, ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ)) = ‖(g i0 : P)‖ * ‖a‖ ^ (i0 : ℕ) :=
      le_antisymm (ciSup_le hi0) (le_ciSup hbdd i0)
    rw [hsup]
    by_cases h0 : ‖(g i0 : P)‖ * ‖a‖ ^ (i0 : ℕ) = 0
    · rw [h0]; exact norm_nonneg _
    set d : P := (g i0 : P) * a ^ (i0 : ℕ) with hd
    have hdn : ‖d‖ = ‖(g i0 : P)‖ * ‖a‖ ^ (i0 : ℕ) := by rw [hd, norm_mul, norm_pow]
    have hd0 : d ≠ 0 := by intro e; rw [e, norm_zero] at hdn; exact h0 hdn.symm
    have hdK : d ∈ K' := K'.mul_mem (g i0).2 (K'.pow_mem ha _)
    let h : Fin m → K' := fun i => ⟨(g i : P) * a ^ (i : ℕ) / d,
      K'.div_mem (K'.mul_mem (g i).2 (K'.pow_mem ha _)) hdK⟩
    have hh1 : ∀ i, ‖((h i : K') : P)‖ ≤ 1 := by
      intro i
      change ‖(g i : P) * a ^ (i : ℕ) / d‖ ≤ 1
      rw [norm_div, norm_mul, norm_pow, hdn]
      exact div_le_one_of_le₀ (hi0 i) (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
    have hhi0 : h i0 = 1 := by
      apply Subtype.ext; change (g i0 : P) * a ^ (i0 : ℕ) / d = 1; rw [← hd]; exact div_self hd0
    have hsum : ∑ i, (g i : P) * (a * z) ^ (i : ℕ) = d * ∑ i, ((h i : K') : P) * z ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (g i : P) * (a * z) ^ (i : ℕ) = d * ((g i : P) * a ^ (i : ℕ) / d * z ^ (i : ℕ))
      rw [mul_pow]; field_simp
    have hone : ‖∑ i, ((h i : K') : P) * z ^ (i : ℕ)‖ = 1 := by
      have hle : ‖∑ i, ((h i : K') : P) * z ^ (i : ℕ)‖ ≤ 1 := by
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
        rw [norm_mul, norm_pow]
        exact mul_le_one₀ (hh1 i) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hz1)
      refine le_antisymm hle (not_lt.1 fun hlt1 => hr ?_)
      have e := residue_sum_mul_pow (fun i => ((h i : K') : P)) hh1 z hz1
      rw [(residue_eq_zero_iff hle).2 hlt1, hrz] at e
      exact Set.mem_iUnion.2 ⟨⟨m, h⟩, ⟨i0, hhi0⟩, hh1, e.symm⟩
    rw [hsum, norm_mul, hone, mul_one, hdn]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.ThickLocalUniformization

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_ringHom_add_on_pBasis_of_norm_le (p : ℕ) [Fact p.Prime] [CharP P p] [CompleteSpace P] {κ : Type u} [Field κ] {e0 e'' : ℕ}
    (s0 : Fin e0 → κ) (ss : Fin e'' → κ) (pb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss)) (al : κ →+* P)
    (htriv : ∀ c, c ≠ 0 → ‖al c‖ = 1) (Yv : Fin e'' → P) (ρ' : ℝ) (h0 : 0 ≤ ρ') (h1 : ρ' < 1)
    (hY : ∀ b, ‖Yv b‖ ≤ ρ') :
    ∃ alp : κ →+* P, (∀ b, alp (ss b) = al (ss b) + Yv b) ∧ (∀ i, alp (s0 i) = al (s0 i)) ∧
      ∀ x, ‖alp x - al x‖ ≤ ρ' := by
  let E : Subfield P := al.fieldRange
  let alE : κ →+* E := al.rangeRestrictField
  have halE : ∀ c, ((alE c : E) : P) = al c := fun c => rfl
  have hsurj : ∀ y : E, ∃ c, alE c = y := by
    intro y
    obtain ⟨c, hc⟩ := (RingHom.mem_fieldRange).1 y.2
    exact ⟨c, Subtype.ext hc⟩
  have hnE : ∀ y : E, ‖y‖ = ‖(y : P)‖ := fun y => rfl
  have hle1 : ∀ y : E, ‖y‖ ≤ 1 := by
    intro y
    obtain ⟨c, rfl⟩ := hsurj y
    rw [hnE, halE]
    by_cases hc : c = 0
    · rw [hc, map_zero, norm_zero]; exact zero_le_one
    · rw [htriv c hc]
  have hinj : Function.Injective alE := alE.injective
  have : CharP E p := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
    apply Subtype.ext
    change ((p : E) : P) = 0
    have : ((p : E) : P) = (p : P) := map_natCast E.subtype p
    rw [this]; exact CharP.cast_eq_zero P p
  let u : Fin e0 ⊕ Fin e'' → E := fun m => alE (Sum.elim s0 ss m)
  have hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u := by
    refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => hle1 _⟩⟩
    · obtain ⟨c, rfl⟩ := hsurj x
      obtain ⟨b, hb, -⟩ := pb c
      refine ⟨fun I => alE (b I), ?_⟩
      conv_lhs => rw [hb]
      rw [map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_prod, map_pow]
      simp only [map_pow]
      rfl
    · by_cases haJ : a J = 0
      · rw [haJ, norm_zero, zero_pow (Fact.out : p.Prime).ne_zero]; exact norm_nonneg _
      · choose b hb using fun I => hsurj (a I)
        have hsum : (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) =
            alE (∑ I, (∏ m, (Sum.elim s0 ss m) ^ (I m : ℕ)) * b I ^ p) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [map_mul, map_prod, ← hb I, map_pow]
          simp only [map_pow]
          rfl
        have hne : (∑ I, (∏ m, (Sum.elim s0 ss m) ^ (I m : ℕ)) * b I ^ p) ≠ 0 := by
          intro h0
          obtain ⟨w, -, huniq⟩ := pb 0
          have e1 := huniq b h0.symm
          have e2 := huniq (fun _ => 0) (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
          have : b J = 0 := by rw [e1, ← e2]
          apply haJ; rw [← hb J, this, map_zero]
        have hsn : ‖(∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)‖ = 1 := by
          rw [hsum, hnE, halE]; exact htriv _ hne
        rw [hsn, hnE, ← hb J, halE, htriv _ (fun h => haJ (by rw [← hb J, h, map_zero]))]
        rw [one_pow]
  obtain ⟨T, hT, -⟩ := Desingularization.LogResolution.FiberSystems.existsUniqueTaylorMap (p := p) E (Fin e0 ⊕ Fin e'') u hu
  have hφ : ∀ x : E, ‖E.subtype x‖ ≤ ‖x‖ := fun x => le_of_eq rfl
  let z : Fin e0 ⊕ Fin e'' → P := Sum.elim (fun _ => 0) Yv
  have hz : ∀ m, ‖z m‖ ≤ ρ' := by
    intro m; rcases m with i | b
    · change ‖(0 : P)‖ ≤ ρ'; rw [norm_zero]; exact h0
    · exact hY b
  obtain ⟨φ', hφ'u, hφ'le, -⟩ :=
    (Desingularization.LogResolution.FiberSystems.ringHomUniqueAndDisplaced (p := p) E (Fin e0 ⊕ Fin e'') u hu P E.subtype hφ).2 inferInstance T hT z ρ' h0 h1 hz
  refine ⟨φ'.comp alE, fun b => ?_, fun i => ?_, fun x => ?_⟩
  · have := hφ'u (Sum.inr b)
    exact this
  · have := hφ'u (Sum.inl i)
    change φ' (u (Sum.inl i)) = _
    rw [this]; change al (s0 i) + 0 = al (s0 i); rw [add_zero]
  · have := hφ'le (alE x)
    change ‖φ' (alE x) - E.subtype (alE x)‖ ≤ ρ'
    exact this.trans (by simpa using mul_le_mul_of_nonneg_left (hle1 (alE x)) h0)

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {κ : Type u} [Field κ] {j : ℕ}

noncomputable def monomialEval (x : Fin j → P) (I : Fin j →₀ ℕ) : P := I.prod fun a e => x a ^ e

noncomputable def supSupportMonomialNorm (x : Fin j → P) (Q : MvPolynomial (Fin j) κ) : ℝ≥0 := Q.support.sup fun I => ‖monomialEval x I‖₊

lemma eval₂_eq_sum_monomialEval (f : κ →+* P) (x : Fin j → P) (Q : MvPolynomial (Fin j) κ) :
    MvPolynomial.eval₂ f x Q = ∑ I ∈ Q.support, f (Q.coeff I) * monomialEval x I := rfl

lemma nnnorm_eval₂_sub_le (f g : κ →+* P) (x : Fin j → P) (r : ℝ≥0) (h : ∀ c, ‖f c - g c‖₊ ≤ r)
    (Q : MvPolynomial (Fin j) κ) : ‖MvPolynomial.eval₂ f x Q - MvPolynomial.eval₂ g x Q‖₊ ≤ r * supSupportMonomialNorm x Q := by
  rw [eval₂_eq_sum_monomialEval, eval₂_eq_sum_monomialEval, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I hI => ?_
  rw [← sub_mul, nnnorm_mul]
  exact mul_le_mul' (h _) (Finset.le_sup (f := fun I => ‖monomialEval x I‖₊) hI)

lemma nnnorm_eval₂_le_supSupportMonomialNorm (f : κ →+* P) (x : Fin j → P) (h : ∀ c, ‖f c‖₊ ≤ 1) (Q : MvPolynomial (Fin j) κ) :
    ‖MvPolynomial.eval₂ f x Q‖₊ ≤ supSupportMonomialNorm x Q := by
  rw [eval₂_eq_sum_monomialEval]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun I hI => ?_
  rw [nnnorm_mul]
  exact (mul_le_of_le_one_left zero_le (h _)).trans (Finset.le_sup (f := fun I => ‖monomialEval x I‖₊) hI)

lemma eval₂_mem (K' : Subfield P) (f : κ →+* P) (x : Fin j → P) (hf : ∀ c, f c ∈ K') (hx : ∀ a, x a ∈ K')
    (Q : MvPolynomial (Fin j) κ) : MvPolynomial.eval₂ f x Q ∈ K' := by
  rw [eval₂_eq_sum_monomialEval]
  refine K'.sum_mem fun I _ => K'.mul_mem (hf _) ?_
  exact K'.prod_mem fun a _ => K'.pow_mem (hx a) _

lemma nnnorm_eq_of_nnnorm_sub_lt {a b : P} (h : ‖a - b‖₊ < ‖b‖₊) : ‖a‖₊ = ‖b‖₊ := by
  have e : a = b + (a - b) := by ring
  have hne : ‖b‖ ≠ ‖a - b‖ := by
    intro h'; rw [← coe_nnnorm, ← coe_nnnorm] at h'; exact (ne_of_lt h) (NNReal.coe_injective h'.symm)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne
  rw [← e, max_eq_left] at this
  · exact NNReal.coe_injective (by simpa using this)
  · rw [← coe_nnnorm, ← coe_nnnorm]; exact_mod_cast h.le

theorem exists_norm_sub_lt_of_mem_subringClosure (K' : Subfield P) (η0 al alp : κ →+* P) (x : Fin j → P) (vp : P) (R0 : Set (Fin j))
    (ρ' ρ0 : ℝ≥0) (hρ' : ρ' < 1) (hρ0 : ρ0 < 1)
    (hal : ∀ c, al c ∈ K') (hx : ∀ a, x a ∈ K') (hvpK : vp ∈ K') (hvp0 : vp ≠ 0)
    (h1 : ∀ c, ‖alp c - al c‖₊ ≤ ρ') (h2 : ∀ c, ‖al c - η0 c‖₊ ≤ ρ0) (h3 : ∀ c, ‖η0 c‖₊ ≤ 1)
    (hR0 : ∀ a ∈ R0, ∃ c, alp c = x a ∧ al c = x a)
    (hG : ∀ Q : MvPolynomial (Fin j) κ, (∀ I ∈ Q.support, ∀ a ∈ R0, I a = 0) →
      ∀ I ∈ Q.support, ‖monomialEval x I‖₊ ≤ ‖MvPolynomial.eval₂ η0 x Q‖₊)
    (hvp : ∀ d : ℕ, 0 < d → ∀ I I', ‖vp‖₊ ^ d * ‖monomialEval x I‖₊ = ‖monomialEval x I'‖₊ → ‖monomialEval x I'‖₊ = 0) :
    ∀ y ∈ Subring.closure (Set.range x ∪ Set.range alp ∪ {vp}), y ≠ 0 → ∃ y' ∈ K', ‖y - y'‖ < ‖y‖ := by
  classical
  let g : Fin j → MvPolynomial (Fin j) κ := fun a =>
    if h : a ∈ R0 then MvPolynomial.C (Classical.choose (hR0 a h)) else MvPolynomial.X a
  let red : MvPolynomial (Fin j) κ → MvPolynomial (Fin j) κ := fun Q => MvPolynomial.bind₁ g Q
  have hred_eval : ∀ f : κ →+* P, (∀ a (h : a ∈ R0), f (Classical.choose (hR0 a h)) = x a) →
      ∀ Q, MvPolynomial.eval₂ f x (red Q) = MvPolynomial.eval₂ f x Q := by
    intro f hf Q
    have := MvPolynomial.eval₂Hom_bind₁ f x g Q
    change MvPolynomial.eval₂Hom f x (red Q) = MvPolynomial.eval₂Hom f x Q
    rw [this]
    refine congrArg (fun w => MvPolynomial.eval₂Hom f w Q) (funext fun a => ?_)
    by_cases h : a ∈ R0
    · simp only [g, dif_pos h, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]; exact hf a h
    · simp only [g, dif_neg h, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  have hred_alp := hred_eval alp fun a h => (Classical.choose_spec (hR0 a h)).1
  have hred_al := hred_eval al fun a h => (Classical.choose_spec (hR0 a h)).2
  have hred_red : ∀ Q, ∀ I ∈ (red Q).support, ∀ a ∈ R0, I a = 0 := by
    intro Q I hI a ha
    by_contra hIa
    have hv : a ∈ (red Q).vars := (MvPolynomial.mem_vars_iff_mem_support a).2 ⟨I, hI, Finsupp.mem_support_iff.2 hIa⟩
    obtain ⟨i, -, hi⟩ := MvPolynomial.mem_vars_bind₁ g Q hv
    by_cases h : i ∈ R0
    · simp only [g, dif_pos h, MvPolynomial.vars_C] at hi; exact absurd hi (Finset.notMem_empty a)
    · simp only [g, dif_neg h, MvPolynomial.vars_X, Finset.mem_singleton] at hi
      exact h (hi ▸ ha)
  have hB : ∀ Q, ‖MvPolynomial.eval₂ η0 x (red Q)‖₊ = supSupportMonomialNorm x (red Q) := by
    intro Q
    refine le_antisymm (nnnorm_eval₂_le_supSupportMonomialNorm η0 x h3 _) (Finset.sup_le fun I hI => hG _ (hred_red Q) I hI)
  let Φ : (κ →+* P) → Polynomial (MvPolynomial (Fin j) κ) →+* P := fun f =>
    Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom f x) vp
  have hcl : Subring.closure (Set.range x ∪ Set.range alp ∪ {vp}) ≤ (Φ alp).range := by
    refine Subring.closure_le.2 fun w hw => ?_
    rcases hw with (⟨a, rfl⟩ | ⟨c, rfl⟩) | hw
    · exact ⟨Polynomial.C (MvPolynomial.X a), by simp [Φ]⟩
    · exact ⟨Polynomial.C (MvPolynomial.C c), by simp [Φ]⟩
    · rw [Set.mem_singleton_iff.1 hw]; exact ⟨Polynomial.X, by simp [Φ]⟩
  intro y hy hy0
  obtain ⟨Pol, rfl⟩ := hcl hy
  set N := Pol.natDegree + 1 with hN
  let Q' : ℕ → MvPolynomial (Fin j) κ := fun k => red (Pol.coeff k)
  have hyN : Φ alp Pol = ∑ k ∈ Finset.range N, MvPolynomial.eval₂ alp x (Q' k) * vp ^ k := by
    change Polynomial.eval₂ (MvPolynomial.eval₂Hom alp x) vp Pol = _
    rw [Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hred_alp]; rfl
  set y' := ∑ k ∈ Finset.range N, MvPolynomial.eval₂ al x (Q' k) * vp ^ k with hy'
  set z := ∑ k ∈ Finset.range N, MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k with hz
  set Mz := (Finset.range N).sup fun k => ‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k) with hMz
  have hy'K : y' ∈ K' :=
    K'.sum_mem fun k _ => K'.mul_mem (eval₂_mem K' al x hal hx _) (K'.pow_mem hvpK _)
  have hyy' : ‖Φ alp Pol - y'‖₊ ≤ ρ' * Mz := by
    rw [hyN, hy', ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k hk => ?_
    rw [← sub_mul, nnnorm_mul, nnnorm_pow]
    calc ‖MvPolynomial.eval₂ alp x (Q' k) - MvPolynomial.eval₂ al x (Q' k)‖₊ * ‖vp‖₊ ^ k
        ≤ ρ' * supSupportMonomialNorm x (Q' k) * ‖vp‖₊ ^ k := mul_le_mul_left (nnnorm_eval₂_sub_le alp al x ρ' h1 _) _
      _ = ρ' * (‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k)) := by ring
      _ ≤ ρ' * Mz := mul_le_mul_right (Finset.le_sup (f := fun k => ‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k)) hk) _
  have hy'z : ‖y' - z‖₊ ≤ ρ0 * Mz := by
    rw [hy', hz, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k hk => ?_
    rw [← sub_mul, nnnorm_mul, nnnorm_pow]
    calc ‖MvPolynomial.eval₂ al x (Q' k) - MvPolynomial.eval₂ η0 x (Q' k)‖₊ * ‖vp‖₊ ^ k
        ≤ ρ0 * supSupportMonomialNorm x (Q' k) * ‖vp‖₊ ^ k := mul_le_mul_left (nnnorm_eval₂_sub_le al η0 x ρ0 h2 _) _
      _ = ρ0 * (‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k)) := by ring
      _ ≤ ρ0 * Mz := mul_le_mul_right (Finset.le_sup (f := fun k => ‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k)) hk) _
  have hterm : ∀ k, ‖MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k‖₊ = ‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k) := by
    intro k; rw [nnnorm_mul, nnnorm_pow, hB, mul_comm]
  have hzMz : ‖z‖₊ = Mz := by
    set s' := (Finset.range N).filter fun k => MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k ≠ 0
    have hzs : z = ∑ k ∈ s', MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k := by
      rw [hz, Finset.sum_filter_ne_zero]
    have hpw : Set.Pairwise (s' : Set ℕ) fun k k' =>
        ‖MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k‖₊ ≠ ‖MvPolynomial.eval₂ η0 x (Q' k') * vp ^ k'‖₊ := by
      have key : ∀ k k', k < k' → (MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k ≠ 0) →
          ‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k) ≠ ‖vp‖₊ ^ k' * supSupportMonomialNorm x (Q' k') := by
        intro k k' hlt hne heq
        have hMk : supSupportMonomialNorm x (Q' k) ≠ 0 := by
          intro h0; apply hne; rw [← nnnorm_eq_zero, hterm, h0, mul_zero]
        have hsn : (Q' k).support.Nonempty := by
          by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc; apply hMk; simp [supSupportMonomialNorm, hc]
        have hsn' : (Q' k').support.Nonempty := by
          by_contra hc; rw [Finset.not_nonempty_iff_eq_empty] at hc
          have : supSupportMonomialNorm x (Q' k') = 0 := by simp [supSupportMonomialNorm, hc]
          rw [this, mul_zero] at heq
          exact hMk ((mul_eq_zero.1 heq).resolve_left (pow_ne_zero _ (nnnorm_ne_zero_iff.2 hvp0)))
        obtain ⟨I, -, hI⟩ := Finset.exists_mem_eq_sup _ hsn fun I => ‖monomialEval x I‖₊
        obtain ⟨I', -, hI'⟩ := Finset.exists_mem_eq_sup _ hsn' fun I => ‖monomialEval x I‖₊
        have hI0 : supSupportMonomialNorm x (Q' k) = ‖monomialEval x I‖₊ := hI
        have hI0' : supSupportMonomialNorm x (Q' k') = ‖monomialEval x I'‖₊ := hI'
        have e : ‖vp‖₊ ^ (k' - k) * ‖monomialEval x I'‖₊ = ‖monomialEval x I‖₊ := by
          have hpk : ‖vp‖₊ ^ k ≠ 0 := pow_ne_zero _ (nnnorm_ne_zero_iff.2 hvp0)
          apply mul_left_cancel₀ hpk
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hI0, ← hI0']; exact heq.symm
        exact hMk (hI0.trans (hvp (k' - k) (Nat.sub_pos_of_lt hlt) I' I e))
      intro k hk k' hk' hkk'
      rw [hterm, hterm]
      have hk1 := (Finset.mem_filter.1 hk).2
      have hk1' := (Finset.mem_filter.1 hk').2
      rcases lt_or_gt_of_ne hkk' with h | h
      · exact key k k' h hk1
      · exact fun e => key k' k h hk1' e.symm
    rw [hzs, IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne hpw]
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      rw [hterm]
      exact Finset.le_sup (f := fun k => ‖vp‖₊ ^ k * supSupportMonomialNorm x (Q' k)) (Finset.mem_filter.1 hk).1
    · refine Finset.sup_le fun k hk => ?_
      by_cases h0 : MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k = 0
      · rw [← hterm, h0, nnnorm_zero]; exact zero_le
      · rw [← hterm]
        exact Finset.le_sup (f := fun k => ‖MvPolynomial.eval₂ η0 x (Q' k) * vp ^ k‖₊)
          (Finset.mem_filter.2 ⟨hk, h0⟩)
  refine ⟨y', hy'K, ?_⟩
  have hMz0 : Mz ≠ 0 := by
    intro h0
    apply hy0
    have a1 : ‖Φ alp Pol - y'‖₊ = 0 := le_antisymm (by simpa [h0] using hyy') zero_le
    have a2 : ‖y' - z‖₊ = 0 := le_antisymm (by simpa [h0] using hy'z) zero_le
    have a3 : ‖z‖₊ = 0 := by rw [hzMz, h0]
    rw [nnnorm_eq_zero, sub_eq_zero] at a1 a2
    rw [nnnorm_eq_zero] at a3
    rw [a1, a2, a3]
  have hMzpos : 0 < Mz := pos_iff_ne_zero.2 hMz0
  have hy'n : ‖y'‖₊ = Mz := by
    rw [← hzMz]
    refine nnnorm_eq_of_nnnorm_sub_lt ?_
    rw [hzMz]
    exact lt_of_le_of_lt hy'z (mul_lt_of_lt_one_left hMzpos hρ0)
  have hlt : ‖Φ alp Pol - y'‖₊ < ‖y'‖₊ := by
    rw [hy'n]; exact lt_of_le_of_lt hyy' (mul_lt_of_lt_one_left hMzpos hρ')
  have hyn : ‖Φ alp Pol‖₊ = ‖y'‖₊ := nnnorm_eq_of_nnnorm_sub_lt hlt
  rw [← coe_nnnorm, ← coe_nnnorm]
  exact_mod_cast (hyn ▸ hlt)

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_div_sub_div_lt {x y x' y' : P} (hx : x ≠ 0) (hy : y ≠ 0) (hxx : ‖x - x'‖ < ‖x‖) (hyy : ‖y - y'‖ < ‖y‖) :
    ‖x / y - x' / y'‖ < ‖x / y‖ := by
  have hy' : ‖y'‖ = ‖y‖ := by
    have := nnnorm_eq_of_nnnorm_sub_lt (a := y') (b := y) (by rw [← norm_sub_rev] at hyy; exact_mod_cast hyy)
    exact congrArg NNReal.toReal this
  have hy'0 : y' ≠ 0 := by intro h; rw [h, norm_zero] at hy'; exact hy (norm_eq_zero.1 hy'.symm)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have e : x / y - x' / y' = (x * (y' - y) + y * (x - x')) / (y * y') := by field_simp; ring
  rw [e, norm_div, norm_div, norm_mul, hy']
  have hnum : ‖x * (y' - y) + y * (x - x')‖ < ‖x‖ * ‖y‖ := by
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul, norm_sub_rev]; exact mul_lt_mul_of_pos_left hyy hxn
    · rw [norm_mul, mul_comm ‖x‖]; exact mul_lt_mul_of_pos_left hxx hyn
  rw [div_lt_div_iff₀ (mul_pos hyn hyn) hyn]
  nlinarith

theorem exists_norm_sub_lt_of_mem_topologicalClosure (K' : Subfield P) (S : Set P)
    (hR : ∀ y ∈ Subring.closure S, y ≠ 0 → ∃ y' ∈ K', ‖y - y'‖ < ‖y‖) :
    ∀ b ∈ (Subfield.closure S).topologicalClosure, b ≠ 0 → ∃ b' ∈ K', ‖b - b'‖ < ‖b‖ := by
  have hF : ∀ f ∈ Subfield.closure S, f ≠ 0 → ∃ f' ∈ K', ‖f - f'‖ < ‖f‖ := by
    intro f hf hf0
    obtain ⟨x, hx, y, hy, rfl⟩ := Subfield.mem_closure_iff.1 hf
    have hy0 : y ≠ 0 := by intro h; apply hf0; rw [h, div_zero]
    have hx0 : x ≠ 0 := by intro h; apply hf0; rw [h, zero_div]
    obtain ⟨x', hx'K, hx'⟩ := hR x hx hx0
    obtain ⟨y', hy'K, hy'⟩ := hR y hy hy0
    exact ⟨x' / y', K'.div_mem hx'K hy'K, norm_div_sub_div_lt hx0 hy0 hx' hy'⟩
  intro b hb hb0
  have hbn : 0 < ‖b‖ := norm_pos_iff.2 hb0
  obtain ⟨f, hf, hbf⟩ := Metric.mem_closure_iff.1 hb ‖b‖ hbn
  rw [dist_eq_norm] at hbf
  have hfn : ‖f‖ = ‖b‖ := by
    have := nnnorm_eq_of_nnnorm_sub_lt (a := f) (b := b) (by rw [← norm_sub_rev] at hbf; exact_mod_cast hbf)
    exact congrArg NNReal.toReal this
  have hf0 : f ≠ 0 := by intro h; rw [h, norm_zero] at hfn; exact hb0 (norm_eq_zero.1 hfn.symm)
  obtain ⟨f', hf'K, hff'⟩ := hF f hf hf0
  refine ⟨f', hf'K, ?_⟩
  have e : b - f' = (b - f) + (f - f') := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hbf (hfn ▸ hff'))

theorem exists_norm_lt_one_avoiding_monomialEval_ratios {j : ℕ} (K' : Subfield P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ w ∈ K', ‖w‖ = r) (x : Fin j → P) :
    ∃ vp ∈ K', vp ≠ 0 ∧ ‖vp‖ < 1 ∧ ∀ d : ℕ, 0 < d → ∀ I I', ‖vp‖₊ ^ d * ‖monomialEval x I‖₊ = ‖monomialEval x I'‖₊ →
      ‖monomialEval x I'‖₊ = 0 := by
  let B : Set ℝ := ⋃ d : ℕ, ⋃ I : Fin j →₀ ℕ, ⋃ I' : Fin j →₀ ℕ,
    {θ : ℝ | 0 < θ ∧ 0 < d ∧ θ ^ d * ‖monomialEval x I‖ = ‖monomialEval x I'‖ ∧ ‖monomialEval x I'‖ ≠ 0}
  have hB : B.Countable := by
    refine Set.countable_iUnion fun d => Set.countable_iUnion fun I => Set.countable_iUnion fun I' => ?_
    refine Set.Subsingleton.countable fun θ1 h1 θ2 h2 => ?_
    have hm : ‖monomialEval x I‖ ≠ 0 := by intro h; have := h1.2.2.1; rw [h, mul_zero] at this; exact h1.2.2.2 this.symm
    have : θ1 ^ d = θ2 ^ d := mul_right_cancel₀ hm (h1.2.2.1.trans h2.2.2.1.symm)
    exact (pow_left_inj₀ h1.1.le h2.1.le h1.2.1.ne').1 this
  have hsub : ¬ Set.Ioo (0 : ℝ) 1 ⊆ B := by
    intro hs
    have hc := hB.mono hs
    have h1 : Cardinal.mk (Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hc.to_subtype
    rw [Cardinal.mk_Ioo_real zero_lt_one] at h1
    exact absurd h1 (not_le.2 Cardinal.aleph0_lt_continuum)
  obtain ⟨θ, hθ, hθB⟩ := Set.not_subset.1 hsub
  obtain ⟨vp, hvpK, hvpn⟩ := honto θ hθ.1.le
  refine ⟨vp, hvpK, ?_, hvpn ▸ hθ.2, fun d hd I I' he => ?_⟩
  · intro h; rw [h, norm_zero] at hvpn; exact (ne_of_lt hθ.1) hvpn
  · by_contra hne
    apply hθB
    have he' : θ ^ d * ‖monomialEval x I‖ = ‖monomialEval x I'‖ := by
      have := congrArg NNReal.toReal he
      rw [NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, coe_nnnorm, coe_nnnorm, hvpn] at this
      exact this
    have hne' : ‖monomialEval x I'‖ ≠ 0 := by
      intro h; apply hne; exact NNReal.coe_injective (by rw [coe_nnnorm, h]; rfl)
    exact Set.mem_iUnion.2 ⟨d, Set.mem_iUnion.2 ⟨I, Set.mem_iUnion.2 ⟨I', ⟨hθ.1, hd, he', hne'⟩⟩⟩⟩

end
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.ResiduePolynomial

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def GaussNormLowerBoundOverSubground : Prop := ForallDescentLevel k p .top fun {K P _ _ _ _ _ _ _ η n _ j _} s e' Y => 1 ≤ e' → j = s → j < n →
  ∀ Q : MvPolynomial (Fin j) Y.T.an.kst, (∀ I ∈ Q.support, ∀ a, (∃ i, (Y.T.an.s0 i : K) = Y.T.tb (Fin.cast Y.T.l_eqj.symm a)) → I a = 0) →
    ∀ I ∈ Q.support, ‖I.prod fun a e => η (Y.T.tb (Fin.cast Y.T.l_eqj.symm a)) ^ e‖ ≤
      ‖MvPolynomial.eval₂ ((η : K →+* P).comp Y.T.an.kst.subtype) (fun a => η (Y.T.tb (Fin.cast Y.T.l_eqj.symm a))) Q‖

private theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

private lemma norm_eq_of_norm_sum_mul_pow_eq_iSup {P : Type u} [NormedField P] (K' : Subfield P) (Y a : P)
    (h : ∀ (m : ℕ) (g : Fin m → K'), ‖∑ i, (g i : P) * Y ^ (i : ℕ)‖ = ⨆ i, ‖(g i : P)‖ * ‖a‖ ^ (i : ℕ)) :
    ‖Y‖ = ‖a‖ := by
  have := h 2 fun i => if (i : ℕ) = 1 then 1 else 0
  rw [Fin.sum_univ_two] at this
  simp only [Fin.val_zero, Fin.val_one, zero_ne_one, if_false, if_true, OneMemClass.coe_one,
    ZeroMemClass.coe_zero, zero_mul, one_mul, pow_one, zero_add] at this
  rw [this]
  have hbdd : BddAbove (Set.range fun i : Fin 2 =>
      ‖(((if (i : ℕ) = 1 then 1 else 0 : K')) : P)‖ * ‖a‖ ^ (i : ℕ)) := (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    fin_cases i
    · simp
    · simp
  · refine le_trans (le_of_eq ?_) (le_ciSup hbdd 1)
    simp

theorem existsGaussExtensionInBigField_of_charPBigField (hC : CharPBigField k p) (hG : GaussNormLowerBoundOverSubground k p) : ExistsGaussExtensionInBigField k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hsj Y he' hjs hjn F Δ _hO _hW tt htt ρ' hρ hρ0 hρ1
  have : CharP P p := hC K P v G η n t s e' j hj hv hF hsj Y
  have : CompleteSpace P := completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨a, haP0, ha⟩ := Y.T.P₀_onto ρ' hρ0.le
  have hK : Cardinal.mk Y.T.K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset Y.T.le₂) Y.T.small.1
  obtain ⟨Y₁, hY₁⟩ := exists_norm_sum_mul_pow_eq_iSup Y.T.K' hK Y.T.small.2 a (Y.T.le₁ haP0)
  have hY₁n : ‖Y₁‖ = ρ' := (norm_eq_of_norm_sum_mul_pow_eq_iSup Y.T.K' Y₁ a hY₁).trans ha
  let alK : Y.T.an.kst →+* P := Y.T.K'.subtype.comp Δ.Fr.al
  have hη1 : ∀ c : Y.T.an.kst, c ≠ 0 → ‖η (c : K)‖ = 1 := by
    intro c hc
    exact Y.T.an.triv c c.2 (fun h => hc (Subtype.ext h))
  have hlnk : ∀ c : Y.T.an.kst, ‖alK c - η (c : K)‖ ≤ Y.T.an.ρ0 := by
    intro c
    have := Y.T.an.al_lnk c
    rw [norm_sub_rev]
    change ‖η (c : K) - ((Δ.Fr.al c : Y.T.K') : P)‖ ≤ _
    rw [Δ.al_eq c]; exact this
  have htriv : ∀ c, c ≠ 0 → ‖alK c‖ = 1 := by
    intro c hc
    have hlt : ‖alK c - η (c : K)‖₊ < ‖η (c : K)‖₊ := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, coe_nnnorm, hη1 c hc]
      exact lt_of_le_of_lt (hlnk c) Y.T.an.ρ0_lt
    have := congrArg NNReal.toReal (nnnorm_eq_of_nnnorm_sub_lt hlt)
    rw [coe_nnnorm, coe_nnnorm] at this
    rw [this, hη1 c hc]
  obtain ⟨alp, halp_ss, halp_s0, halp_le⟩ := exists_ringHom_add_on_pBasis_of_norm_le p Δ.Fr.s0 Δ.Fr.ss Δ.Fr.pbst alK htriv
    (fun _ => Y₁) ρ' hρ0.le hρ1 (fun _ => hY₁n.le)
  let x : Fin j → P := fun a => η (Y.T.tb (Fin.cast Y.T.l_eqj.symm a))
  have honto : ∀ r : ℝ, 0 ≤ r → ∃ w ∈ Y.T.K', ‖w‖ = r := by
    intro r hr
    obtain ⟨w, hw, hwn⟩ := Y.T.P₀_onto r hr
    exact ⟨w, Y.T.le₁ hw, hwn⟩
  obtain ⟨vp, hvpK, hvp0, hvp1, hvp⟩ := exists_norm_lt_one_avoiding_monomialEval_ratios Y.T.K' honto x
  let S : Set P := Set.range x ∪ Set.range alp ∪ {vp}
  let Eplus : Subfield P := (Subfield.closure S).topologicalClosure
  have hSubsetEplus : S ⊆ Eplus := fun w hw => Subfield.le_topologicalClosure _ (Subfield.subset_closure hw)
  refine ⟨fun _ => Y₁, alp, Eplus, fun _ => hY₁n, fun b m g => ?_, fun b => halp_ss b, fun i => halp_s0 i,
    fun c => halp_le c, Subfield.isClosed_topologicalClosure _, fun a => ?_,
    fun c => hSubsetEplus (Or.inl (Or.inr ⟨c, rfl⟩)), ⟨vp, hSubsetEplus (Or.inr rfl), hvp0, ne_of_lt hvp1⟩, ?_⟩
  · rw [hY₁ m g, ha]
  · rw [htt a]; exact hSubsetEplus (Or.inl (Or.inl ⟨Fin.cast Δ.ej a, rfl⟩))
  refine exists_norm_sub_lt_of_mem_topologicalClosure Y.T.K' S ?_
  have hxK : ∀ a, x a ∈ Y.T.K' := by
    intro a
    refine Y.T.B₀_le _ ?_
    rw [Y.T.B0_eq]
    exact IntermediateField.subset_adjoin k _ ⟨Fin.cast Y.T.l_eqj.symm a, rfl⟩
  refine exists_norm_sub_lt_of_mem_subringClosure Y.T.K' ((η : K →+* P).comp Y.T.an.kst.subtype) alK alp x vp
    {a | ∃ i, (Y.T.an.s0 i : K) = Y.T.tb (Fin.cast Y.T.l_eqj.symm a)} (Real.toNNReal ρ') (Real.toNNReal Y.T.an.ρ0)
    (Real.toNNReal_lt_one.2 hρ1) (Real.toNNReal_lt_one.2 Y.T.an.ρ0_lt)
    (fun c => (Δ.Fr.al c).2) hxK hvpK hvp0 ?_ ?_ ?_ ?_ ?_ hvp
  · intro c
    rw [← NNReal.coe_le_coe, coe_nnnorm]; exact (halp_le c).trans (Real.le_coe_toNNReal _)
  · intro c
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hlnk c).trans (Real.le_coe_toNNReal _)
  · intro c
    by_cases hc : c = 0
    · rw [hc, map_zero, nnnorm_zero]; exact zero_le_one
    · rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact le_of_eq (hη1 c hc)
  · rintro a ⟨i, hi⟩
    refine ⟨Y.T.an.s0 i, ?_, ?_⟩
    · have e1 := halp_s0 (Fin.cast Δ.e0_eq.symm i)
      rw [Δ.s0_eq i] at e1
      rw [e1]
      change ((Δ.Fr.al (Y.T.an.s0 i) : Y.T.K') : P) = η (Y.T.tb (Fin.cast Y.T.l_eqj.symm a))
      rw [Δ.al_eq, Y.T.an.al_s0 i, ← hi]; rfl
    · change ((Δ.Fr.al (Y.T.an.s0 i) : Y.T.K') : P) = η (Y.T.tb (Fin.cast Y.T.l_eqj.symm a))
      rw [Δ.al_eq, Y.T.an.al_s0 i, ← hi]; rfl
  · intro Q hQ I hI
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    exact hG K P v G η n t s e' j hj hv hF hsj Y he' hjs hjn Q hQ I hI

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
