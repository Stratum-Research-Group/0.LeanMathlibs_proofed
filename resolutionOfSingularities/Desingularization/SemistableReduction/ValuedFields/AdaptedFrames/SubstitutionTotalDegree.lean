import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ResidueMapProperties
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TotalDegreeReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation

section
variable {m : ℕ}

lemma eval₂_substitution {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (y : Fin m → S)
    (M : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    eval₂ φ y (DimensionThree.substitution M G) = eval₂ φ (fun a => ∑ l, φ (M a l) * y l) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [DimensionThree.substitution]
  | add f g hf hg => rw [map_add, eval₂_add, eval₂_add, hf, hg]
  | mul_X f a hf => simp [DimensionThree.substitution, eval₂_mul, eval₂_sum] at hf ⊢; rw [hf]

lemma totalDegree_linearCombination_le {R : Type u} [CommRing R] [Nontrivial R] (M : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    (∑ l, C (M a l) * X l : MvPolynomial (Fin m) R).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_X l).le

lemma totalDegree_substitution_le {R : Type u} [CommRing R] [Nontrivial R] (M : Matrix (Fin m) (Fin m) R)
    (G : MvPolynomial (Fin m) R) : (DimensionThree.substitution M G).totalDegree ≤ G.totalDegree := by
  classical
  conv_lhs => rw [G.as_sum, _root_.map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [DimensionThree.substitution, aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  have := totalDegree_linearCombination_le M i
  calc s i * (∑ l, C (M i l) * X l : MvPolynomial (Fin m) R).totalDegree ≤ s i * 1 :=
        Nat.mul_le_mul_left _ this
    _ = s i := mul_one _
end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type}

lemma lift_algebraMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial σ S)
    (h : ∀ I, ∃ a, f a = G.coeff I) : ∃ GO, map f GO = G :=
  mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hc
    exact h n

lemma reduction_map_iff (GO : MvPolynomial σ (NormedField.valuation (K := E)).valuationSubring)
    (Gb : MvPolynomial σ (residue E)) :
    reduction ((map (NormedField.valuation (K := E)).valuationSubring.subtype GO : MvPolynomial σ E) :
      MvPowerSeries σ E) Gb ↔ Gb = map (IsLocalRing.residue _) GO := by
  constructor
  · intro h
    ext I
    obtain ⟨a, ha, hb⟩ := h I
    rw [coeff_map, ← hb]
    congr 1
    apply Subtype.ext
    rw [ha, MvPolynomial.coeff_coe, coeff_map]
    rfl
  · rintro rfl I
    exact ⟨GO.coeff I, by rw [MvPolynomial.coeff_coe, coeff_map]; rfl, by rw [coeff_map]⟩

lemma totalDegree_map_of_injective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (G : MvPolynomial σ R) : (map f G).totalDegree = G.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hf]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n n' j : ℕ} {η : K →ₐ[k] P}

theorem span_reduction {T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n n' j} (F : OrthogonalFrame T) (M : Matrix (Fin F.M) (Fin F.M) T.K')
    (hM : ∀ a l, (M a l : P) = F.A a l) (I' : Set (MvPolynomial (Fin F.M) T.K'))
    (hI' : ∀ G, G ∈ Submodule.span T.K' I' ↔
      G.totalDegree ≤ F.N ∧ eval₂ T.K'.subtype (fun l => η (F.h l)) G = 0)
    (I : Ideal (MvPolynomial (Fin F.M) (residue T.K')))
    (hI : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin F.M) T.K',
      reduction (G : MvPowerSeries (Fin F.M) T.K') Gb ∧ ‖evalAtField T.K' F.x G‖ < 1) :
    Ideal.span (DimensionThree.reduction M I') = I := by
  have hx : ∀ G : MvPolynomial (Fin F.M) T.K',
      eval₂ T.K'.subtype (fun l => η (F.h l)) (DimensionThree.substitution M G) = evalAtField T.K' F.x G := by
    intro G
    rw [eval₂_substitution, evalAtField]
    congr 1
    funext a
    rw [F.x_eq]
    exact Finset.sum_congr rfl fun l _ => by rw [Subfield.coe_subtype, hM]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro Gb ⟨G, hG, hR⟩
    refine (hI Gb).2 ⟨G, hR, ?_⟩
    rw [← hx, ((hI' _).1 hG).2, norm_zero]
    exact one_pos
  · intro Gb hGb
    obtain ⟨G, hR, hlt⟩ := (hI Gb).1 hGb
    set O := (NormedField.valuation (K := T.K')).valuationSubring with hO
    obtain ⟨GO, rfl⟩ : ∃ GO : MvPolynomial (Fin F.M) O, map O.subtype GO = G :=
      lift_algebraMap O.subtype G fun I => by
        obtain ⟨a, ha, -⟩ := hR I
        exact ⟨a, ha.trans (MvPolynomial.coeff_coe _ _)⟩
    rw [reduction_map_iff] at hR
    subst hR
    let f : O →+* P := T.K'.subtype.comp O.subtype
    have hcf : ∀ a : O, f a = ((a : T.K') : P) := fun _ => rfl
    have hnf : ∀ a : O, ‖f a‖ ≤ 1 := fun a => mem_valuationSubring.1 a.2
    have hev : ∀ Q : MvPolynomial (Fin F.M) O,
        MvPolynomial.eval F.x (map f Q) = evalAtField T.K' F.x (map O.subtype Q) := by
      intro Q
      rw [MvPolynomial.eval_map, evalAtField, eval₂_map]
    obtain ⟨r, R, H, hRH, hRR, hsub⟩ := F.rel (map f GO)
      (fun I => by rw [coeff_map, hcf]; exact ⟨(GO.coeff I).1.2, hnf _⟩)
      (by rw [hev]; exact hlt)
    have hlift : ∀ Q : MvPolynomial (Fin F.M) P, (∀ I, Q.coeff I ∈ T.K' ∧ ‖Q.coeff I‖ ≤ 1) →
        ∃ QO, map f QO = Q := fun Q hQ =>
      lift_algebraMap f Q fun I => ⟨⟨⟨Q.coeff I, (hQ I).1⟩, mem_valuationSubring.2 (hQ I).2⟩, rfl⟩
    choose RO hRO using fun s => hlift (R s) fun I => ⟨(hRH s I).1, (hRH s I).2.1⟩
    choose HO hHO using fun s => hlift (H s) fun I => ⟨(hRH s I).2.2.1, (hRH s I).2.2.2⟩
    have key : map (IsLocalRing.residue O) GO =
        ∑ s, map (IsLocalRing.residue O) (HO s) * map (IsLocalRing.residue O) (RO s) := by
      rw [← sub_eq_zero]
      have e1 : map (IsLocalRing.residue O) GO -
          ∑ s, map (IsLocalRing.residue O) (HO s) * map (IsLocalRing.residue O) (RO s) =
          map (IsLocalRing.residue O) (GO - ∑ s, HO s * RO s) := by
        simp only [_root_.map_sub, _root_.map_sum, map_mul]
      have e2 : map f (GO - ∑ s, HO s * RO s) = map f GO - ∑ s, H s * R s := by
        simp only [_root_.map_sub, _root_.map_sum, map_mul, hRO, hHO]
      rw [e1]
      ext I
      rw [coeff_map, MvPolynomial.coeff_zero_apply, residue_eq_zero_iff_norm_lt_one]
      have h3 := hsub I
      rw [← e2, coeff_map] at h3
      exact h3
    rw [key]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.subset_span
      ⟨map O.subtype (RO s), (hI' _).2 ⟨?_, ?_⟩, (reduction_map_iff _ _).2 rfl⟩)
    · refine (totalDegree_substitution_le _ _).trans ?_
      have h4 := (hRR s).1
      rw [← hRO s, show f = T.K'.subtype.comp O.subtype from rfl, ← map_map,
        totalDegree_map_of_injective _ (Subfield.subtype_injective _)] at h4
      exact h4
    · rw [hx, ← hev, hRO s]
      exact (hRR s).2
end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TotalDegreeReduction
