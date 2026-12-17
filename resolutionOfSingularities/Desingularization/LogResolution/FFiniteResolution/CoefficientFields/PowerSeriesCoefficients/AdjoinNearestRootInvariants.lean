import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RecenteringStepConstruction
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.KrasnerLemma
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.GaussNormOfRoots
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.AbhyankarInequality.ResidueImage
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace NearestRoot
variable {Ω : Type u} [Field Ω]

theorem isIntegral_and_minpoly_dvd_of_eval_eq_zero (E : Subfield Ω) (f : Polynomial Ω) (hf : f ≠ 0) (hc : ∀ i, f.coeff i ∈ E) {a : Ω}
    (ha : f.eval a = 0) : IsIntegral E a ∧ (minpoly E a).map (algebraMap E Ω) ∣ f := by
  have hl : f ∈ Polynomial.lifts (algebraMap E Ω) := (lifts_iff_coeff_lifts f).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨g, hg⟩ := (mem_lifts f).1 hl
  have hg0 : g ≠ 0 := by
    rintro rfl; rw [Polynomial.map_zero] at hg; exact hf hg.symm
  have hga : aeval a g = 0 := by rw [aeval_def, eval₂_eq_eval_map, hg, ha]
  refine ⟨IsAlgebraic.isIntegral ⟨g, hg0, hga⟩, ?_⟩
  rw [← hg]; exact Polynomial.map_dvd _ (minpoly.dvd E a hga)

theorem isIntegral_of_mem_adjoin_union_singleton {κ : Subfield Ω} (A : IntermediateField κ Ω) {a : Ω} (ha : IsIntegral A a) :
    ∀ x ∈ IntermediateField.adjoin κ ((A : Set Ω) ∪ {a}), IsIntegral A x := by
  intro x hx
  have := IntermediateField.isAlgebraic_adjoin_simple ha
  have h1 : IsIntegral A (⟨x, AdjoinUnionIntegral.mem_adjoin_adjoin_of_mem_adjoin_union A a hx⟩ : IntermediateField.adjoin A {a}) :=
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  exact IntermediateField.isIntegral_iff.1 h1

theorem adjoin_union_singleton_eq_sup {κ : Subfield Ω} (A : IntermediateField κ Ω) (a : Ω) :
    IntermediateField.adjoin κ ((A : Set Ω) ∪ {a}) = A ⊔ κ⟮a⟯ := by
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self]

theorem sup_adjoin_sub_eq {κ : Subfield Ω} (A : IntermediateField κ Ω) {c : Ω} (hc : c ∈ A) (U : Ω) :
    A ⊔ κ⟮U - c⟯ = A ⊔ κ⟮U⟯ := by
  have hcs : ∀ B : IntermediateField κ Ω, A ≤ B → c ∈ B := fun B h => h hc
  apply le_antisymm
  · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
    exact sub_mem ((le_sup_right : κ⟮U⟯ ≤ A ⊔ κ⟮U⟯) (IntermediateField.mem_adjoin_simple_self κ U))
      (hcs _ le_sup_left)
  · refine sup_le le_sup_left (IntermediateField.adjoin_simple_le_iff.2 ?_)
    have := add_mem ((le_sup_right : κ⟮U - c⟯ ≤ A ⊔ κ⟮U - c⟯) (IntermediateField.mem_adjoin_simple_self κ (U - c)))
      (hcs _ le_sup_left)
    simpa using this

theorem transcendental_sub {κ : Subfield Ω} (A : IntermediateField κ Ω) {c U : Ω} (hc : c ∈ A) (hU : Transcendental A U) :
    Transcendental A (U - c) := by
  intro h
  apply hU
  have h2 : IsIntegral A c := isIntegral_algebraMap (R := A) (A := Ω) (x := ⟨c, hc⟩)
  have := h.isIntegral.add h2
  simpa using this.isAlgebraic

end NearestRoot
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace NearestRoot
variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

theorem rationalRank_residueTrdeg_eq_of_isIntegral {κ : Subfield Ω} {w : Valuation Ω ℝ≥0} (A B : IntermediateField κ Ω) (hAB : A ≤ B)
    (hint : ∀ x ∈ B, IsIntegral A x) (htriv : IsTriviallyValued w κ) :
    Desingularization.rationalRank (Desingularization.restrict w B) = Desingularization.rationalRank (Desingularization.restrict w A) ∧ Desingularization.residueTrdeg κ (Desingularization.restrict w B) = Desingularization.residueTrdeg κ (Desingularization.restrict w A) := by
  constructor
  · unfold Desingularization.rationalRank
    congr 1
    ext m
    constructor
    · rintro ⟨x, hx⟩
      rw [Desingularization.LogResolution.LocalMonomialization.multiplicativelyIndependentValues_restrict_iff (w := w)] at hx
      have key : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ c ∈ A.toSubfield, c ≠ 0 ∧ w (x i : Ω) ^ n = w c := fun i => by
        have hi : IsIntegral A.toSubfield ((x i : Ω)) := hint _ (x i).2
        exact GaussNormRoots.isDivisibleValue_valuation_of_isIntegral (w := w) (E := A.toSubfield) (L := A.toSubfield)
          (fun e he ε hε => ⟨e, he, by simpa using hε⟩) hi (hx.1 i)
      choose n hn c hc hc0 hcn using key
      refine ⟨fun i => ⟨c i, hc i⟩, ?_⟩
      rw [Desingularization.LogResolution.LocalMonomialization.multiplicativelyIndependentValues_restrict_iff (w := w)]
      refine ⟨fun i => hc0 i, fun a ha => ?_⟩
      have h2 := hx.2 (fun i => (n i : ℤ) * a i) (by
        rw [← ha]; refine Finset.prod_congr rfl fun i _ => ?_
        rw [← hcn i, zpow_mul, zpow_natCast])
      funext i
      have := congrFun h2 i
      simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
      rcases this with h | h
      · exact absurd h (hn i).ne'
      · exact h
    · rintro ⟨x, hx⟩
      refine ⟨fun i => ⟨x i, hAB (x i).2⟩, ?_⟩
      rw [Desingularization.LogResolution.LocalMonomialization.multiplicativelyIndependentValues_restrict_iff (w := w)] at hx ⊢
      exact hx
  · have hT : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := fun c hc => htriv c (fun h => hc (Subtype.ext h))
    unfold Desingularization.residueTrdeg
    congr 1
    ext m
    constructor
    · rintro ⟨W, hW⟩
      rw [Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_restrict_iff (w := w)] at hW
      obtain ⟨e, he, heI⟩ := Desingularization.LogResolution.Henselization.ResidueTrdegRationalRank.exists_algebraicIndependentResidues_mem_of_approx hT A (fun i => (W i : Ω)) hW
        (fun i => ⟨W i, hint _ (W i).2, by simp⟩)
      exact ⟨fun i => ⟨e i, he i⟩, (Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_restrict_iff (w := w) _).2 heI⟩
    · rintro ⟨W, hW⟩
      refine ⟨fun i => ⟨W i, hAB (W i).2⟩, ?_⟩
      rw [Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_restrict_iff (w := w)] at hW ⊢
      exact hW

end NearestRoot
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace NearestRoot

theorem isThick_invariants_adjoin_nearestRoot {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}
    (hcomp : ThickLocalUniformization.IsCompleteValuation w) (κ : Subfield Ω) (l : IntermediateField κ Ω) (U : Ω) (K0 : Subfield Ω)
    {n r₀ d₀ : ℕ} (htriv : IsTriviallyValued w κ) (hffin : ThickLocalUniformization.IsFFinite κ p) (hvff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l))
    (htrd : Algebra.trdeg κ l + 1 = ((n + 1 : ℕ) : Cardinal)) (hinF : ThickLocalUniformization.InValuationClosure w (l : Set Ω) (K0 : Set Ω))
    (hUin : ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ (K0 : Set Ω), w (U - g) < ε)
    (hdense : ThickLocalUniformization.InValuationClosure w (K0 : Set Ω) ((l ⊔ κ⟮U⟯ : IntermediateField κ Ω) : Set Ω))
    (hthU : ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮U⟯)))
    (hrr : Desingularization.rationalRank (Desingularization.restrict w l) = r₀) (hdd : Desingularization.residueTrdeg κ (Desingularization.restrict w l) = d₀)
    (hrrU : Desingularization.rationalRank (Desingularization.restrict w (l ⊔ κ⟮U⟯)) = r₀) (hddU : Desingularization.residueTrdeg κ (Desingularization.restrict w (l ⊔ κ⟮U⟯)) = d₀)
    (hUtr : Transcendental l U)
    (a z : Ω) (f : Polynomial Ω) (hfl : ∀ i, f.coeff i ∈ l) (hfa : f.eval a = 0)
    (hf' : (derivative f).eval a ≠ 0) (hz : z ∈ l ⊔ κ⟮U⟯)
    (hconj : ∀ y, f.eval y = 0 → y ≠ a → w (z - a) < w (a - y)) :
    let L := IntermediateField.adjoin κ ((l : Set Ω) ∪ {a})
    Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) ∧ ThickLocalUniformization.IsThick p (Desingularization.restrict w L) ∧ Algebra.trdeg κ L = n ∧
      ThickLocalUniformization.InValuationClosure w (L : Set Ω) (K0 : Set Ω) ∧ Desingularization.rationalRank (Desingularization.restrict w L) = r₀ ∧ Desingularization.residueTrdeg κ (Desingularization.restrict w L) = d₀ ∧
      ThickLocalUniformization.IsThick p (Desingularization.restrict w (L ⊔ κ⟮U⟯)) ∧ Desingularization.rationalRank (Desingularization.restrict w (L ⊔ κ⟮U⟯)) = r₀ ∧
      Desingularization.residueTrdeg κ (Desingularization.restrict w (L ⊔ κ⟮U⟯)) = d₀ ∧ Transcendental L U := by
  intro L
  classical
  set F := PMonomialSpan.valuationClosure w K0
  have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ (K0 : Set Ω), w (x - c) < ε) → x ∈ F := fun x hx =>
    (PMonomialSpan.mem_valuationClosure w).2 fun ε hε => hx ε hε
  have hlF : l.toSubfield ≤ F := fun x hx => hmemF x fun ε hε => hinF x hx ε hε
  have hUF : U ∈ F := hmemF _ hUin
  have hFc : IsClosedForValuation w (F : Set Ω) := PMonomialSpan.isClosedForValuation_valuationClosure w K0
  set K : IntermediateField κ Ω := l ⊔ κ⟮U⟯ with hKdef
  let FI : IntermediateField κ Ω := F.toIntermediateField fun x => hlF (l.algebraMap_mem x)
  have hKF : K ≤ FI := sup_le (fun x hx => hlF hx) (IntermediateField.adjoin_simple_le_iff.2 hUF)
  have hFK : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K, w (x - g) < ε := by
    intro x hx ε hε
    obtain ⟨c, hc, h1⟩ := (PMonomialSpan.mem_valuationClosure w).1 hx (ε / 2) (half_pos hε)
    obtain ⟨g, hg, h2⟩ := hdense c hc (ε / 2) (half_pos hε)
    refine ⟨g, hg, ?_⟩
    rw [show x - g = (x - c) + (c - g) by ring]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1.trans (half_lt_self hε)) (h2.trans (half_lt_self hε)))
  have hfl' : Algebra.EssFiniteType κ l := hvff.1
  have hfK : Algebra.EssFiniteType κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup hvff.1 U
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat l
  have hKd : Algebra.trdeg κ K = (d + 1 : ℕ) := by
    rw [Desingularization.LogResolution.LocalMonomialization.trdeg_sup_adjoin_of_transcendental hUtr, hd]; norm_cast
  have hKp : PBasisAndFrobeniusFiniteness.HasPDegree p K (e + (d + 1)) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ K e (d + 1) he hKd
  obtain ⟨m', hm'le, hm'⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeLeOfDense_of_prime p Ω w hcomp K.toSubfield F (fun x hx => hKF hx) hFc
    (fun x hx ε hε => hFK x hx ε hε) (e + (d + 1)) hKp
  have hle := GaussNormRoots.le_of_hasPDegree_of_dense w K.toSubfield F (fun x hx => hKF hx) (fun x hx ε hε => hFK x hx ε hε)
    hthU hKp hm'
  have hfne : f ≠ 0 := fun h => hf' (by rw [h]; simp)
  have hint : IsIntegral l a := AdjoinUnionIntegral.isIntegral_of_eval_eq_zero l f hfne hfl hfa
  have htw := AdjoinUnionIntegral.trdeg_adjoin_union_eq_and_essFiniteType l hint
  have hLd : Algebra.trdeg κ L = d := by rw [htw.1, hd]
  have hdn : d = n := by
    rw [hd] at htrd
    have : d + 1 = n + 1 := by exact_mod_cast htrd
    omega
  set E := closureSubfield w (K : Set Ω) with hEdef
  have hKE : ∀ x ∈ K, x ∈ E := fun x hx =>
    Subfield.subset_closure (show ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ (K : Set Ω), w (x - g) < ε from
      fun ε hε => ⟨x, hx, by simpa using hε⟩)
  have hlK : ∀ x ∈ l, x ∈ K := fun x hx => (le_sup_left : l ≤ K) hx
  obtain ⟨hiE, R0, hR0⟩ := isIntegral_and_minpoly_dvd_of_eval_eq_zero E f hfne (fun i => hKE _ (hlK _ (hfl i))) hfa
  have hQ : (minpoly E a).map E.subtype = (minpoly E a).map (algebraMap E Ω) := rfl
  have hQa : ((minpoly E a).map (algebraMap E Ω)).eval a = 0 := by
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hsep : (derivative ((minpoly E a).map E.subtype)).eval a ≠ 0 := by
    intro h0
    apply hf'
    rw [hR0, derivative_mul, eval_add, eval_mul, eval_mul, hQa, ← hQ, h0]
    simp
  have hz' : IsIntegral E z := isIntegral_algebraMap (R := E) (A := Ω) (x := ⟨z, hKE z hz⟩)
  have hconj' : ∀ c'', aeval c'' (minpoly E a) = 0 → c'' ≠ a → w (z - a) < w (a - c'') := by
    intro y hy hne
    refine hconj y ?_ hne
    rw [hR0, eval_mul, eval_map, ← aeval_def, hy, zero_mul]
  have hmem := krasnerLemma (p := p) Ω w hcomp κ K a z hiE hsep hz' hconj'
  have hbot : IntermediateField.adjoin E ({z} : Set Ω) = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.2 (IntermediateField.mem_bot.2 ⟨⟨z, hKE z hz⟩, rfl⟩)
  rw [hbot] at hmem
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hmem
  have haE : a ∈ E := by rw [← hy]; exact y.2
  have hEF : E ≤ F := Subfield.closure_le.2 fun x hx =>
    PMonomialSpan.valuationClosure_le w K.toSubfield F (fun y hy => hKF hy) hFc ((PMonomialSpan.mem_valuationClosure w).2 hx)
  have haF : a ∈ F := hEF haE
  have hLFI : L ≤ FI := IntermediateField.adjoin_le_iff.2
    (Set.union_subset (fun x hx => hlF hx) (Set.singleton_subset_iff.2 haF))
  have hLF : ∀ x ∈ L, x ∈ F := fun x hx => hLFI hx
  have hInC : ThickLocalUniformization.InValuationClosure w (L : Set Ω) (K0 : Set Ω) := fun x hx ε hε => (PMonomialSpan.mem_valuationClosure w).1 (hLF x hx) ε hε
  have hlL : l ≤ L := fun x hx => IntermediateField.subset_adjoin κ _ (Set.mem_union_left _ hx)
  set CL : Subfield Ω := Subfield.closure ((L.toSubfield : Set Ω) ∪ {U}) with hCLdef
  have hκCL : ∀ x : κ, algebraMap κ Ω x ∈ CL := fun x => Subfield.subset_closure (Or.inl (L.algebraMap_mem x))
  have hLU_le : L ⊔ κ⟮U⟯ ≤ CL.toIntermediateField hκCL :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hLU : (L ⊔ κ⟮U⟯).toSubfield = CL := by
    apply le_antisymm
    · exact fun x hx => hLU_le hx
    · refine Subfield.closure_le.2 (Set.union_subset (fun x hx => (le_sup_left : L ≤ L ⊔ κ⟮U⟯) hx) ?_)
      exact Set.singleton_subset_iff.2
        ((le_sup_right : κ⟮U⟯ ≤ L ⊔ κ⟮U⟯) (IntermediateField.mem_adjoin_simple_self κ U))
  have hKLU : K ≤ L ⊔ κ⟮U⟯ := sup_le (hlL.trans le_sup_left) le_sup_right
  have hdCL : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (CL : Set Ω) := fun x hx ε hε => by
    obtain ⟨g, hg, h⟩ := hFK x hx ε hε
    exact ⟨g, hLU_le (hKLU hg), h⟩
  have hLe : Algebra.EssFiniteType κ L := htw.2 hvff.1
  have hLp : PBasisAndFrobeniusFiniteness.HasPDegree p L (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p κ L e d he hLd
  have hp1c := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.thickOfDenseAdjoin_of_prime p Ω w hcomp L.toSubfield F U m' (e + d) (fun x hx => hLF x hx) hUF hFc
    hdCL hm' hLp (by omega)
  have hthL : ThickLocalUniformization.IsThick p (Desingularization.restrict w L) := hp1c.1
  have hthLU : ThickLocalUniformization.IsThick p (Desingularization.restrict w (L ⊔ κ⟮U⟯)) := by
    have h2 : ThickLocalUniformization.IsThick p (Valuation.comap CL.subtype w) := hp1c.2
    rw [← hLU] at h2
    exact h2
  have hr1 := rationalRank_residueTrdeg_eq_of_isIntegral l L hlL (isIntegral_of_mem_adjoin_union_singleton l hint) htriv
  have hB : L ⊔ κ⟮U⟯ = IntermediateField.adjoin κ ((K : Set Ω) ∪ {a}) := by
    rw [adjoin_union_singleton_eq_sup K a]
    show IntermediateField.adjoin κ ((l : Set Ω) ∪ {a}) ⊔ κ⟮U⟯ = _
    rw [adjoin_union_singleton_eq_sup l a, hKdef, sup_right_comm]
  have hintK : IsIntegral K a := AdjoinUnionIntegral.isIntegral_of_eval_eq_zero K f hfne (fun i => hlK _ (hfl i)) hfa
  have hr2 := rationalRank_residueTrdeg_eq_of_isIntegral K (L ⊔ κ⟮U⟯) hKLU (by rw [hB]; exact isIntegral_of_mem_adjoin_union_singleton K hintK) htriv
  refine ⟨⟨hLe, fun c hc => hvff.2.1 c hc, ?_⟩, hthL, hLd.trans (by rw [hdn]), hInC, hr1.1.trans hrr,
    hr1.2.trans hdd, hthLU, hr2.1.trans hrrU, hr2.2.trans hddU, AdjoinUnionIntegral.transcendental_adjoin_union_of_isIntegral l hint hUtr⟩
  obtain ⟨x, hx⟩ := hvff.2.2
  exact ⟨⟨x.1, hlL x.2⟩, hx⟩

end NearestRoot
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem thickInvariants_of_adjoinNearestRoot : ThickInvariantsOfAdjoinNearestRoot.{u} p := by
  intro Ω _ _ _ w hcomp κ₀ K₀ n r₀ d₀ ψ _ _ hKF σ rc hStepHyp
  obtain ⟨K0, hK0⟩ := hKF
  subst hK0
  have hfl : ∀ i, rc.f.coeff i ∈ σ.l := fun i => by
    obtain ⟨s, -, hs⟩ := Subalgebra.mem_map.1 (hStepHyp.2.2.1 i); rw [← hs]; exact s.2
  have hUK : σ.U ∈ σ.l ⊔ σ.κ⟮σ.U⟯ :=
    (le_sup_right : σ.κ⟮σ.U⟯ ≤ σ.l ⊔ σ.κ⟮σ.U⟯) (IntermediateField.mem_adjoin_simple_self σ.κ σ.U)
  have H := NearestRoot.isThick_invariants_adjoin_nearestRoot hcomp σ.κ σ.l σ.U K0 σ.triv σ.ffin σ.vff σ.trdeg σ.inF σ.Uin σ.dense σ.thickU σ.rr σ.dd
    σ.rrU σ.ddU σ.Utr rc.c σ.U rc.f hfl hStepHyp.2.2.2.2.1 hStepHyp.2.2.2.2.2.1 hUK
    (fun y hy hne => hStepHyp.2.2.2.2.2.2.1 y hy hne)
  have hcL : rc.c ∈ adjoinRootField p σ rc.c := IntermediateField.subset_adjoin σ.κ _ (Set.mem_union_right _ rfl)
  have hS : adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U - rc.c⟯ = adjoinRootField p σ rc.c ⊔ σ.κ⟮σ.U⟯ := NearestRoot.sup_adjoin_sub_eq _ hcL σ.U
  rw [hS]
  exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1,
    H.2.2.2.2.2.2.2.2.1, NearestRoot.transcendental_sub _ hcL H.2.2.2.2.2.2.2.2.2⟩

theorem adjoinRootField_hasStateInvariants : AdjoinRootFieldHasStateInvariants.{u} p := by
  intro Ω _ _ _ w hcomp κ₀ K₀ n r₀ d₀ ψ _ _ hKF σ rc hStepHyp
  obtain ⟨K0, hK0⟩ := hKF
  subst hK0
  have hfl : ∀ i, rc.f.coeff i ∈ σ.l := fun i => by
    obtain ⟨s, -, hs⟩ := Subalgebra.mem_map.1 (hStepHyp.2.2.2.2.2.1 i); rw [← hs]; exact s.2
  have hUK : σ.U ^ p ^ rc.j ∈ σ.l ⊔ σ.κ⟮σ.U⟯ := pow_mem
    ((le_sup_right : σ.κ⟮σ.U⟯ ≤ σ.l ⊔ σ.κ⟮σ.U⟯) (IntermediateField.mem_adjoin_simple_self σ.κ σ.U)) _
  have H := NearestRoot.isThick_invariants_adjoin_nearestRoot hcomp σ.κ σ.l σ.U K0 σ.triv σ.ffin σ.vff σ.trdeg σ.inF σ.Uin σ.dense σ.thickU σ.rr σ.dd
    σ.rrU σ.ddU σ.Utr rc.a (σ.U ^ p ^ rc.j) rc.f hfl hStepHyp.2.2.2.2.2.2.2.1 hStepHyp.2.2.2.2.2.2.2.2.1 hUK
    (fun y hy hne => lt_of_lt_of_le hStepHyp.2.2.2.2.1 (hStepHyp.2.2.2.2.2.2.2.2.2.1 y hy hne))
  exact ⟨H.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1,
    H.2.2.2.2.2.2.2.2.1⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
