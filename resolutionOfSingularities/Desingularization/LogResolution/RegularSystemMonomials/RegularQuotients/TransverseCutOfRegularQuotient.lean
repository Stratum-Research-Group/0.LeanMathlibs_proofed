import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.SpecializationFactors
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
import Desingularization.SemistableReduction.SncBlowups.LogCoordinateMonomials
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfRegularParameters
import Desingularization.SemistableReduction.SncBlowups.HeightAndTrdeg
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebra
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped BigOperators

namespace Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients
open IsLocalRing
universe u

theorem maximalIdeal_eq_comap_quotient {R : Type u} [CommRing R] [IsLocalRing R] (I : Ideal R) (hI : I ≤ maximalIdeal R)
    [IsLocalRing (R ⧸ I)] : maximalIdeal R = (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) := by
  have hmax : ((maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

theorem exists_mem_not_mem_maximalIdeal_sq {R : Type u} [CommRing R] [IsRegularLocalRing R] (P : Ideal R) [hPp : P.IsPrime]
    (hP : P ≠ ⊥) (hq : IsRegularLocalRing (R ⧸ P)) : ∃ x ∈ P, x ∉ maximalIdeal R ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hPm2 : P ≤ maximalIdeal R ^ 2 := fun x hx => hcon x hx
  have hPm : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hPp.ne_top
  obtain ⟨t, ht, htsp⟩ := (IsNoetherian.noetherian (maximalIdeal (R ⧸ P))).exists_span_set_encard_eq_spanFinrank
  have htfin : t.Finite := Set.finite_of_encard_eq_coe ht
  choose lift hlift using fun a : R ⧸ P => Ideal.Quotient.mk_surjective a
  have hmap : Ideal.map (Ideal.Quotient.mk P) (Ideal.span (lift '' t)) = maximalIdeal (R ⧸ P) := by
    rw [Ideal.map_span, Set.image_image]
    simp only [hlift, Set.image_id']
    exact htsp
  have hm : maximalIdeal R = Ideal.span (lift '' t) ⊔ P := by
    rw [maximalIdeal_eq_comap_quotient P hPm, ← hmap,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hle : maximalIdeal R ≤ Ideal.span (lift '' t) := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
    calc maximalIdeal R = Ideal.span (lift '' t) ⊔ P := hm
      _ ≤ Ideal.span (lift '' t) ⊔ maximalIdeal R • maximalIdeal R := by
        apply sup_le_sup_left
        rw [Ideal.smul_eq_mul, ← pow_two]
        exact hPm2
  have heq : maximalIdeal R = Ideal.span (lift '' t) := le_antisymm hle (by rw [hm]; exact le_sup_left)
  have hab : Submodule.spanFinrank (maximalIdeal R) ≤ Submodule.spanFinrank (maximalIdeal (R ⧸ P)) := by
    rw [heq]
    calc Submodule.spanFinrank (Ideal.span (lift '' t)) ≤ (lift '' t).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (htfin.image _)
      _ ≤ t.ncard := Set.ncard_image_le htfin
      _ = Submodule.spanFinrank (maximalIdeal (R ⧸ P)) := by rw [Set.ncard_def, ht, ENat.toNat_natCast]
  have := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain R
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hxle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hxP
  have h1 : ringKrullDim (R ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim R :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0)
  have h2 : ringKrullDim (R ⧸ P) ≤ ringKrullDim (R ⧸ Ideal.span {x}) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hxle) (Ideal.Quotient.factor_surjective hxle)
  have h3 : ringKrullDim (R ⧸ P) + 1 ≤ ringKrullDim R := le_trans (add_le_add h2 le_rfl) h1
  rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ P),
    ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at h3
  have h4 : Submodule.spanFinrank (maximalIdeal (R ⧸ P)) + 1 ≤ Submodule.spanFinrank (maximalIdeal R) := by
    exact_mod_cast h3
  omega

theorem exists_span_eq_maximalIdeal_of_ringKrullDim_eq {R : Type u} [CommRing R] [IsRegularLocalRing R] (n : ℕ) (hn : ringKrullDim R = n) :
    ∃ z : Fin n → R, Ideal.span (Set.range z) = maximalIdeal R := by
  obtain ⟨s, hs, hsp⟩ := (IsNoetherian.noetherian (maximalIdeal R)).exists_span_set_encard_eq_spanFinrank
  have hsr := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hn] at hsr
  have hsn : Submodule.spanFinrank (maximalIdeal R) = n := by exact_mod_cast hsr
  rw [hsn] at hs
  obtain ⟨t, rfl⟩ := (Set.finite_of_encard_eq_coe hs).exists_finset_coe
  have htc : t.card = n := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hs
    exact_mod_cast hs
  refine ⟨fun i => ((t.equivFin.symm (Fin.cast htc.symm i)) : R), ?_⟩
  have hr : Set.range (fun i : Fin n => ((t.equivFin.symm (Fin.cast htc.symm i)) : R)) = ↑t := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (t.equivFin.symm _).2
    · intro hx
      exact ⟨Fin.cast htc (t.equivFin ⟨x, hx⟩), by simp⟩
  rw [hr]
  exact hsp

theorem exists_regularSystemOfParameters_prime_eq_span_of_regular_quotient (n : ℕ) : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (P : Ideal R) [P.IsPrime],
    ringKrullDim R = n → IsRegularLocalRing (R ⧸ P) →
    ∃ (z : Fin n → R) (S : Finset (Fin n)), Ideal.span (Set.range z) = maximalIdeal R ∧
      P = Ideal.span (z '' (S : Set (Fin n))) := by
  induction n with
  | zero =>
    intro R _ _ P _ hn hq
    obtain ⟨z, hz⟩ := exists_span_eq_maximalIdeal_of_ringKrullDim_eq 0 hn
    refine ⟨z, ∅, hz, ?_⟩
    have hm : maximalIdeal R = ⊥ := by
      rw [← hz, Set.range_eq_empty, Ideal.span_empty]
    have hPm : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty]
    exact le_bot_iff.mp (hm ▸ hPm)
  | succ k ih =>
    intro R _ _ P _ hn hq
    by_cases hP : P = ⊥
    · obtain ⟨z, hz⟩ := exists_span_eq_maximalIdeal_of_ringKrullDim_eq (k + 1) hn
      refine ⟨z, ∅, hz, ?_⟩
      rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, hP]
    obtain ⟨x, hxP, hx2⟩ := exists_mem_not_mem_maximalIdeal_sq P hP hq
    have hPm : P ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)
    have hxm : x ∈ maximalIdeal R := hPm hxP
    have hreg' : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isRegularLocalRing_quotient_span_singleton hxm hx2
    have hdim : ringKrullDim (R ⧸ Ideal.span {x}) = k := by
      have h1 := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hxm hx2
      rw [hn, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {x})] at h1
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {x})]
      have h2 : Submodule.spanFinrank (maximalIdeal (R ⧸ Ideal.span {x})) + 1 = k + 1 := by exact_mod_cast h1
      have h3 : Submodule.spanFinrank (maximalIdeal (R ⧸ Ideal.span {x})) = k := by omega
      rw [h3]
    have hxle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem _).2 hxP
    have hP' : (P.map (Ideal.Quotient.mk (Ideal.span {x}))).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hxle)
    have hq' : IsRegularLocalRing ((R ⧸ Ideal.span {x}) ⧸ P.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
      IsRegularLocalRing.of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hxle).symm
    obtain ⟨z', S', hz', hPS'⟩ := ih (R ⧸ Ideal.span {x}) (P.map (Ideal.Quotient.mk (Ideal.span {x}))) hdim hq'
    choose w hw using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (z' i)
    have hcm := Ideal.comap_map_of_surjective' (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective
    rw [Ideal.mk_ker] at hcm
    refine ⟨Fin.cons x w, insert 0 (S'.map (Fin.succEmb k)), ?_, ?_⟩
    · have hzr : Set.range z' = Ideal.Quotient.mk (Ideal.span {x}) '' Set.range w := by
        rw [← Set.range_comp]
        congr 1
        funext i
        exact (hw i).symm
      rw [Fin.range_cons, Ideal.span_insert,
        maximalIdeal_eq_comap_quotient (Ideal.span {x}) ((Ideal.span_singleton_le_iff_mem _).2 hxm),
        ← hz', hzr, ← Ideal.map_span, hcm, sup_comm]
    · have himg : (Fin.cons x w : Fin (k + 1) → R) '' ↑(insert 0 (S'.map (Fin.succEmb k))) =
          insert x (w '' ↑S') := by
        rw [Finset.coe_insert, Set.image_insert_eq, Finset.coe_map, Set.image_image]
        rfl
      have hzs : z' '' ↑S' = Ideal.Quotient.mk (Ideal.span {x}) '' (w '' ↑S') := by
        rw [Set.image_image]
        exact Set.image_congr (fun i _ => (hw i).symm)
      rw [himg, Ideal.span_insert]
      calc P = Ideal.comap (Ideal.Quotient.mk (Ideal.span {x})) (P.map (Ideal.Quotient.mk (Ideal.span {x}))) := by
            rw [hcm, sup_eq_left.2 hxle]
        _ = Ideal.span {x} ⊔ Ideal.span (w '' ↑S') := by
            rw [hPS', hzs, ← Ideal.map_span, hcm, sup_comm]

section
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem card_le_of_independent_mod_sq {R : Type*} [CommRing R] [IsLocalRing R] {c t : ℕ}
    (z' : Fin c → R) (s' : Fin t → R) (hz'm : ∀ l, z' l ∈ IsLocalRing.maximalIdeal R)
    (hs'm : ∀ j, s' j ∈ IsLocalRing.maximalIdeal R)
    (hind : ∀ a : Fin c → R, ∑ i, a i * z' i ∈ IsLocalRing.maximalIdeal R ^ 2 → ∀ l, a l ∈ IsLocalRing.maximalIdeal R)
    (hspan : ∀ l, z' l ∈ Ideal.span (Set.range s')) : c ≤ t := by
  classical
  let v : Fin c → IsLocalRing.CotangentSpace R := fun l => (IsLocalRing.maximalIdeal R).toCotangent ⟨z' l, hz'm l⟩
  let w : Fin t → IsLocalRing.CotangentSpace R := fun j => (IsLocalRing.maximalIdeal R).toCotangent ⟨s' j, hs'm j⟩
  have hli : LinearIndependent (IsLocalRing.ResidueField R) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    choose a ha using fun i => IsLocalRing.residue_surjective (g i)
    have hmem : (∑ i, a i * z' i) ∈ IsLocalRing.maximalIdeal R :=
      Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hz'm i))
    have hsum : (∑ i, a i * z' i) ∈ IsLocalRing.maximalIdeal R ^ 2 := by
      have h0 : (IsLocalRing.maximalIdeal R).toCotangent ⟨∑ i, a i * z' i, hmem⟩ = 0 := by
        rw [← hg]
        have he : (⟨∑ i, a i * z' i, hmem⟩ : IsLocalRing.maximalIdeal R) =
            ∑ i, a i • (⟨z' i, hz'm i⟩ : IsLocalRing.maximalIdeal R) := by
          ext
          simp [smul_eq_mul]
        rw [he, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, ← ha i, ← IsLocalRing.ResidueField.algebraMap_eq, algebraMap_smul]
      exact (Ideal.toCotangent_eq_zero _ _).1 h0
    rw [← ha l]
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hind a hsum l)
  have hsp : Set.range v ⊆ ↑(Submodule.span (IsLocalRing.ResidueField R) (Set.range w)) := by
    rintro _ ⟨l, rfl⟩
    obtain ⟨b, hb⟩ := (Ideal.mem_span_range_iff_exists_fun).1 (hspan l)
    have he : (⟨z' l, hz'm l⟩ : IsLocalRing.maximalIdeal R) =
        ∑ j, b j • (⟨s' j, hs'm j⟩ : IsLocalRing.maximalIdeal R) := by
      ext
      simp [← hb, smul_eq_mul]
    show (IsLocalRing.maximalIdeal R).toCotangent ⟨z' l, hz'm l⟩ ∈ _
    rw [he, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, ← algebraMap_smul (IsLocalRing.ResidueField R)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcard := linearIndependent_le_span' v hli (Set.range w) hsp
  rw [Cardinal.mk_fin] at hcard
  have h2 : Fintype.card (Set.range w) ≤ t := by
    simpa using Fintype.card_range_le w
  have h3 : (c : Cardinal) ≤ (t : Cardinal) := hcard.trans (by exact_mod_cast h2)
  exact_mod_cast h3

private theorem coe_mem_mul_of_mem_maximalIdeal_sq {ξ : Subalgebra k K} [IsLocalRing ξ] {x : ξ}
    (hx : x ∈ IsLocalRing.maximalIdeal ξ ^ 2) :
    (x : K) ∈ (↑(Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ) *
      Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ)) : Set K) := by
  have hNU := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.nonUnits_eq_image_maximalIdeal ξ
  have hle : IsLocalRing.maximalIdeal ξ ^ 2 ≤
      (Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ) *
        Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ)).comap (Algebra.linearMap ξ K) := by
    rw [pow_two, Ideal.mul_le]
    intro r hr s hs
    rw [Submodule.mem_comap]
    show (r : K) * (s : K) ∈ _
    apply Submodule.mul_mem_mul <;> apply Submodule.subset_span <;> rw [hNU]
    · exact ⟨r, hr, rfl⟩
    · exact ⟨s, hs, rfl⟩
  exact hle hx

theorem card_le_of_minimalGenerators {ξ : Subalgebra k K} [IsLocalRing ξ] {c t : ℕ} {z : Fin c → K} {s : Fin t → K}
    (hz : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem ξ z) (hs : ∀ j, s j ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ) (hzs : ∀ l, z l ∈ _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range s)) : c ≤ t := by
  classical
  have hNU := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.nonUnits_eq_image_maximalIdeal ξ
  have hzN : ∀ l, z l ∈ Subtype.val '' (↑(IsLocalRing.maximalIdeal ξ) : Set ξ) := by
    intro l
    rw [← hNU, hz.1]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hsN : ∀ j, s j ∈ Subtype.val '' (↑(IsLocalRing.maximalIdeal ξ) : Set ξ) := by
    intro j
    rw [← hNU]
    exact hs j
  choose z' hz'm hz'v using fun l => (Set.mem_image _ _ _).1 (hzN l)
  choose s' hs'm hs'v using fun j => (Set.mem_image _ _ _).1 (hsN j)
  refine card_le_of_independent_mod_sq z' s' hz'm hs'm ?_ ?_
  · intro a hsum l
    have hK := coe_mem_mul_of_mem_maximalIdeal_sq hsum
    have hK' : ∑ i, (fun i => ((a i : ξ) : K)) i * z i ∈ (↑(Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ) *
        Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ)) : Set K) := by
      convert hK using 1
      simp [← hz'v]
    have hl := hz.2 (fun i => ((a i : ξ) : K)) (fun i => (a i).2) hK' l
    rw [hNU] at hl
    obtain ⟨x, hxm, hx⟩ := hl
    have hxa : x = a l := Subtype.ext hx
    rw [← hxa]
    exact hxm
  · intro l
    have h1 := hzs l
    have hs_eq : Set.range s = Subtype.val '' Set.range s' := by
      ext x
      simp [hs'v]
    rw [hs_eq, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.spanIn_image_eq_image_span] at h1
    obtain ⟨x, hx, hxz⟩ := h1
    have hx' : x = z' l := Subtype.ext (hxz.trans (hz'v l).symm)
    rw [← hx']
    exact hx

end

end Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients

namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.SingularLocusIdeals IsLocalRing
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem isLocalization {A R : Subalgebra k K} (hAR : A ≤ R) (q : Ideal ↥A) [q.IsPrime]
    (hR : R = _root_.Desingularization.LogRegularModels.localizationAt A q) :
    @IsLocalization.AtPrime ↥A _ ↥R _ (Subalgebra.inclusion hAR).toRingHom.toAlgebra q _ := by
  letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have hne : ∀ b : A, b ∉ q → (b : K) ≠ 0 := by
    intro b hb h0
    apply hb
    have : b = 0 := Subtype.ext h0
    rw [this]
    exact q.zero_mem
  have hinv : ∀ b : A, b ∉ q → ((b : K))⁻¹ ∈ R := by
    intro b hb
    rw [hR]
    exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    refine IsUnit.of_mul_eq_one (⟨_, hinv b hb⟩ : R) ?_
    apply Subtype.ext
    show (b : K) * (b : K)⁻¹ = 1
    exact mul_inv_cancel₀ (hne b hb)
  · intro z
    have hz : (z : K) ∈ _root_.Desingularization.LogRegularModels.localizationAt A q := hR ▸ z.2
    have key : ∃ a b : A, b ∉ q ∧ (z : K) * (b : K) = (a : K) := by
      refine Algebra.adjoin_induction (p := fun x _ => ∃ a b : A, b ∉ q ∧ x * (b : K) = (a : K))
        ?_ ?_ ?_ ?_ hz
      · rintro x (hx | ⟨b, hb, rfl⟩)
        · exact ⟨⟨x, hx⟩, 1, q.primeCompl.one_mem, by simp⟩
        · exact ⟨1, b, hb, by simp [inv_mul_cancel₀ (hne b hb)]⟩
      · intro r
        exact ⟨algebraMap k A r, 1, q.primeCompl.one_mem, by simp⟩
      · rintro x y _ _ ⟨a1, b1, hb1, h1⟩ ⟨a2, b2, hb2, h2⟩
        refine ⟨a1 * b2 + a2 * b1, b1 * b2, q.primeCompl.mul_mem hb1 hb2, ?_⟩
        push_cast
        rw [← h1, ← h2]
        ring
      · rintro x y _ _ ⟨a1, b1, hb1, h1⟩ ⟨a2, b2, hb2, h2⟩
        refine ⟨a1 * a2, b1 * b2, q.primeCompl.mul_mem hb1 hb2, ?_⟩
        push_cast
        rw [← h1, ← h2]
        ring
    obtain ⟨a, b, hb, hab⟩ := key
    refine ⟨(a, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    exact hab
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : x = y := Subalgebra.inclusion_injective hAR hxy
    rw [this]

private theorem essFiniteType {A R : Subalgebra k K} (hA : A.FG) (hAR : A ≤ R) (q : Ideal ↥A) [q.IsPrime]
    (hR : R = _root_.Desingularization.LogRegularModels.localizationAt A q) :
    Algebra.EssFiniteType k ↥R := by
  letI : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have := isLocalization hAR q hR
  have : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  have : Algebra.EssFiniteType A R := Algebra.EssFiniteType.of_isLocalization R q.primeCompl
  exact Algebra.EssFiniteType.comp k A R

theorem isTransverseCut_of_regular_quotient [Desingularization.PerfectBaseField k] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (y η : S) (h : η ⤳ y)
    (hR : IsRegularLocalRing (S.presheaf.stalk y))
    (hq : IsRegularLocalRing (S.presheaf.stalk y ⧸
      (IsLocalRing.maximalIdeal (S.presheaf.stalk η)).comap (S.presheaf.stalkSpecializes h).hom))
    (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (h1 : (1 : K) ∈ π (M.stalkSubalgebra y)) (c : ℕ) (z : Fin c → K) (hz : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (M.stalkSubalgebra η) z) :
    Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π (M.stalkSubalgebra η) (M.stalkSubalgebra y) c := by
  classical
  set R := M.stalkSubalgebra y with hRdef
  set ξ := M.stalkSubalgebra η with hξdef
  have hRloc : IsLocalRing ↥R := StalkSpecialization.isLocalRing_stalkSubalgebra M y
  have hξloc : IsLocalRing ↥ξ := StalkSpecialization.isLocalRing_stalkSubalgebra M η
  have hle : R ≤ ξ := StalkSpecialization.stalkSubalgebra_le_of_specializes M h
  have : IsRegularLocalRing (S.presheaf.stalk y) := hR
  have hRreg : IsRegularLocalRing ↥R :=
    IsRegularLocalRing.of_ringEquiv (Normalization.stalkEquivStalkSubalgebra M y)
  let P : Ideal ↥R := (maximalIdeal ↥ξ).comap (Subalgebra.inclusion hle)
  have hPprime : P.IsPrime := Ideal.comap_isPrime _ _
  have hPmem : ∀ x : ↥R, x ∈ P ↔ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn ξ (x : K) := by
    intro x
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff,
      ← LogCharts.SncRegularity.isUnit_coe_iff_isUnit, Subalgebra.coe_inclusion]
  
  have hPreg : IsRegularLocalRing (↥R ⧸ P) := by
    have key : ∀ a, ((Normalization.stalkEquivStalkSubalgebra M y a : ↥R) : K) =
        AffineCharts.stalkToField M y a := fun a => rfl
    have hPeq : P = Ideal.map (Normalization.stalkEquivStalkSubalgebra M y : ↑(S.presheaf.stalk y) →+* ↥R)
        ((IsLocalRing.maximalIdeal (S.presheaf.stalk η)).comap (S.presheaf.stalkSpecializes h).hom) := by
      rw [Ideal.map_comap_of_equiv]
      ext x
      rw [hPmem, Ideal.mem_comap, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff,
        StalkSpecialization.isUnit_iff_isUnit_stalkToField M η,
        StalkSpecialization.stalkToField_stalkSpecializes, ← key, RingEquiv.apply_symm_apply]
    have := hq
    exact IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv _ P _ hPeq)
  obtain ⟨n, -, -, hdim⟩ := RegularParameters.exists_regularSystemOfParameters R
  obtain ⟨z1, S0, hz1, hPS⟩ :=
    RegularQuotients.exists_regularSystemOfParameters_prime_eq_span_of_regular_quotient n ↥R P hdim hPreg
  
  obtain ⟨U, hUaff, hyU, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  have hηU : genericPoint ↥S ∈ U := SectionSubalgebras.genericPoint_mem hyU
  set A := SectionSubalgebras.sectionsSubalgebra M U hηU with hAdef
  have hAfg : A.FG := _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.sectionsSubalgebra_fg M hUaff hηU
  have hAspan : SpansFractionField A :=
    _root_.Desingularization.SemistableReduction.RegularSncBlowups.IntegralClosureBlowup.spansFractionField_sectionsSubalgebra M hUaff hηU
  have hRspec : R ∈ _root_.Desingularization.LogRegularModels.spec A :=
    SectionSubalgebras.stalkSubalgebra_mem_spec M hUaff hyU
  have : Algebra.FiniteType k ↥A := (Subalgebra.fg_iff_finiteType A).1 hAfg
  have := JacobianCriterionIffCut.isFractionRing_of_spansFractionField A hAspan
  obtain ⟨N, -, hN⟩ :=
    _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.exists_ringKrullDim_eq_and_trdeg_eq k ↥A
  have hKN : Algebra.trdeg k K = N := by
    rw [← LogCharts.TrdegResidueField.trdeg_fractionRing_eq A,
      _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing, hN]
  let ρ : ↥R →ₐ[k] ResidueField ↥R := IsScalarTower.toAlgHom k ↥R (ResidueField ↥R)
  have hρ : IsResidueMap R ρ := by
    refine ⟨fun w => ?_, fun f => ?_⟩
    · obtain ⟨v, hv⟩ := residue_surjective w
      exact ⟨v, by simp [ρ, IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq, hv]⟩
    · rw [show ρ f = residue ↥R f by simp [ρ, IsScalarTower.toAlgHom_apply, ResidueField.algebraMap_eq],
        residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, LogCharts.SncRegularity.isUnit_coe_iff_isUnit]
  obtain ⟨q, hqprime, -, hRq, h', d', hqh, hd', hsum⟩ :=
    JacobianCriterionIffCut.exists_isPrime_height_add_trdeg_residueField_eq
      (ChartProperties.subalgebraSpectrumProperties k) (LogCharts.LogChartProperties.dimensionFormula k)
      hAfg hAspan hRspec N hKN ρ hρ
  have hAR : A ≤ R := by
    rw [hRq]; exact fun a ha => Algebra.subset_adjoin (Set.mem_union_left _ ha)
  letI : Algebra ↥A ↥R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  have hloc := isLocalization hAR q hRq
  have : Algebra.EssFiniteType k ↥R := essFiniteType hAfg hAR q hRq
  have : PerfectField k := by
    obtain ⟨hp⟩ := ‹Desingularization.PerfectBaseField k›; exact hp
  obtain ⟨d, Wt, hd, hWt, hsep⟩ := LogCharts.SncRegularity.exists_residue_transcendenceBasis_lift R
  have hdimR : ringKrullDim ↥R = q.height := IsLocalization.AtPrime.ringKrullDim_eq_height q ↥R
  have hnh : n = h' := by
    rw [hdim, hqh] at hdimR
    exact_mod_cast hdimR
  have hdd : d = d' := by
    have := hd.symm.trans hd'
    exact_mod_cast this
  have hKtr : Algebra.trdeg k K = ↑(0 + n + d) := by
    rw [hKN, ← hsum, hnh, hdd, zero_add]
  
  have hnon : _root_.Desingularization.LogRegularModels.nonUnits R =
      _root_.Desingularization.LogRegularModels.spanIn R
        ((Set.range fun i : Fin 0 => ((Fin.elim0 i : Kˣ) : K)) ∪ Set.range fun l => (z1 l : K)) := by
    rw [Set.range_eq_empty, Set.empty_union, LogCharts.SncRegularity.nonUnits_eq_image_maximalIdeal R,
      show (Set.range fun l => (z1 l : K)) = Subtype.val '' Set.range z1 from Set.range_comp _ _,
      LogCharts.SncRegularity.spanIn_image_eq_image_span, hz1]
  obtain ⟨C, hC, -, h2C, -, hCy⟩ :=
    exists_isSncLogCoord_of_regularParameters (πR := π R) (fun i : Fin 0 => Fin.elim0 i)
      (fun l => (z1 l : K)) Wt hnon hWt hsep hKtr
      (by rw [RegularParameters.rad_eq_of_one_mem h1, RegularParameters.rad_eq_of_one_mem (by simp)])
  
  have hcard : S0.card = c := by
    have hzmem : ∀ l, z l ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := fun l => by
      rw [hz.1]; exact Submodule.subset_span (Set.mem_range_self l)
    have hzξ : ∀ l, z l ∈ ξ := fun l => (hzmem l).1
    have hnotP : ∀ u : ↥R, _root_.Desingularization.LogRegularModels.IsUnitIn ξ (u : K) → u ∉ P :=
      fun u hu hP => (hPmem u).1 hP hu
    
    have hspan_mono : ∀ {T : Set K} {x : K}, x ∈ _root_.Desingularization.LogRegularModels.spanIn R T →
        x ∈ _root_.Desingularization.LogRegularModels.spanIn ξ T := by
      intro T x hx
      simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact zero_mem _
      | add x x' _ _ hx hx' => exact add_mem hx hx'
      | smul r x _ hx =>
        have e : r • x = (Subalgebra.inclusion hle r) • x := rfl
        rw [e]; exact Submodule.smul_mem _ _ hx
    let s : Fin S0.card → K := fun j => (z1 (S0.orderEmbOfFin rfl j) : K)
    have hrange : Set.range s = Subtype.val '' (z1 '' (S0 : Set (Fin n))) := by
      rw [← Finset.range_orderEmbOfFin S0 rfl, ← Set.range_comp, ← Set.range_comp]; rfl
    have hs : ∀ j, s j ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
      intro j
      have hjP : z1 (S0.orderEmbOfFin rfl j) ∈ P := by
        rw [hPS]; exact Ideal.subset_span ⟨_, by simp, rfl⟩
      exact ⟨hle (z1 _).2, (hPmem _).1 hjP⟩
    have hzs : ∀ l, z l ∈ _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range s) := by
      intro l
      obtain ⟨a, ha, t, ht, htu, hzt⟩ := exists_mul_eq_of_specializes M h (hzξ l)
      have haP : (⟨a, ha⟩ : ↥R) ∈ P := by
        rw [hPmem]
        intro hu
        apply (hzmem l).2
        refine ⟨hzξ l, fun h0 => hu.2.1 (show a = 0 by rw [← hzt, h0, zero_mul]), ?_⟩
        have e : (z l)⁻¹ = t * a⁻¹ := by
          rw [← hzt, mul_inv, mul_left_comm, mul_inv_cancel₀ htu.2.1, mul_one]
        rw [e]; exact ξ.mul_mem (hle ht) hu.2.2
      have haS : a ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.range s) := by
        rw [hrange, LogCharts.SncRegularity.spanIn_image_eq_image_span, ← hPS]
        exact ⟨⟨a, ha⟩, haP, rfl⟩
      have haξ := hspan_mono haS
      have e : z l = (⟨t⁻¹, htu.2.2⟩ : ↥ξ) • a := by
        show z l = t⁻¹ * a
        rw [← hzt, mul_comm (z l), ← mul_assoc, inv_mul_cancel₀ htu.2.1, one_mul]
      rw [e]
      simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at haξ ⊢
      exact Submodule.smul_mem _ _ haξ
    have hcle : c ≤ S0.card := RegularQuotients.card_le_of_minimalGenerators hz hs hzs
    
    choose a ha t ht htu hzt using fun l => exists_mul_eq_of_specializes M h (hzξ l)
    let g : Fin c → ↥R := fun l => ⟨a l, ha l⟩
    let J : Ideal ↥R := Ideal.span (↑(Finset.univ.image g) : Set ↥R)
    have key : ∀ f ∈ _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range z),
        ∃ u : ↥R, u ∉ P ∧ ∃ j : ↥R, j ∈ J ∧ f * (u : K) = j := by
      intro f hf
      simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨l, rfl⟩ := hx
        exact ⟨⟨t l, ht l⟩, hnotP _ (htu l), g l, Ideal.subset_span (by simp), hzt l⟩
      | zero => exact ⟨1, fun h1P => hPprime.ne_top ((Ideal.eq_top_iff_one _).2 h1P), 0, zero_mem _, by simp⟩
      | add x x' _ _ hx hx' =>
        obtain ⟨u, hu, j, hj, hxj⟩ := hx
        obtain ⟨u', hu', j', hj', hxj'⟩ := hx'
        refine ⟨u * u', fun hm => (hPprime.mem_or_mem hm).elim hu hu', j * u' + j' * u,
          add_mem (J.mul_mem_right _ hj) (J.mul_mem_right _ hj'), ?_⟩
        push_cast
        linear_combination (↑u' : K) * hxj + (↑u : K) * hxj'
      | smul r x _ hx =>
        obtain ⟨u, hu, j, hj, hxj⟩ := hx
        obtain ⟨b, hb, v, hv, hvu, hrv⟩ := exists_mul_eq_of_specializes M h r.2
        refine ⟨u * ⟨v, hv⟩, fun hm => (hPprime.mem_or_mem hm).elim hu (hnotP _ hvu), ⟨b, hb⟩ * j,
          J.mul_mem_left _ hj, ?_⟩
        show (r : K) * x * ((u : K) * v) = b * (j : K)
        rw [← hrv, ← hxj]; ring
    have hJP : J ≤ P := by
      rw [Ideal.span_le]
      rintro _ hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ] at hx
      obtain ⟨l, rfl⟩ := hx
      rw [SetLike.mem_coe, hPmem]
      intro hu
      apply (hzmem l).2
      refine ⟨hzξ l, fun h0 => hu.2.1 (show a l = 0 by rw [← hzt l, h0, zero_mul]), ?_⟩
      have e : (z l)⁻¹ = t l * (a l)⁻¹ := by
        rw [← hzt l, mul_inv, mul_left_comm, mul_inv_cancel₀ (htu l).2.1, mul_one]
      rw [e]; exact ξ.mul_mem (hle (ht l)) hu.2.2
    have hmin : P ∈ J.minimalPrimes := by
      refine ⟨⟨hPprime, hJP⟩, fun Q hQ hQP => ?_⟩
      intro x hx
      have hxn : (x : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := ⟨hle x.2, (hPmem x).1 hx⟩
      rw [hz.1] at hxn
      obtain ⟨u, hu, j, hj, hxu⟩ := key _ hxn
      have hxuj : x * u = j := Subtype.ext (by simpa using hxu)
      have hmem : x * u ∈ Q := hxuj ▸ hQ.2 hj
      exact (hQ.1.mem_or_mem hmem).resolve_right (fun huQ => hu (hQP huQ))
    have hKr := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes J P hmin
    have hsp : Submodule.spanRank J ≤ (c : Cardinal) := by
      refine (Submodule.spanRank_span_le_card _).trans ?_
      rw [Finset.coe_sort_coe, Cardinal.mk_coe_finset]
      exact_mod_cast (Finset.card_image_le.trans (by simp))
    have hPh : P.height = S0.card := by
      rw [hPS]; exact _root_.Desingularization.NormalCrossings.CoordinateIdeals.height_span_image_eq_card hz1 hdim S0
    have hle' : (S0.card : ℕ∞) ≤ c := by
      rw [← hPh]; exact hKr.trans (Cardinal.toENat_le_natCast.2 hsp)
    exact le_antisymm (by exact_mod_cast hle') hcle
  let emb := S0.orderEmbOfFin hcard
  let b : Fin c ↪ Fin C.c := emb.toEmbedding.trans (finCongr h2C.symm).toEmbedding
  refine ⟨C, b, hC, ?_⟩
  have hyb : (fun l => C.y (b l)) = Subtype.val ∘ z1 ∘ emb := by
    funext l
    simp [b, hCy, Fin.cast_cast]
  rw [hyb, Set.range_comp, Set.range_comp, Finset.range_orderEmbOfFin,
    LogCharts.SncRegularity.spanIn_image_eq_image_span, ← hPS]
  ext f
  simp only [closureIdeal, Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe, hPmem,
    _root_.Desingularization.LogRegularModels.nonUnits]
  constructor
  · rintro ⟨hfR, hf⟩
    exact ⟨⟨f, hfR⟩, (hf hle).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2, fun _ => ⟨hle x.2, hx⟩⟩

end Desingularization.LogResolution.RegularSystemMonomials
