import Desingularization.WeakFactorization.SchemeModels.SchemeRealizationConditions
import Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.RatioAdjoin
import Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients.TransverseCutOfRegularQuotient
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
import Desingularization.SemistableReduction.LogChartAlgebra.HeightOneLocalization
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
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
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.SchemeModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.BirationalAlgebra IsLocalRing Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination

universe u

def RegularBlowupOfRegularCenter : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] (R T : Subalgebra k K) (C : Set K) (x : K),
    IsRegularLocalRing R → C ⊆ R → _root_.Desingularization.LogRegularModels.spanIn R C = C →
    (Ideal.span {y : R | (y : K) ∈ C}).IsPrime → IsRegularLocalRing (R ⧸ Ideal.span {y : R | (y : K) ∈ C}) →
    x ∈ C → x ≠ 0 → T ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / x) '' C)) → _root_.Desingularization.LogRegularModels.Dominates T R →
    IsRegularLocalRing T

namespace RegularBlowupDomination
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem not_isUnitAt_of_mem_maximalIdeal {R T : Subalgebra k K} [IsLocalRing R] (h : _root_.Desingularization.LogRegularModels.nonUnits R ⊆ _root_.Desingularization.LogRegularModels.nonUnits T) :
    ∀ r : R, r ∈ maximalIdeal R → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn T r := by
  intro r hr hunit
  have hmem : (r : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
    refine ⟨r.2, fun hU => ?_⟩
    obtain ⟨-, hne, hinv⟩ := hU
    refine (IsLocalRing.mem_maximalIdeal r).mp hr ?_
    refine isUnit_iff_exists_inv.mpr ⟨⟨(r : K)⁻¹, hinv⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hne]
  exact (h hmem).2 hunit

theorem isUnitAt_mul {T : Subalgebra k K} {u v : K} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn T u) (hv : _root_.Desingularization.LogRegularModels.IsUnitIn T v) : _root_.Desingularization.LogRegularModels.IsUnitIn T (u * v) := by
  obtain ⟨hu1, hu2, hu3⟩ := hu
  obtain ⟨hv1, hv2, hv3⟩ := hv
  refine ⟨T.mul_mem hu1 hv1, mul_ne_zero hu2 hv2, ?_⟩
  rw [mul_inv]
  exact T.mul_mem hu3 hv3
end RegularBlowupDomination

private theorem span_range_equivFin_eq {R : Type*} [CommRing R] (s : Finset R) :
    Ideal.span (Set.range (fun i : Fin s.card => ((s.equivFin.symm i : s) : R))) = Ideal.span (s : Set R) := by
  congr 1
  ext v
  simp only [Set.mem_range, Finset.mem_coe]
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  · intro hv
    exact ⟨s.equivFin ⟨v, hv⟩, by simp⟩

private theorem exists_fin_span_eq_maximalIdeal {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ}
    (hn : ringKrullDim R = n) : ∃ z : Fin n → R, Ideal.span (Set.range z) = maximalIdeal R := by
  have hfg : Submodule.FG (maximalIdeal R) := IsNoetherian.noetherian _
  obtain ⟨s, hs, hspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  have hsf : Submodule.spanFinrank (maximalIdeal R) = n := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
    rw [hn] at h
    exact_mod_cast h
  obtain rfl : s.card = n := hs.trans hsf
  refine ⟨fun i => ((s.equivFin.symm i : s) : R), ?_⟩
  rw [span_range_equivFin_eq]
  exact hspan

private theorem exists_regularSystem_adapted (n : ℕ) :
    ∀ {R : Type u} [CommRing R] [IsRegularLocalRing R] (P : Ideal R) [P.IsPrime],
      IsRegularLocalRing (R ⧸ P) → ringKrullDim R = n →
      ∃ c, c ≤ n ∧ ∃ z : Fin n → R, Ideal.span (Set.range z) = maximalIdeal R ∧
        P = Ideal.span (z '' {i | (i : ℕ) < c}) := by
  induction n with
  | zero =>
    intro R _ _ P _ hq hn
    by_cases hP : P = ⊥
    · obtain ⟨z, hz⟩ := exists_fin_span_eq_maximalIdeal hn
      exact ⟨0, le_rfl, z, hz, by simp [hP]⟩
    · exfalso
      obtain ⟨t, htP, ht2⟩ :=
        Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients.exists_mem_not_mem_maximalIdeal_sq P hP hq
      obtain ⟨z, hz⟩ := exists_fin_span_eq_maximalIdeal hn
      have hm : maximalIdeal R = ⊥ := by
        rw [← hz, Set.range_eq_empty, Ideal.span_empty]
      have htm : t ∈ maximalIdeal R :=
        IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) htP
      rw [hm, Ideal.mem_bot] at htm
      exact ht2 (htm ▸ Ideal.zero_mem _)
  | succ n ih =>
    intro R _ _ P _ hq hn
    by_cases hP : P = ⊥
    · obtain ⟨z, hz⟩ := exists_fin_span_eq_maximalIdeal hn
      exact ⟨0, Nat.zero_le _, z, hz, by simp [hP]⟩
    obtain ⟨t, htP, ht2⟩ :=
      Desingularization.LogResolution.RegularSystemMonomials.RegularQuotients.exists_mem_not_mem_maximalIdeal_sq P hP hq
    have htm : t ∈ maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›) htP
    haveI : IsRegularLocalRing (R ⧸ Ideal.span {t}) :=
      Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isRegularLocalRing_quotient_span_singleton htm ht2
    have hd := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.ringKrullDim_quotient_span_singleton_add_one htm ht2
    rw [hn, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {t})] at hd
    have hdim : ringKrullDim (R ⧸ Ideal.span {t}) = n := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ Ideal.span {t})]
      have h2 : Submodule.spanFinrank (maximalIdeal (R ⧸ Ideal.span {t})) + 1 = n + 1 := by exact_mod_cast hd
      have h3 : Submodule.spanFinrank (maximalIdeal (R ⧸ Ideal.span {t})) = n := by omega
      rw [h3]
    set I : Ideal R := Ideal.span {t} with hI
    let q := Ideal.Quotient.mk I
    have hq_surj : Function.Surjective q := Ideal.Quotient.mk_surjective
    have hker : RingHom.ker q = I := Ideal.mk_ker
    have hIP : I ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr htP
    haveI hP' : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective hq_surj (by rw [hker]; exact hIP)
    have hq' : IsRegularLocalRing ((R ⧸ I) ⧸ P.map q) := by
      haveI := hq
      exact IsRegularLocalRing.of_ringEquiv
        (((DoubleQuot.quotQuotEquivQuotSup I P).trans (Ideal.quotEquivOfEq (sup_eq_right.mpr hIP))).symm)
    obtain ⟨c, hc, z', hz'm, hz'P⟩ := ih (P.map q) hq' hdim
    choose w hw using fun i => hq_surj (z' i)
    have hcomap : ∀ J : Ideal R, (J.map q).comap q = J ⊔ I := fun J => by
      rw [Ideal.comap_map_of_surjective q hq_surj, ← RingHom.ker_eq_comap_bot, hker]
    have hmapimg : ∀ S : Set (Fin n), Ideal.span (z' '' S) = (Ideal.span (w '' S)).map q := fun S => by
      rw [Ideal.map_span, Set.image_image]
      simp only [hw]
    refine ⟨c + 1, Nat.succ_le_succ hc, Fin.cons t w, ?_, ?_⟩
    · have hr : Set.range z' = z' '' Set.univ := Set.image_univ.symm
      rw [Fin.range_cons, Ideal.span_insert,
        Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.maximalIdeal_eq_comap_quotient I,
        ← hz'm, hr, hmapimg, hcomap, Set.image_univ, sup_comm]
    · have himg : (Fin.cons t w : Fin (n + 1) → R) '' {i | (i : ℕ) < c + 1} = insert t (w '' {i | (i : ℕ) < c}) := by
        ext v
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_ofPred_eq, Fin.exists_fin_succ, Fin.cons_zero,
          Fin.cons_succ, Fin.val_zero, Fin.val_succ]
        constructor
        · rintro (⟨-, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact Or.inl ⟨by omega, rfl⟩
          · exact Or.inr ⟨i, by omega, rfl⟩
      have hPc : P = (P.map q).comap q := by rw [hcomap, sup_eq_left.mpr hIP]
      rw [himg, Ideal.span_insert, hPc, hz'P, hmapimg, hcomap, sup_comm]

private theorem exists_isUnitIn_of_sum {k K : Type u} [Field k] [Field K] [Algebra k K] {T : Subalgebra k K} (hT : IsLocalSubalgebra T) {ι : Type*} (s : Finset ι)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ T) (hs : _root_.Desingularization.LogRegularModels.IsUnitIn T (∑ i ∈ s, f i)) :
    ∃ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn T (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨-, h0, -⟩ := hs
    simp at h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hs
    have hsU := hs
    obtain ⟨hsT, hs0, hsinv⟩ := hs
    have hfa : f a ∈ T := hf a (Finset.mem_insert_self a s)
    have hq : f a * (f a + ∑ i ∈ s, f i)⁻¹ ∈ T := T.mul_mem hfa hsinv
    rcases hT _ hq with hu | hu
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      have h := RegularBlowupDomination.isUnitAt_mul hu hsU
      rwa [mul_assoc, inv_mul_cancel₀ hs0, mul_one] at h
    · have h := RegularBlowupDomination.isUnitAt_mul hu hsU
      have e : (1 - f a * (f a + ∑ i ∈ s, f i)⁻¹) * (f a + ∑ i ∈ s, f i) = ∑ i ∈ s, f i := by
        rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
        ring
      rw [e] at h
      obtain ⟨i, hi, hui⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) h
      exact ⟨i, Finset.mem_insert_of_mem hi, hui⟩

theorem regular_of_blowup_regular_center : RegularBlowupOfRegularCenter.{u} := by
  intro k K _ _ _ R T C x hR hCR hspan hprime hreg hx hx0 hT hdom
  classical
  haveI := hR
  haveI := hprime
  have hB := subalgebraSpectrumProperties k
  set P : Ideal R := Ideal.span {y : R | (y : K) ∈ C} with hPdef
  have hmemC : ∀ v : K, v ∈ C ↔ v ∈ Submodule.span R C := fun v => by
    rw [← SetLike.mem_coe]
    change v ∈ C ↔ v ∈ _root_.Desingularization.LogRegularModels.spanIn R C
    rw [hspan]
  have hmemP : ∀ r : R, r ∈ P ↔ (r : K) ∈ C := by
    intro r
    constructor
    · intro hr
      induction hr using Submodule.span_induction with
      | mem y hy => exact hy
      | zero => exact (hmemC 0).mpr (Submodule.zero_mem _)
      | add a b _ _ ha hb =>
        rw [hmemC] at ha hb ⊢
        rw [Subalgebra.coe_add]
        exact Submodule.add_mem _ ha hb
      | smul a b _ hb =>
        rw [hmemC] at hb ⊢
        have h := Submodule.smul_mem _ a hb
        rw [smul_eq_mul, Subalgebra.coe_mul]
        exact h
    · intro hr
      exact Ideal.subset_span hr
  obtain ⟨c, hc, z, hzm, hzP⟩ := exists_regularSystem_adapted (Submodule.spanFinrank (maximalIdeal R)) P hreg
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  let y : Fin c → R := fun j => z (Fin.castLE hc j)
  have himg : ∀ U : Set (Fin c), y '' U = z '' (Fin.castLE hc '' U) := fun U => (Set.image_image _ _ _).symm
  have hrange : z '' {i | (i : ℕ) < c} = Set.range y := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨Fin.castLE hc j, j.2, rfl⟩
  have hPy : P = Ideal.span (Set.range y) := hzP.trans (by rw [hrange])
  have hquot : ∀ U : Finset (Fin c), IsRegularLocalRing (R ⧸ Ideal.span (y '' (U : Set (Fin c)))) := by
    intro U
    have h := isRegularLocalRing_quotient_span_regularSystem z hzm
      (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm (U.map (Fin.castLEEmb hc))
    rw [Finset.coe_map] at h
    rw [himg]
    exact h
  have hRT : R ≤ T := hdom.1
  have hAT : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / x) '' C) ≤ T := ((hB.spec_iff).mp hT).2.1
  have hTloc : IsLocalSubalgebra T := ((hB.spec_iff).mp hT).1
  have hdivT : ∀ v ∈ C, v / x ∈ T := fun v hv => hAT (Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩))
  have hyC : ∀ i, ((y i : R) : K) ∈ C := fun i => (hmemP _).mp (hPy ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hcomb : ∀ v ∈ C, ∃ e : Fin c → R, v = ∑ i, (e i : K) * ((y i : R) : K) := by
    intro v hv
    have hvP : (⟨v, hCR hv⟩ : R) ∈ P := (hmemP _).mpr hv
    rw [hPy] at hvP
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hvP
    refine ⟨e, ?_⟩
    have h := congrArg (fun r : R => (r : K)) he
    simp only [smul_eq_mul] at h
    rw [← h]
    push_cast
    rfl
  obtain ⟨coef, hcoef⟩ := hcomb x hx
  have hsum : ∑ i, (coef i : K) * (((y i : R) : K) / x) = 1 := by
    calc ∑ i, (coef i : K) * (((y i : R) : K) / x) = (∑ i, (coef i : K) * ((y i : R) : K)) / x := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
      _ = 1 := by rw [← hcoef, div_self hx0]
  obtain ⟨i0, -, hi0⟩ := exists_isUnitIn_of_sum hTloc Finset.univ
    (fun i => (coef i : K) * (((y i : R) : K) / x))
    (fun i _ => T.mul_mem (hRT (coef i).2) (hdivT _ (hyC i)))
    (by rw [hsum]; exact ⟨T.one_mem, one_ne_zero, by rw [inv_one]; exact T.one_mem⟩)
  set a : R := y i0 with ha
  have hax : _root_.Desingularization.LogRegularModels.IsUnitIn T ((a : K) / x) := by
    obtain ⟨-, h2, h3⟩ := hi0
    have hc0 : (coef i0 : K) ≠ 0 := left_ne_zero_of_mul h2
    refine ⟨hdivT _ (hyC i0), right_ne_zero_of_mul h2, ?_⟩
    have e : ((a : K) / x)⁻¹ = (coef i0 : K) * ((coef i0 : K) * ((a : K) / x))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
    rw [e]
    exact T.mul_mem (hRT (coef i0).2) h3
  have ha0 : (a : K) ≠ 0 := (div_ne_zero_iff.mp hax.2.1).1
  have hxa : x / (a : K) ∈ T := by
    have h := hax.2.2
    rwa [inv_div] at h
  have hxaU : _root_.Desingularization.LogRegularModels.IsUnitIn T (x / (a : K)) :=
    ⟨hxa, div_ne_zero hx0 ha0, by rw [inv_div]; exact hax.1⟩
  set A' : Subalgebra k K := Algebra.adjoin k ((R : Set K) ∪ Set.range (fun t => ((y t : R) : K) / (a : K))) with hA'
  have hdivA' : ∀ v ∈ C, v / (a : K) ∈ A' := by
    intro v hv
    obtain ⟨e, he⟩ := hcomb v hv
    rw [he, Finset.sum_div]
    refine A'.sum_mem fun i _ => ?_
    rw [mul_div_assoc]
    exact A'.mul_mem (Algebra.subset_adjoin (Or.inl (e i).2)) (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  have hA'T : A' ≤ T := by
    rw [hA', Algebra.adjoin_le_iff]
    rintro v (hv | ⟨t, rfl⟩)
    · exact hRT hv
    · dsimp only
      have e : ((y t : R) : K) / (a : K) = (((y t : R) : K) / x) * (x / (a : K)) := by
        field_simp
      rw [e]
      exact T.mul_mem (hdivT _ (hyC t)) hxa
  have hone : _root_.Desingularization.LogRegularModels.IsUnitIn T 1 :=
    ⟨T.one_mem, one_ne_zero, by rw [inv_one]; exact T.one_mem⟩
  let L : Subalgebra k K :=
    { carrier := {w | ∃ p ∈ A', ∃ q ∈ A', _root_.Desingularization.LogRegularModels.IsUnitIn T q ∧ w = p / q}
      mul_mem' := by
        rintro _ _ ⟨p, hp, q, hq, hqU, rfl⟩ ⟨p', hp', q', hq', hq'U, rfl⟩
        exact ⟨p * p', A'.mul_mem hp hp', q * q', A'.mul_mem hq hq',
          RegularBlowupDomination.isUnitAt_mul hqU hq'U, by rw [div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨p, hp, q, hq, hqU, rfl⟩ ⟨p', hp', q', hq', hq'U, rfl⟩
        exact ⟨p * q' + q * p', A'.add_mem (A'.mul_mem hp hq') (A'.mul_mem hq hp'), q * q',
          A'.mul_mem hq hq', RegularBlowupDomination.isUnitAt_mul hqU hq'U,
          by rw [div_add_div _ _ hqU.2.1 hq'U.2.1]⟩
      algebraMap_mem' := fun r => ⟨algebraMap k K r, A'.algebraMap_mem r, 1, A'.one_mem, hone, (div_one _).symm⟩ }
  have hAL : Algebra.adjoin k ((R : Set K) ∪ (fun f => f / x) '' C) ≤ L := by
    rw [Algebra.adjoin_le_iff]
    rintro v (hv | ⟨w, hw, rfl⟩)
    · exact ⟨v, Algebra.subset_adjoin (Or.inl hv), 1, A'.one_mem, hone, (div_one v).symm⟩
    · refine ⟨w / a, hdivA' w hw, x / a, hdivA' x hx, hxaU, ?_⟩
      field_simp
  have hTA' : T ∈ _root_.Desingularization.LogRegularModels.spec A' := by
    refine (hB.spec_iff).mpr ⟨hTloc, hA'T, ?_⟩
    intro w hw
    obtain ⟨a2, ha2, b2, hb2, hb2U, rfl⟩ := ((hB.spec_iff).mp hT).2.2 w hw
    obtain ⟨p1, hp1, q1, hq1, hq1U, e1⟩ := hAL ha2
    obtain ⟨p2, hp2, q2, hq2, hq2U, e2⟩ := hAL hb2
    refine ⟨p1 * q2, A'.mul_mem hp1 hq2, q1 * p2, A'.mul_mem hq1 hp2, ?_, ?_⟩
    · have hp2eq : p2 = b2 * q2 := by rw [e2, div_mul_cancel₀ _ hq2U.2.1]
      rw [hp2eq]
      exact RegularBlowupDomination.isUnitAt_mul hq1U (RegularBlowupDomination.isUnitAt_mul hb2U hq2U)
    · rw [e1, e2, div_div_div_eq]
  refine isRegularLocalRing_of_mem_spec_adjoin_ratios c R a y T ha0 ?_
    (RegularBlowupDomination.not_isUnitAt_of_mem_maximalIdeal hdom.2) hTA'
  intro U
  have h := hquot (insert i0 U)
  rw [Finset.coe_insert, Set.image_insert_eq] at h
  exact h

theorem blowup_eq_normalizedBlowup : BlowupEqNormalizedBlowup.{u} := by
  intro k _ _ K _ _ X C hX hXreg hC _
  classical
  have hB := subalgebraSpectrumProperties k
  
  have key : ∀ R ∈ X, ∀ j ∈ C R, j ≠ 0 → ∀ T : Subalgebra k K,
      T ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R)) →
      _root_.Desingularization.LogRegularModels.Dominates T R →
      _root_.Desingularization.LogRegularModels.normalization
        (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R)) ≤ T := by
    intro R hR j hj hj0 T hT hdom
    set A := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R) with hA
    haveI hRreg : IsRegularLocalRing R := hXreg R hR
    have hAT : A ≤ T := ((hB.spec_iff).mp hT).2.1
    have hRT : R ≤ T := hdom.1
    
    obtain ⟨⟨s, -, -, hsch, hXs⟩, -⟩ := hX
    have hRs : R ∈ ⋃ A₀ ∈ s, _root_.Desingularization.LogRegularModels.spec A₀ := hXs ▸ hR
    simp only [Set.mem_iUnion] at hRs
    obtain ⟨A₀, hA₀s, hRA₀⟩ := hRs
    obtain ⟨-, hfrac, -⟩ := hsch A₀ hA₀s
    have hA₀R : A₀ ≤ R := ((hB.spec_iff).mp hRA₀).2.1
    have hsub : _root_.Desingularization.LogRegularModels.spec A₀ ⊆ X := by
      rw [hXs]
      exact Set.subset_biUnion_of_mem hA₀s
    
    have hspan : _root_.Desingularization.LogRegularModels.spanIn R (C R) = C R := by
      obtain ⟨S, -, -, -, hS⟩ := hC.1 A₀ (hsch A₀ hA₀s) hsub
      rw [hS R hRA₀]
      simp only [_root_.Desingularization.LogRegularModels.spanIn, Submodule.span_span]
    obtain ⟨hCR, hcase⟩ := hC.2 R hR
    
    have hTreg : IsRegularLocalRing T := by
      rcases hcase with h1 | ⟨hprime, hq⟩
      · have hdivT : ∀ v ∈ C R, v / j ∈ T := fun v hv => hAT (Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩))
        have hjR : j ∈ R := hCR hj
        have hjU : IsUnit (⟨j, hjR⟩ : R) := by
          by_contra hnu
          have hm : (⟨j, hjR⟩ : R) ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
          refine RegularBlowupDomination.not_isUnitAt_of_mem_maximalIdeal hdom.2 _ hm ⟨hRT hjR, hj0, ?_⟩
          have h := hdivT 1 h1
          rwa [one_div] at h
        obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hjU
        have hjinv : j⁻¹ ∈ R := by
          have e : (u : K) = j⁻¹ := by
            have h := congrArg (fun r : R => (r : K)) hu
            simp only [Subalgebra.coe_mul, OneMemClass.coe_one] at h
            exact eq_inv_of_mul_eq_one_right h
          rw [← e]
          exact u.2
        have hAR : A ≤ R := by
          rw [hA, Algebra.adjoin_le_iff]
          rintro v (hv | ⟨w, hw, rfl⟩)
          · exact hv
          · dsimp only
            rw [div_eq_mul_inv]
            exact R.mul_mem (hCR hw) hjinv
        have hTR : T ∈ _root_.Desingularization.LogRegularModels.spec R := hB.mid hT hAR hRT
        have hTeq : T = R := eq_of_mem_spec_of_dominates_maximal R T hTR
          (RegularBlowupDomination.not_isUnitAt_of_mem_maximalIdeal hdom.2)
        rw [hTeq]
        exact hRreg
      · exact regular_of_blowup_regular_center R T (C R) j hRreg hCR hspan hprime hq hj hj0 hT hdom
    haveI := hTreg
    haveI : IsIntegrallyClosed T :=
      Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing T
    haveI : IsFractionRing T K := IsFractionRing.of_field T K fun w => by
      obtain ⟨p, hp, q, hq, -, rfl⟩ := hfrac w
      exact ⟨⟨p, hRT (hA₀R hp)⟩, ⟨q, hRT (hA₀R hq)⟩, rfl⟩
    rw [_root_.Desingularization.LogRegularModels.normalization, Algebra.adjoin_le_iff]
    intro w hw
    have hwT : IsIntegral T w :=
      Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.isIntegral_of_le hAT hw
    obtain ⟨v, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := T) (K := K)).mp hwT
    exact v.2
  ext R'
  constructor
  · rintro ⟨R, hR, j, hj, hj0, hR'A, hdom⟩
    refine ⟨R, hR, j, hj, hj0, _, rfl, ?_, hdom⟩
    exact hB.mid hR'A
      (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _)
      (key R hR j hj hj0 R' hR'A hdom)
  · rintro ⟨R, hR, j, hj, hj0, N, rfl, hR'N, hdom⟩
    set A := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' C R) with hA
    have hAN : A ≤ _root_.Desingularization.LogRegularModels.normalization A :=
      Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _
    have hR'loc : IsLocalSubalgebra R' := ((hB.spec_iff).mp hR'N).1
    have hNR' : _root_.Desingularization.LogRegularModels.normalization A ≤ R' := ((hB.spec_iff).mp hR'N).2.1
    obtain ⟨R'', ⟨hR''A, hdom''⟩, -⟩ := hB.centre hR'loc (hAN.trans hNR')
    have hRA : R ≤ A := fun v hv => Algebra.subset_adjoin (Or.inl hv)
    have hdomR : _root_.Desingularization.LogRegularModels.Dominates R'' R := by
      refine ⟨hRA.trans ((hB.spec_iff).mp hR''A).2.1, ?_⟩
      rintro f ⟨hfR, hfnu⟩
      refine ⟨hRA.trans ((hB.spec_iff).mp hR''A).2.1 hfR, fun hfU => ?_⟩
      obtain ⟨hf1, hf2, hf3⟩ := hfU
      exact (hdom.2 ⟨hfR, hfnu⟩).2 ⟨hdom''.1 hf1, hf2, hdom''.1 hf3⟩
    have hNR'' := key R hR j hj hj0 R'' hR''A hdomR
    have hR''N : R'' ∈ _root_.Desingularization.LogRegularModels.spec (_root_.Desingularization.LogRegularModels.normalization A) :=
      hB.mid hR''A hAN hNR''
    obtain ⟨R₀, -, huniq⟩ := hB.centre hR'loc hNR'
    have e1 : R' = R₀ := huniq R' ⟨hR'N, le_rfl, subset_rfl⟩
    have e2 : R'' = R₀ := huniq R'' ⟨hR''N, hdom''⟩
    refine ⟨R, hR, j, hj, hj0, ?_, hdom⟩
    rw [e1, ← e2]
    exact hR''A

end Desingularization.WeakFactorization.SchemeModels
