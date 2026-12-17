import Foliation.Algebra.WeakIzumi
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Compat.Algebra.DimensionFormula
import Foliation.Compat.Algebra.DimensionFormulaAtPoint

set_option linter.style.haveILetI false

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels IsLocalRing WithZero

universe u

noncomputable def withTopToMultiplicative (a : WithTop ℤ) : ℤᵐ⁰ := if h : a = ⊤ then 0 else exp (-(a.untop h))

@[simp] theorem withTopToMultiplicative_top : withTopToMultiplicative ⊤ = 0 := by simp [withTopToMultiplicative]
@[simp] theorem withTopToMultiplicative_coe (n : ℤ) : withTopToMultiplicative (n : WithTop ℤ) = exp (-n) := by simp [withTopToMultiplicative]

theorem withTopToMultiplicative_add (a b : WithTop ℤ) : withTopToMultiplicative (a + b) = withTopToMultiplicative a * withTopToMultiplicative b := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe b => rw [← WithTop.coe_add, withTopToMultiplicative_coe, withTopToMultiplicative_coe, withTopToMultiplicative_coe, neg_add, exp_add]

theorem withTopToMultiplicative_anti {a b : WithTop ℤ} (h : a ≤ b) : withTopToMultiplicative b ≤ withTopToMultiplicative a := by
  induction b using WithTop.recTopCoe with
  | top => simp
  | coe b =>
    induction a using WithTop.recTopCoe with
    | top => exact absurd h (by simp)
    | coe a =>
      rw [withTopToMultiplicative_coe, withTopToMultiplicative_coe, exp_le_exp, neg_le_neg_iff]; exact_mod_cast h

theorem withTopToMultiplicative_le_one_iff (a : WithTop ℤ) : withTopToMultiplicative a ≤ 1 ↔ 0 ≤ a := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [withTopToMultiplicative_coe, ← exp_zero, exp_le_exp, neg_le, neg_zero]; exact_mod_cast Iff.rfl

theorem withTopToMultiplicative_lt_one_iff (a : WithTop ℤ) : withTopToMultiplicative a < 1 ↔ 0 < a := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [withTopToMultiplicative_coe, ← exp_zero, exp_lt_exp, neg_lt, neg_zero]; exact_mod_cast Iff.rfl

noncomputable def addValuationToValuation {L : Type*} [Field L] (μ : AddValuation L (WithTop ℤ)) : Valuation L ℤᵐ⁰ where
  toFun x := withTopToMultiplicative (μ x)
  map_zero' := by simp
  map_one' := by
    rw [AddValuation.map_one]; show withTopToMultiplicative ((0 : ℤ) : WithTop ℤ) = 1; rw [withTopToMultiplicative_coe, neg_zero, exp_zero]
  map_mul' x y := by simp only [AddValuation.map_mul, withTopToMultiplicative_add]
  map_add_le_max' x y := by
    refine le_trans (withTopToMultiplicative_anti (AddValuation.map_add μ x y)) ?_
    rcases le_total (μ x) (μ y) with h | h
    · rw [min_eq_left h]; exact le_max_left _ _
    · rw [min_eq_right h]; exact le_max_right _ _

theorem addValuationToValuation_apply {L : Type*} [Field L] (μ : AddValuation L (WithTop ℤ)) (x : L) : addValuationToValuation μ x = withTopToMultiplicative (μ x) := rfl

section dims
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem trdeg_finite_of_fg_fractionField (A : Subalgebra k L) (hfrac : ∀ x : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hfg : A.FG) :
    ∃ n : ℕ, Algebra.trdeg k L = n := by
  obtain ⟨t, ht⟩ := hfg
  subst ht
  haveI : IsFractionRing (Algebra.adjoin k (t : Set L)) L := Localizations.isFractionRing_of_spansFractionField hfrac
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (t : Set L)) L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors (Algebra.adjoin k (t : Set L)))
  have h := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (t : Set L)
  have hlt : Algebra.trdeg k L < Cardinal.aleph0 :=
    lt_of_le_of_lt h (Cardinal.lt_aleph0_of_finite _)
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 hlt
  exact ⟨n, hn⟩

variable [Desingularization.PerfectBaseField k]

theorem ringKrullDim_add_trdeg_residueField (S : Subalgebra k L) [IsLocalRing S] [Algebra.EssFiniteType k S] [IsFractionRing S L] (n : ℕ)
    (hn : Algebra.trdeg k L = n) :
    ∃ h d : ℕ, ringKrullDim S = h ∧ Algebra.trdeg k (ResidueField S) = d ∧ h + d = n := by
  obtain ⟨s, hs⟩ := Algebra.EssFiniteType.cond (R := k) (S := S)
  set A0 := Algebra.adjoin k (s : Set S) with hA0
  let p : Ideal A0 := (maximalIdeal S).comap (algebraMap A0 S)
  have hp : p.IsPrime := Ideal.IsPrime.comap _
  have hM : (IsUnit.submonoid S).comap (algebraMap A0 S) = p.primeCompl := by
    ext a
    simp [p, Ideal.primeCompl, IsUnit.mem_submonoid_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hloc : IsLocalization.AtPrime S p := by
    unfold IsLocalization.AtPrime; rw [← hM]; exact hs
  have hinjS : Function.Injective (algebraMap S L) := IsFractionRing.injective S L
  haveI : FaithfulSMul A0 L := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    intro a b hab
    rw [IsScalarTower.algebraMap_apply A0 S L, IsScalarTower.algebraMap_apply A0 S L] at hab
    exact Subtype.ext (hinjS hab))
  haveI : IsFractionRing A0 L := IsFractionRing.of_field A0 L (fun z => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) z
    obtain ⟨⟨x1, x2⟩, hx⟩ := IsLocalization.surj ((IsUnit.submonoid S).comap (algebraMap A0 S)) a
    obtain ⟨⟨y1, y2⟩, hy⟩ := IsLocalization.surj ((IsUnit.submonoid S).comap (algebraMap A0 S)) b
    refine ⟨x1 * (y2 : A0), y1 * (x2 : A0), ?_⟩
    have hb0 : algebraMap S L b ≠ 0 := by
      intro h0; apply nonZeroDivisors.ne_zero hb; exact hinjS (by rw [h0, map_zero])
    have hu : ∀ w : (IsUnit.submonoid S).comap (algebraMap A0 S), algebraMap A0 L (w : A0) ≠ 0 := by
      intro w h0
      have hw : IsUnit (algebraMap A0 S (w : A0)) := w.2
      have : algebraMap S L (algebraMap A0 S (w : A0)) ≠ 0 := (hw.map (algebraMap S L)).ne_zero
      rw [← IsScalarTower.algebraMap_apply] at this
      exact this h0
    have hx' : algebraMap S L a * algebraMap A0 L (x2 : A0) = algebraMap A0 L x1 := by
      have := congrArg (algebraMap S L) hx
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this; exact this
    have hy' : algebraMap S L b * algebraMap A0 L (y2 : A0) = algebraMap A0 L y1 := by
      have := congrArg (algebraMap S L) hy
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this; exact this
    have h1 := hu x2
    have h2 := hu y2
    rw [map_mul, map_mul, ← hx', ← hy']
    field_simp)
  haveI : IsScalarTower k A0 L := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply A0 S L, IsScalarTower.algebraMap_apply k S L]; rfl)
  have htr : Algebra.trdeg k (FractionRing A0) = n := by
    rw [((FractionRing.algEquiv A0 L).restrictScalars k).trdeg_eq, hn]
  haveI : Algebra.FiniteType k A0 := (Subalgebra.fg_iff_finiteType A0).1 (Subalgebra.fg_adjoin_finset s)
  obtain ⟨h, d, hh, hd, hs⟩ := LogCharts.dimensionFormula k A0 n htr p hp
  refine ⟨h, d, ?_, ?_, hs⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height p S, hh]; rfl
  · rw [← hd]
    let e1 : S ≃ₐ[k] Localization.AtPrime p :=
      (IsLocalization.algEquiv p.primeCompl S (Localization.AtPrime p)).restrictScalars k
    let e2 := IsLocalRing.ResidueField.mapAlgEquiv e1
    let e3 : FractionRing (A0 ⧸ p) ≃ₐ[k] p.ResidueField :=
      (FractionRing.algEquiv (A0 ⧸ p) p.ResidueField).restrictScalars k
    rw [e2.trdeg_eq, ← e3.trdeg_eq]

theorem trdeg_residueField_of_height_one (A : Subalgebra k L) (hfrac : ∀ x : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hfg : A.FG)
    (P : Ideal A) [hP : P.IsPrime] (hP1 : P.height = 1) [IsLocalRing (localizationAt A P)] (n : ℕ)
    (hn : Algebra.trdeg k L = n) :
    ∃ d : ℕ, Algebra.trdeg k (ResidueField (localizationAt A P)) = d ∧ 1 + d = n := by
  haveI : IsFractionRing A L := Localizations.isFractionRing_of_spansFractionField hfrac
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  obtain ⟨h, d, hh, hd, hs⟩ := LogCharts.dimensionFormula k A n
    (by rw [LogCharts.TrdegResidueField.trdeg_fractionRing_eq A, hn]) P hP
  have hl := Localizations.isLocalizationAtPrime_localizationAt hP (le_localizationAt A P)
  refine ⟨d, ?_, ?_⟩
  · rw [LogCharts.TrdegResidueField.trdeg_residueField_eq_trdeg_fractionRing_quotient A (localizationAt A P) (le_localizationAt A P) P hl, hd]
  · rw [hP1] at hh
    have : h = 1 := by exact_mod_cast hh.symm
    omega

end dims

end Foliation.Curves.GlobalStep
