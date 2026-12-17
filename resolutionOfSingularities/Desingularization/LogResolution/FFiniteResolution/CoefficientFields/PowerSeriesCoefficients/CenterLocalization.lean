import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.PPowerSpanLocalized
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedCaseAbsoluteCoordinates
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeAdjoinTranscendental
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinSeparableRootInvariant
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisComponents
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.FormallySmoothOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDifferentialDeterminant
import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularityCriterionOfFormallySmooth
import Desingularization.LogResolution.FFiniteResolution.PBasis.LiftModPow
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.AbhyankarInequality.ValuationCompletionEmbedding
import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
universe u

section

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

variable (p : ℕ) [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def adjoinSubalgebra {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) : Subalgebra κ Ω :=
  (C.S.map l.val) ⊔ Algebra.adjoin κ {U}

noncomputable def centerLocalization {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) : Subring Ω :=
  Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w (adjoinSubalgebra p w C U))

noncomputable def consCoords {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (U : Ω) :
    Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c + C.s + 1) → Ω :=
  Fin.cons U (C.absoluteCoords p w)

theorem refinedCenterRing_eq_centerLocalization {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ)
    (Sp : CoordinateChart p w σ.κ σ.l) : refinedCenterRing p σ Sp = centerLocalization p w Sp σ.U := rfl

theorem stateRing_eq_centerLocalization {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω} (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) :
    σ.centerSubring = centerLocalization p w σ.ch σ.U := rfl

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

end
section

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {U : Ω}

private noncomputable def integerSubalgebra : Subalgebra κ Ω :=
  { w.integer with
    algebraMap_mem' := fun c => by
      obtain ⟨-, -, -, hle, -⟩ := C.regm
      have h := hle ⟨algebraMap κ l c, C.S.algebraMap_mem c⟩
      exact (Valuation.mem_integer_iff _ _).2 h }

private lemma mem_valuationSubring_iff {x : Ω} : x ∈ integerSubalgebra C ↔ w x ≤ 1 := Valuation.mem_integer_iff _ _

theorem valuation_le_one_of_mem_adjoinSubalgebra (hU : w U ≤ 1) : ∀ x ∈ adjoinSubalgebra p w C U, w x ≤ 1 := by
  have h1 : C.S.map l.val ≤ integerSubalgebra C := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    obtain ⟨-, -, -, hle, -⟩ := C.regm
    exact (mem_valuationSubring_iff C).2 (hle ⟨y, hy⟩)
  have h2 : Algebra.adjoin κ {U} ≤ integerSubalgebra C :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 ((mem_valuationSubring_iff C).2 hU))
  intro x hx
  exact (mem_valuationSubring_iff C).1 (sup_le h1 h2 hx)

private def centerSubring : Subring Ω where
  carrier := Desingularization.LogResolution.LocalMonomialization.centerLocalization w (adjoinSubalgebra p w C U)
  zero_mem' := ⟨0, zero_mem _, 1, one_mem _, map_one w, by simp⟩
  one_mem' := ⟨1, one_mem _, 1, one_mem _, map_one w, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    have h0 : h ≠ 0 := fun e => by simp [e] at hw
    have h0' : h' ≠ 0 := fun e => by simp [e] at hw'
    refine ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by rw [map_mul, hw, hw', one_mul], ?_⟩
    rw [div_add_div _ _ h0 h0']
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, hw, rfl⟩ ⟨g', hg', h', hh', hw', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by rw [map_mul, hw, hw', one_mul],
      div_mul_div_comm _ _ _ _⟩
  neg_mem' := by
    rintro _ ⟨g, hg, h, hh, hw, rfl⟩
    exact ⟨-g, neg_mem hg, h, hh, hw, (neg_div _ _).symm⟩

theorem mem_centerLocalization_iff (_hU : w U ≤ 1) (f : Ω) :
    f ∈ centerLocalization p w C U ↔ ∃ g ∈ adjoinSubalgebra p w C U, ∃ h ∈ adjoinSubalgebra p w C U, w h = 1 ∧ f = g / h := by
  constructor
  · intro hf
    exact (Subring.closure_le (t := centerSubring C)).2 (fun _ hx => hx) hf
  · intro hf
    exact Subring.subset_closure hf

theorem valuation_le_one_of_mem_centerLocalization (hU : w U ≤ 1) (f : centerLocalization p w C U) : w (f : Ω) ≤ 1 := by
  obtain ⟨g, hg, h, hh, hw, he⟩ := (mem_centerLocalization_iff C hU f).1 f.2
  rw [he, map_div₀, hw, div_one]
  exact valuation_le_one_of_mem_adjoinSubalgebra C hU g hg

theorem centerLocalization_isUnit_iff (hU : w U ≤ 1) (f : centerLocalization p w C U) : IsUnit f ↔ w (f : Ω) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : centerLocalization p w C U) : Ω) * ((u⁻¹ : (centerLocalization p w C U)ˣ) : centerLocalization p w C U) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv]; rfl
    have h2 := congrArg w h1
    rw [map_mul, map_one] at h2
    have ha := valuation_le_one_of_mem_centerLocalization C hU u
    have hb := valuation_le_one_of_mem_centerLocalization C hU ((u⁻¹ : (centerLocalization p w C U)ˣ) : centerLocalization p w C U)
    by_contra hne
    have hlt : w ((u : centerLocalization p w C U) : Ω) < 1 := lt_of_le_of_ne ha hne
    have := mul_lt_one_of_nonneg_of_lt_one_left zero_le' hlt hb
    rw [h2] at this
    exact lt_irrefl _ this
  · intro hw1
    obtain ⟨g, hg, h, hh, hw, he⟩ := (mem_centerLocalization_iff C hU f).1 f.2
    have hf0 : (f : Ω) ≠ 0 := fun e => by rw [e, map_zero] at hw1; exact zero_ne_one hw1
    have hh0 : h ≠ 0 := fun e => by simp [e] at hw
    have hgw : w g = 1 := by
      have : g = (f : Ω) * h := by rw [he]; field_simp
      rw [this, map_mul, hw1, hw, one_mul]
    have hinv : (f : Ω)⁻¹ ∈ centerLocalization p w C U :=
      (mem_centerLocalization_iff C hU _).2 ⟨h, hh, g, hg, hgw, by rw [he, inv_div]⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show (f : Ω) * (f : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ hf0

theorem centerLocalization_isLocalRing (hU : w U ≤ 1) : IsLocalRing (centerLocalization p w C U) := by
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, centerLocalization_isUnit_iff C hU] at ha hb ⊢
  have ha' : w (a : Ω) < 1 := lt_of_le_of_ne (valuation_le_one_of_mem_centerLocalization C hU a) ha
  have hb' : w (b : Ω) < 1 := lt_of_le_of_ne (valuation_le_one_of_mem_centerLocalization C hU b) hb
  have : w ((a + b : centerLocalization p w C U) : Ω) < 1 := by
    rw [Subring.coe_add]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha' hb')
  exact ne_of_lt this

theorem centerLocalization_mem_maximalIdeal_iff (hU : w U ≤ 1) (f : centerLocalization p w C U) :
    w (f : Ω) ≤ 1 ∧ (f ∈ @IsLocalRing.maximalIdeal _ _ (centerLocalization_isLocalRing C hU) ↔ w (f : Ω) < 1) := by
  refine ⟨valuation_le_one_of_mem_centerLocalization C hU f, ?_⟩
  rw [@IsLocalRing.mem_maximalIdeal _ _ (centerLocalization_isLocalRing C hU), mem_nonunits_iff, centerLocalization_isUnit_iff C hU]
  exact ⟨fun h => lt_of_le_of_ne (valuation_le_one_of_mem_centerLocalization C hU f) h, fun h => ne_of_lt h⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

end
section

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {U : Ω}

private noncomputable def polynomialEvalRingHom (C : CoordinateChart p w κ l) (U : Ω) : Polynomial C.S →+* Ω :=
  Polynomial.eval₂RingHom ((algebraMap l Ω).comp (algebraMap C.S l)) U

private lemma evalRange_subset_adjoinSubalgebra (U : Ω) : ((polynomialEvalRingHom C U).range : Set Ω) ⊆ (adjoinSubalgebra p w C U : Set Ω) := by
  rintro _ ⟨P, rfl⟩
  simp only [polynomialEvalRingHom, Polynomial.coe_eval₂RingHom]
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
  · refine (le_sup_left : C.S.map l.val ≤ adjoinSubalgebra p w C U) ?_
    exact Subalgebra.mem_map.2 ⟨_, (P.coeff i).2, rfl⟩
  · exact (le_sup_right : Algebra.adjoin κ {U} ≤ adjoinSubalgebra p w C U) (Algebra.subset_adjoin rfl)

private lemma adjoinSubalgebra_subset_range (U : Ω) : (adjoinSubalgebra p w C U : Set Ω) ⊆ ((polynomialEvalRingHom C U).range : Set Ω) := by
  let T : Subalgebra κ Ω :=
    { (polynomialEvalRingHom C U).range with
      algebraMap_mem' := fun c => ⟨Polynomial.C (algebraMap κ C.S c), by
        simp [polynomialEvalRingHom]⟩ }
  have h1 : C.S.map l.val ≤ T := by
    rintro _ hx
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
    exact ⟨Polynomial.C ⟨y, hy⟩, by simp [polynomialEvalRingHom]⟩
  have h2 : Algebra.adjoin κ {U} ≤ T := by
    rw [Algebra.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, by simp [polynomialEvalRingHom]⟩
  exact sup_le h1 h2

theorem centerLocalization_isNoetherianRing
    (hR : ∀ f, f ∈ centerLocalization p w C U ↔ ∃ g ∈ adjoinSubalgebra p w C U, ∃ h ∈ adjoinSubalgebra p w C U, w h = 1 ∧ f = g / h) :
    IsNoetherianRing (centerLocalization p w C U) := by
  classical
  obtain ⟨hreg, -⟩ := C.regm
  have := hreg
  set A := (polynomialEvalRingHom C U).range
  have hAR : A ≤ centerLocalization p w C U := fun x hx =>
    (hR x).2 ⟨x, evalRange_subset_adjoinSubalgebra C U hx, 1, one_mem _, by simp, by simp⟩
  let _ : Algebra A (centerLocalization p w C U) := (Subring.inclusion hAR).toAlgebra
  have halg : ∀ a : A, ((algebraMap A (centerLocalization p w C U) a : centerLocalization p w C U) : Ω) = (a : Ω) := fun _ => rfl
  let M : Submonoid A :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, Subring.coe_mul, map_mul] at *; rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M (centerLocalization p w C U) :=
    { map_units := fun ⟨h, hh⟩ => by
        have hh' : w (h : Ω) = 1 := hh
        have h0 : (h : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hh'; exact zero_ne_one hh'
        have hinv : (h : Ω)⁻¹ ∈ centerLocalization p w C U :=
          (hR _).2 ⟨1, one_mem _, h, evalRange_subset_adjoinSubalgebra C U h.2, hh', by simp⟩
        exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [halg, h0])⟩
      surj := fun z => by
        obtain ⟨g, hg, h, hh, hw, hz⟩ := (hR z).1 z.2
        have h0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hw; exact zero_ne_one hw
        refine ⟨(⟨g, adjoinSubalgebra_subset_range C U hg⟩, ⟨⟨h, adjoinSubalgebra_subset_range C U hh⟩, hw⟩), Subtype.ext ?_⟩
        simp only [Subring.coe_mul, halg]
        rw [hz]; field_simp
      exists_of_eq := fun {x y} hxy => ⟨1, by
        have : (x : Ω) = y := by
          have := congrArg (fun z : centerLocalization p w C U => (z : Ω)) hxy
          simpa [halg] using this
        simp [Subtype.ext this]⟩ }
  exact IsLocalization.isNoetherianRing M (centerLocalization p w C U) inferInstance

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

end
section

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

def pCombinations (R : Subring Ω) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Ω) : Set Ω :=
  {f | ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ R) ∧ f = ∑ I, pMonomial p t I * a I ^ p}

variable (R : Subring Ω) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → Ω)

theorem pMonomial_mul_pow_mem_pCombinations (I : ι → Fin p) {c : Ω} (hc : c ∈ R) : pMonomial p t I * c ^ p ∈ pCombinations (p := p) R t := by
  classical
  refine ⟨fun J => if J = I then c else 0, fun J => by dsimp only; split_ifs <;> simp [hc], ?_⟩
  rw [Finset.sum_eq_single I]
  · simp
  · intro J _ hJ; simp [hJ, zero_pow hp.out.ne_zero]
  · simp

theorem zero_mem_pCombinations : (0 : Ω) ∈ pCombinations (p := p) R t :=
  ⟨0, fun _ => R.zero_mem, by simp [zero_pow hp.out.ne_zero]⟩

theorem add_mem_pCombinations {f g : Ω} (hf : f ∈ pCombinations (p := p) R t) (hg : g ∈ pCombinations (p := p) R t) :
    f + g ∈ pCombinations (p := p) R t := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  refine ⟨a + b, fun I => R.add_mem (ha I) (hb I), ?_⟩
  simp only [Pi.add_apply, add_pow_char, mul_add, Finset.sum_add_distrib]

theorem sum_mem_pCombinations {α : Type*} (s : Finset α) (f : α → Ω) (h : ∀ i ∈ s, f i ∈ pCombinations (p := p) R t) :
    ∑ i ∈ s, f i ∈ pCombinations (p := p) R t :=
  Finset.sum_induction f (· ∈ pCombinations (p := p) R t) (fun _ _ => add_mem_pCombinations R t) (zero_mem_pCombinations R t) h

theorem mul_mem_pCombinations (ht : ∀ i, t i ∈ R) {f g : Ω} (hf : f ∈ pCombinations (p := p) R t) (hg : g ∈ pCombinations (p := p) R t) :
    f * g ∈ pCombinations (p := p) R t := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨b, hb, rfl⟩ := hg
  rw [Finset.sum_mul_sum]
  refine sum_mem_pCombinations R t _ _ fun I _ => sum_mem_pCombinations R t _ _ fun J _ => ?_
  have : pMonomial p t I * a I ^ p * (pMonomial p t J * b J ^ p) =
      pMonomial p t (Desingularization.LogResolution.PBasisDegree.PDegree.exponentAddMod p I J) * ((∏ j, t j ^ (((I j : ℕ) + J j) / p)) * a I * b J) ^ p := by
    rw [mul_pow, mul_pow]
    linear_combination (a I ^ p * b J ^ p) * Desingularization.LogResolution.PBasisDegree.PDegree.pMonomial_mul p t I J
  rw [this]
  refine pMonomial_mul_pow_mem_pCombinations R t _ (R.mul_mem (R.mul_mem (R.prod_mem fun j _ => R.pow_mem (ht j) _) (ha I)) (hb J))

def pCombinationsSubring (ht : ∀ i, t i ∈ R) : Subring Ω where
  carrier := pCombinations (p := p) R t
  mul_mem' := mul_mem_pCombinations R t ht
  one_mem' := by simpa [Desingularization.LogResolution.PBasisDegree.PDegree.pMonomial_zeroExponent] using pMonomial_mul_pow_mem_pCombinations (p := p) R t (Desingularization.LogResolution.PBasisDegree.PDegree.zeroExponent p) R.one_mem
  add_mem' := add_mem_pCombinations R t
  zero_mem' := zero_mem_pCombinations R t
  neg_mem' := by
    intro f hf
    have : -f = (-1) ^ p * f := by rw [neg_one_pow_char]; ring
    rw [this]
    refine mul_mem_pCombinations R t ht ?_ hf
    simpa [Desingularization.LogResolution.PBasisDegree.PDegree.pMonomial_zeroExponent] using pMonomial_mul_pow_mem_pCombinations (p := p) R t (Desingularization.LogResolution.PBasisDegree.PDegree.zeroExponent p) (R.neg_mem R.one_mem)

theorem pow_mem_pCombinations {c : Ω} (hc : c ∈ R) : c ^ p ∈ pCombinations (p := p) R t := by
  simpa [Desingularization.LogResolution.PBasisDegree.PDegree.pMonomial_zeroExponent] using pMonomial_mul_pow_mem_pCombinations (p := p) R t (Desingularization.LogResolution.PBasisDegree.PDegree.zeroExponent p) hc

theorem coord_mem_pCombinations (i : ι) : t i ∈ pCombinations (p := p) R t := by
  simpa [Desingularization.LogResolution.PBasisDegree.PDegree.pMonomial_singleExponent] using pMonomial_mul_pow_mem_pCombinations (p := p) R t (Desingularization.LogResolution.PBasisDegree.PDegree.singleExponent p i) R.one_mem

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {U : Ω}

theorem centerLocalization_pSpansWithin_consCoords (hB : IsCoordPBasis p w C)
    (hR : ∀ f, f ∈ centerLocalization p w C U ↔ ∃ g ∈ adjoinSubalgebra p w C U, ∃ h ∈ adjoinSubalgebra p w C U, w h = 1 ∧ f = g / h) :
    PBasisAndFrobeniusFiniteness.PSpansWithin p (centerLocalization p w C U : Set Ω) (consCoords p w C U) := by
  classical
  have hAR : ∀ x ∈ adjoinSubalgebra p w C U, x ∈ centerLocalization p w C U := fun x hx =>
    (hR x).2 ⟨x, hx, 1, (adjoinSubalgebra p w C U).one_mem, by simp, by simp⟩
  have hring : ∀ x ∈ C.ambientSubring, x ∈ adjoinSubalgebra p w C U := fun x hx =>
    (le_sup_left : C.S.map l.val ≤ adjoinSubalgebra p w C U) hx
  have hUA : U ∈ adjoinSubalgebra p w C U :=
    (le_sup_right : Algebra.adjoin κ {U} ≤ adjoinSubalgebra p w C U) (Algebra.subset_adjoin rfl)
  have ht : ∀ i, consCoords p w C U i ∈ centerLocalization p w C U := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [consCoords] using hAR _ hUA
    · simpa [consCoords] using hAR _ (hring _ (AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C j))
  set T := pCombinationsSubring (p := p) (centerLocalization p w C U) (consCoords p w C U) ht with hT
  have hTmem : ∀ x, x ∈ T ↔ x ∈ pCombinations (p := p) (centerLocalization p w C U) (consCoords p w C U) := fun _ => Iff.rfl
  have hCT : ∀ x ∈ C.ambientSubring, x ∈ T := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hB.1 x hx
    rw [hxa]
    refine T.sum_mem fun J _ => T.mul_mem ?_ ?_
    · refine T.prod_mem fun i _ => T.pow_mem ?_ _
      have := coord_mem_pCombinations (p := p) (centerLocalization p w C U) (consCoords p w C U) i.succ
      refine (hTmem _).2 ?_
      simpa [consCoords] using this
    · exact pow_mem_pCombinations (centerLocalization p w C U) (consCoords p w C U) (hAR _ (hring _ (ha J)))
  let TA : Subalgebra κ Ω :=
    { T with
      algebraMap_mem' := fun c => hCT _ (by
        show algebraMap κ Ω c ∈ (C.S.map l.val)
        exact Subalgebra.algebraMap_mem _ c) }
  have hAT : adjoinSubalgebra p w C U ≤ TA := by
    refine sup_le (fun x hx => hCT x hx) ?_
    rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have := coord_mem_pCombinations (p := p) (centerLocalization p w C U) (consCoords p w C U) 0
    show U ∈ pCombinations (p := p) (centerLocalization p w C U) (consCoords p w C U)
    simpa [consCoords] using this
  intro f hf
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := (hR f).1 hf
  have hh0 : h ≠ 0 := by intro h0; rw [h0, map_zero] at hw; exact zero_ne_one hw
  have hinv : h⁻¹ ∈ centerLocalization p w C U := (hR _).2 ⟨1, (adjoinSubalgebra p w C U).one_mem, h, hh, hw, by simp⟩
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have heq : g / h = g * h ^ (p - 1) * h⁻¹ ^ p := by
    rw [inv_pow, ← div_eq_mul_inv, mul_div_assoc]
    rw [show p = (p - 1) + 1 from (Nat.sub_add_cancel hp1).symm, pow_succ]
    field_simp
    rw [Nat.sub_add_cancel hp1]
  rw [heq]
  exact T.mul_mem (T.mul_mem (hAT hg) (T.pow_mem (hAT hh) _)) (pow_mem_pCombinations (centerLocalization p w C U) (consCoords p w C U) hinv)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

end
section

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {U : Ω}

theorem mem_maximalIdeal_pow_of_valuation_lt [hloc : IsLocalRing (centerLocalization p w C U)]
    (hmax : ∀ f : centerLocalization p w C U, w (f : Ω) ≤ 1 ∧ (f ∈ IsLocalRing.maximalIdeal (centerLocalization p w C U) ↔ w (f : Ω) < 1))
    (hspan : PBasisAndFrobeniusFiniteness.PSpansWithin p (centerLocalization p w C U : Set Ω) (consCoords p w C U))
    (htR : ∀ i, consCoords p w C U i ∈ centerLocalization p w C U)
    (hind : ∀ a : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c + C.s + 1) → Fin p) → Ω,
      (∀ I, a I ∈ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω)) → ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (consCoords p w C U) I * a I ^ p = 0 → ∀ I, a I = 0)
    (hRL : ∀ f ∈ centerLocalization p w C U, f ∈ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω))
    (hT : ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮U⟯ : IntermediateField κ Ω))) :
    ∀ k : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ f : centerLocalization p w C U, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal (centerLocalization p w C U) ^ k := by
  classical
  set L : IntermediateField κ Ω := l ⊔ κ⟮U⟯ with hL
  set n := Desingularization.rationalRank (Desingularization.restrict w l) + C.c + C.s + 1
  set t := consCoords p w C U
  set R := centerLocalization p w C U
  have hpm : ∀ I, PBasisAndFrobeniusFiniteness.pMonomial p t I ∈ R := fun I =>
    Subring.prod_mem _ fun i _ => Subring.pow_mem _ (htR i) _
  let eqv := Fintype.equivFin (Fin n → Fin p)
  let b : Fin (Fintype.card (Fin n → Fin p)) → L := fun j => ⟨PBasisAndFrobeniusFiniteness.pMonomial p t (eqv.symm j), hRL _ (hpm _)⟩
  have hb : ThickLocalUniformization.IsPIndependent p b := by
    intro a ha j
    have hsum : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * ((a (eqv I) : L) : Ω) ^ p = 0 := by
      have e3 : ((∑ j, b j * a j ^ p : L) : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t I * ((a (eqv I) : L) : Ω) ^ p := by
        push_cast
        rw [← eqv.sum_comp]
        refine Finset.sum_congr rfl fun I _ => ?_
        simp [b]
      rw [← e3, ha]; rfl
    have := hind (fun I => ((a (eqv I) : L) : Ω)) (fun I => (a (eqv I)).2) hsum (eqv.symm j)
    apply Subtype.ext
    simpa using this
  obtain ⟨c, hc, hcb⟩ := hT _ b hb
  have thick : ∀ (a : (Fin n → Fin p) → Ω), (∀ I, a I ∈ R) →
      ∀ I, c * w (a I) ^ p ≤ w (∑ J, PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p) := by
    intro a ha I
    let al : Fin (Fintype.card (Fin n → Fin p)) → L := fun j => ⟨a (eqv.symm j), hRL _ (ha _)⟩
    have h1 := hcb al (eqv I)
    have e2 : ((∑ j, b j * al j ^ p : L) : Ω) = ∑ J, PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p := by
      push_cast
      rw [← eqv.symm.sum_comp]
    have e1 : Desingularization.restrict w L (∑ j, b j * al j ^ p) = w (∑ J, PBasisAndFrobeniusFiniteness.pMonomial p t J * a J ^ p) := by
      rw [← e2]; rfl
    have e0 : Desingularization.restrict w L (al (eqv I)) = w (a I) := by simp only [al, Equiv.symm_apply_apply]; rfl
    rw [e1, e0] at h1
    exact h1
  have key : ∀ m : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧
      ∀ f : R, w (f : Ω) < ε → f ∈ IsLocalRing.maximalIdeal R ^ (p ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, fun f hf => by simpa using (hmax f).2.2 hf⟩
    | succ m ih =>
      obtain ⟨ε, hε, hεf⟩ := ih
      refine ⟨c * ε ^ p, mul_pos hc (pow_pos hε _), fun f hf => ?_⟩
      obtain ⟨a, ha, hfa⟩ := hspan (f : Ω) f.2
      have hsmall : ∀ I, w (a I) < ε := by
        intro I
        have h1 := thick a ha I
        rw [← hfa] at h1
        have h2 : c * w (a I) ^ p < c * ε ^ p := h1.trans_lt hf
        have h3 : w (a I) ^ p < ε ^ p := lt_of_mul_lt_mul_left h2 hc.le
        exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (Fact.out : p.Prime).ne_zero).1 h3
      have hfeq : f = ∑ I, (⟨_, hpm I⟩ : R) * (⟨a I, ha I⟩ : R) ^ p := by
        apply Subtype.ext
        rw [hfa]
        push_cast
        rfl
      rw [hfeq]
      refine Ideal.sum_mem _ fun I _ => Ideal.mul_mem_left _ _ ?_
      rw [pow_succ, pow_mul]
      exact Ideal.pow_mem_pow (hεf _ (hsmall I)) p
  intro k
  obtain ⟨ε, hε, h⟩ := key k
  have hk : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact ⟨ε, hε, fun f hf => Ideal.pow_le_pow_right hk (h f hf)⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

end
section

open scoped NNReal IntermediateField
open Polynomial

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.PBasisDegree.PDegree

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω}
  {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {U : Ω}

theorem adjoinSubalgebra_le_sup_adjoin : adjoinSubalgebra p w C U ≤ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω).toSubalgebra := by
  refine sup_le ?_ ?_
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Subalgebra.mem_map.mp hx
    exact (le_sup_left : l ≤ l ⊔ κ⟮U⟯) y.2
  · refine Algebra.adjoin_le ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (le_sup_right : κ⟮x⟯ ≤ l ⊔ κ⟮x⟯) (IntermediateField.mem_adjoin_simple_self κ x)

theorem mem_sup_adjoin_of_mem_centerLocalization : ∀ f ∈ centerLocalization p w C U, f ∈ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω) := by
  intro f hf
  have : centerLocalization p w C U ≤ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω).toSubfield.toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x ⟨g, hg, h, hh, -, rfl⟩
    exact (l ⊔ κ⟮U⟯ : IntermediateField κ Ω).div_mem (adjoinSubalgebra_le_sup_adjoin C hg) (adjoinSubalgebra_le_sup_adjoin C hh)
  exact this hf

theorem consCoords_pMonomial_linearIndependent (hB : IsCoordPBasis p w C) (hUt : Transcendental l U) :
    ∀ a : (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c + C.s + 1) → Fin p) → Ω,
      (∀ I, a I ∈ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω)) →
      ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (consCoords p w C U) I * a I ^ p = 0 → ∀ I, a I = 0 := by
  classical
  set n := Desingularization.rationalRank (Desingularization.restrict w l) + C.c + C.s with hn
  intro a ha hsum
  have : CharP l p := (algebraMap l Ω).charP (algebraMap l Ω).injective p
  let t : Fin n → l := fun i => (⟨C.absoluteCoords p w i, AbsoluteCoordinates.mem_baseField_of_mem_ambientSubring w C (AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C i)⟩ : l)
  have ht : PBasisAndFrobeniusFiniteness.IsPBasis p t := AbsoluteCoordinates.isPBasis_absoluteCoords w C hB
  set E := IntermediateField.adjoin l ({U} : Set Ω)
  have : CharP E p := charP_of_injective_algebraMap (algebraMap l E).injective p
  let y : E := ⟨U, IntermediateField.mem_adjoin_simple_self l U⟩
  let φ : Polynomial l →+* E := (Polynomial.aeval y).toRingHom
  have hcoe : ∀ r : Polynomial l, ((φ r : E) : Ω) = Polynomial.aeval U r := fun r =>
    (Polynomial.aeval_algHom_apply E.val y r).symm
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have : Polynomial.aeval U r = 0 := by rw [← hcoe, hr]; rfl
    by_contra hne
    exact hUt ⟨r, hne, this⟩
  have hsurj : ∀ z : E, ∃ a b, φ b ≠ 0 ∧ z = φ a / φ b := by
    intro z
    obtain ⟨r, s, hz⟩ := (IntermediateField.mem_adjoin_simple_iff l (z : Ω)).1 z.2
    by_cases hs : Polynomial.aeval U s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply Subtype.ext
      rw [hz, hs, div_zero]; simp
    · refine ⟨r, s, fun h0 => hs (by rw [← hcoe, h0]; rfl), ?_⟩
      apply Subtype.ext
      rw [hz, IntermediateField.coe_div, hcoe, hcoe]
  have hb := isPBasis_comp_of_injective_of_div_surjective p (xConsC t) (isPBasis_xConsC p t ht) φ hinj hsurj
  have hb' := isPBasis_comp_equiv p _ (finSuccEquiv n) hb
  set s : Fin (n + 1) → E := (φ ∘ xConsC t) ∘ (finSuccEquiv n) with hs
  have hsv : ∀ i, ((s i : E) : Ω) = consCoords p w C U i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [hs, Function.comp_apply, finSuccEquiv_zero, xConsC, Option.elim, consCoords, Fin.cons_zero]
      rw [hcoe]; simp
    · simp only [hs, Function.comp_apply, finSuccEquiv_succ, xConsC, Option.elim, consCoords, Fin.cons_succ]
      rw [hcoe]; simp [t]
  have hLE : ∀ x, x ∈ (l ⊔ κ⟮U⟯ : IntermediateField κ Ω) → x ∈ E := by
    intro x hx
    rw [← IntermediateField.restrictScalars_adjoin_eq_sup] at hx
    exact hx
  let b : (Fin (n + 1) → Fin p) → E := fun I => ⟨a I, hLE _ (ha I)⟩
  have hsumE : ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p s I * b I ^ p = 0 := by
    apply Subtype.ext
    have : ((∑ I, PBasisAndFrobeniusFiniteness.pMonomial p s I * b I ^ p : E) : Ω) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (consCoords p w C U) I * a I ^ p := by
      push_cast
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [PBasisAndFrobeniusFiniteness.pMonomial]
      push_cast
      simp only [hsv]
      rfl
    rw [this, hsum]; rfl
  have hind := ((isPBasis_iff p s).1 hb').2
  intro I
  have := hind b hsumE I
  exact congrArg Subtype.val this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

end

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) {U : Ω}

theorem mem_centerLocalization_of_mem_adjoinSubalgebra : ∀ x ∈ adjoinSubalgebra p w C U, x ∈ centerLocalization p w C U := fun x hx =>
  Subring.subset_closure ⟨x, hx, 1, Subalgebra.one_mem _, map_one w, (div_one x).symm⟩

theorem consCoords_mem_centerLocalization : ∀ i, consCoords p w C U i ∈ centerLocalization p w C U := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [consCoords, Fin.cons_zero]
    exact mem_centerLocalization_of_mem_adjoinSubalgebra C _ (Algebra.mem_sup_right (Algebra.subset_adjoin rfl))
  · simp only [consCoords, Fin.cons_succ]
    exact mem_centerLocalization_of_mem_adjoinSubalgebra C _ (Algebra.mem_sup_left (AbsoluteCoordinates.absoluteCoords_mem_ambientSubring w C j))

theorem isLocalNoetherianAdicWithPBasis_centerLocalization (hκ : ThickLocalUniformization.IsFFinite κ p) (hvff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) (hU : w U < 1) (hUt : Transcendental l U)
    (hT : ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮U⟯ : IntermediateField κ Ω))) : IsLocalNoetherianAdicWithPBasis p w (centerLocalization p w C U) := by
  have hU1 : w U ≤ 1 := hU.le
  have hB : IsCoordPBasis p w C := chartCoordsArePBasis p Ω w κ l hκ hvff C
  have hR := mem_centerLocalization_iff C hU1
  have := centerLocalization_isLocalRing C hU1
  refine ⟨centerLocalization_isLocalRing C hU1, centerLocalization_isNoetherianRing C hR, centerLocalization_mem_maximalIdeal_iff C hU1,
    mem_maximalIdeal_pow_of_valuation_lt C (centerLocalization_mem_maximalIdeal_iff C hU1) (centerLocalization_pSpansWithin_consCoords C hB hR) (consCoords_mem_centerLocalization C) (consCoords_pMonomial_linearIndependent C hB hUt) (mem_sup_adjoin_of_mem_centerLocalization C) hT, _, consCoords p w C U,
    consCoords_mem_centerLocalization C, centerLocalization_pSpansWithin_consCoords C hB hR, fun a ha hs => consCoords_pMonomial_linearIndependent C hB hUt a (fun I => mem_sup_adjoin_of_mem_centerLocalization C _ (ha I)) hs⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CenterLocalization

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem centerRingIsLocalNoetherianAdicWithPBasis : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p := by
  intro Ω _ _ _ w _ κ₀ K₀ n₀ r₀ d₀ ψ σ
  exact CenterLocalization.isLocalNoetherianAdicWithPBasis_centerLocalization σ.ch σ.ffin σ.vff σ.hU σ.Utr σ.thickU

theorem refinementRingLocalWithPBasis : RefinementRingLocalWithPBasis.{u} p := by
  intro Ω _ _ _ w _ κ₀ K₀ n₀ r₀ d₀ ψ σ Sp _
  exact CenterLocalization.isLocalNoetherianAdicWithPBasis_centerLocalization Sp σ.ffin σ.vff σ.hU σ.Utr σ.thickU

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
