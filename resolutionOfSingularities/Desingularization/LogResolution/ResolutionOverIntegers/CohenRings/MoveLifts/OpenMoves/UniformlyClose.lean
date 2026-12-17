import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveOfRadiusValue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem v_ne_zero {x : O} (hx : x ≠ 0) : Vp.v x ≠ 0 := fun h => hx (Vp.eq_zero _ h)

theorem v_one_add_eq_one_of_v_lt_one {x : O} (hx : Vp.v x < 1) : Vp.v (1 + x) = 1 := by
  refine le_antisymm (le_trans (Vp.v.map_add _ _) (max_le (by rw [map_one]) hx.le)) ?_
  by_contra h
  push Not at h
  have e : (1 : O) = (1 + x) + (-x) := by ring
  have := Vp.v.map_add (1 + x) (-x)
  rw [← e, map_one, Valuation.map_neg] at this
  exact absurd (lt_of_le_of_lt this (max_lt h hx)) (lt_irrefl _)

theorem v_le_of_mem_span_singleton {y ϖ : O} (h : y ∈ Ideal.span {ϖ}) : Vp.v y ≤ Vp.v ϖ := by
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton'.mp h
  rw [map_mul]; exact mul_le_of_le_one_left zero_le (Vp.le_one m)

theorem v_sub_le_of_mk_eq_mk {a b ϖ : O} (h : Ideal.Quotient.mk (Ideal.span {ϖ}) a = Ideal.Quotient.mk _ b) :
    Vp.v (a - b) ≤ Vp.v ϖ :=
  v_le_of_mem_span_singleton (Ideal.Quotient.eq.mp h)

theorem v_sub_le_max_v_sub (a b c : O) : Vp.v (a - c) ≤ max (Vp.v (a - b)) (Vp.v (b - c)) := by
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]; exact Vp.v.map_add _ _

theorem exists_eq_mul_v_sub_one_lt_one {x x' : O} (hx : x ≠ 0) (h : Vp.v (x' - x) < Vp.v x) : ∃ u, x' = x * u ∧ Vp.v (u - 1) < 1 := by
  obtain ⟨d, hd⟩ := Vp.dvd_of_le (x' - x) x h.le
  refine ⟨1 + d, by linear_combination hd, ?_⟩
  rw [show 1 + d - 1 = d by ring]
  rw [hd, map_mul] at h
  have h0 : 0 < Vp.v x := pos_iff_ne_zero.mpr (v_ne_zero hx)
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (le_mul_of_one_le_right zero_le hc) h) (lt_irrefl _)

theorem exists_eq_mul_v_lt_one_of_v_lt {d t : O} (h : Vp.v d < Vp.v t) : ∃ c, d = t * c ∧ Vp.v c < 1 := by
  obtain ⟨c, hc⟩ := Vp.dvd_of_le d t h.le
  refine ⟨c, hc, ?_⟩
  rw [hc, map_mul] at h
  by_contra hc'
  push Not at hc'
  exact absurd (lt_of_le_of_lt (le_mul_of_one_le_right zero_le hc') h) (lt_irrefl _)

section
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem map_algebraMap_expansionIn (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    MvPowerSeries.map (algebraMap A K) (expansionIn A q hco f) = q.τ f := by
  ext d
  rw [coeff_map]
  exact coeff_expansionIn A q hco f d

theorem eval_map_expansionIn_mul_prod_eq_of_mem_component {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb K j) (tor : LocalPresentation kb K) (ht : IsTorusPresentation G tor) (A : Subalgebra kb K)
    (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (tor.τ f)) (e : A →+* O) (ψ : MvPowerSeries (Fin tor.N) O →+* O)
    (par : Fin tor.N → O) (hψ : IsPowerSeriesEval Vp par ψ) :
    ∃ h : tor.N = j, ∀ (l : Fin j → ℤ) (f : A), (f : K) ∈ G.pc l →
      ψ (MvPowerSeries.map e (expansionIn A tor hco f)) * ∏ i, (1 + par i) ^ (-l (Fin.cast h i)).toNat =
        e f * ∏ i, (1 + par i) ^ (l (Fin.cast h i)).toNat := by
  obtain ⟨-, -, h, hw⟩ := ht
  refine ⟨h, fun l f hf => ?_⟩
  have key : expansionIn A tor hco f * ∏ i, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i, (1 + X i) ^ (l (Fin.cast h i)).toNat := by
    apply map_algebraMap_injective A tor.N
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C, map_algebraMap_expansionIn]
    exact hw l f hf
  have := congrArg (fun F => ψ (MvPowerSeries.map e F)) key
  simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C,
    hψ.1, hψ.2.1] at this
  exact this

theorem coeff_zero_expansion_eq (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    coeff (0 : Fin q.N →₀ ℕ) (expansionIn A q hco f) = f := by
  apply Subtype.ext
  rw [coeff_expansionIn, coeff_zero_eq_constantCoeff_apply, q.id0]

theorem exists_lt_one_forall_v_eval_map_expansionIn_sub_le (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (e : A →+* O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (par : Fin q.N → O) (hψ : IsPowerSeriesEval Vp par ψ) (hp : ∀ i, Vp.v (par i) < 1)
    : ∃ r : NNReal, r < 1 ∧ ∀ f : A, Vp.v (ψ (MvPowerSeries.map e (expansionIn A q hco f)) - e f) ≤ r := by
  have hsup : (Finset.univ.sup fun i => Vp.v (par i)) < 1 := by
    rw [Finset.sup_lt_iff (by norm_num)]; intro i _; exact hp i
  refine ⟨_, hsup, fun f => ?_⟩
  have e1 : ψ (MvPowerSeries.map e (expansionIn A q hco f)) - e f =
      ψ (MvPowerSeries.map e (expansionIn A q hco f) - C (e f)) := by rw [map_sub, hψ.2.1]
  rw [e1]
  refine le_of_le_of_eq (hψ.2.2 1 _ fun d hd => ?_) (pow_one _)
  have hd0 : d = 0 := by
    ext i
    have : d i ≤ ∑ j, d j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
  subst hd0
  rw [map_sub, coeff_map, coeff_zero_expansion_eq, coeff_zero_C, sub_self]

def UniformlyClose (Vp : PerfectCompleteValuation p O) {A : Type*} [CommRing A] (φ φ' : A →+* O) : Prop :=
  ∃ r : NNReal, r < 1 ∧ ∀ x, Vp.v (φ x - φ' x) ≤ r

theorem UniformlyClose.symm {A : Type*} [CommRing A] {φ φ' : A →+* O} (h : UniformlyClose Vp φ φ') : UniformlyClose Vp φ' φ :=
  h.imp fun _ h => ⟨h.1, fun x => by rw [Vp.v.map_sub_swap]; exact h.2 x⟩

theorem UniformlyClose.trans {A : Type*} [CommRing A] {φ φ' φ'' : A →+* O} (h : UniformlyClose Vp φ φ') (h' : UniformlyClose Vp φ' φ'') :
    UniformlyClose Vp φ φ'' := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨r', hr', h'⟩ := h'
  exact ⟨max r r', max_lt hr hr', fun x => (v_sub_le_max_v_sub _ _ _).trans (max_le_max (h x) (h' x))⟩

theorem UniformlyClose.valuation_sub_lt_one {A : Type*} [CommRing A] {φ φ' : A →+* O} (h : UniformlyClose Vp φ φ') (x : A) : Vp.v (φ x - φ' x) < 1 := by
  obtain ⟨r, hr, h⟩ := h
  exact (h x).trans_lt hr

theorem UniformlyClose.exists_sub_mem_span {A : Type*} [CommRing A] {φ φ' : A →+* O} (h : UniformlyClose Vp φ φ') :
    ∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ x, φ x - φ' x ∈ Ideal.span {ϖ} := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨ϖ, hϖ⟩ := Vp.exists_val (max r (1 / 2)) (lt_max_of_lt_right (by norm_num)) (max_le hr.le (by norm_num))
  exact ⟨ϖ, by rw [hϖ]; exact max_lt hr (by norm_num), fun x => Ideal.mem_span_singleton.2
    (Vp.dvd_of_le _ _ (by rw [hϖ]; exact (h x).trans (le_max_left _ _)))⟩

theorem uniformlyClose_of_fg (A : Subalgebra kb K) (hA : A.FG) (φ φ' : A →+* O) (r₀ : NNReal) (h₀ : r₀ < 1)
    (hk : ∀ c : kb, Vp.v (φ (algebraMap kb A c) - φ' (algebraMap kb A c)) ≤ r₀)
    (h : ∀ x, Vp.v (φ x - φ' x) < 1) : UniformlyClose Vp φ φ' := by
  classical
  obtain ⟨S, rfl⟩ := hA
  let g : S → NNReal := fun s => Vp.v (φ ⟨s, Algebra.subset_adjoin s.2⟩ - φ' ⟨s, Algebra.subset_adjoin s.2⟩)
  refine ⟨max r₀ (Finset.univ.sup g), max_lt h₀ ((Finset.sup_lt_iff (by norm_num)).2 fun s _ => h _), ?_⟩
  rintro ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact le_max_of_le_right (Finset.le_sup (f := g) (Finset.mem_univ ⟨x, hx⟩))
  | algebraMap c => exact le_max_of_le_left (hk c)
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, add_mem hx hy⟩ : Algebra.adjoin kb (S : Set K)) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add,
      add_sub_add_comm]
    exact (Vp.v.map_add _ _).trans (max_le ihx ihy)
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, mul_mem hx hy⟩ : Algebra.adjoin kb (S : Set K)) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, map_mul,
      show ∀ a b c d : O, a * b - c * d = (a - c) * b + c * (b - d) from fun _ _ _ _ => by ring]
    refine (Vp.v.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_right zero_le (Vp.le_one _)).trans ihx
    · exact (mul_le_of_le_one_left zero_le (Vp.le_one _)).trans ihy

theorem charP_of_ringHom (Vp : PerfectCompleteValuation p O) (A : Subalgebra kb K) (φ : A →+* O) : CharP kb p :=
  haveI := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  RingHom.charP (φ.comp (algebraMap kb A)) (RingHom.injective _) p

theorem coord_mem {r : ℕ} {A : Subalgebra kb K} {C : MixedCoordinates K r} (h : MixedCoordsIsPBasisOfChart A C) (a) : C.allCoords a ∈ A := by
  have := h.1 (finSumFinEquiv (Sum.map id finSumFinEquiv a))
  rcases a with a | a <;> simpa [MixedCoordinates.finCoords] using this

theorem eval_expansion_eq_of_expansion_eq_C (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (e : A →+* O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (hC : ∀ c, ψ (C c) = c) (f : A) (hf : q.τ (f : K) = C (f : K)) :
    ψ (MvPowerSeries.map e (expansionIn A q hco f)) = e f := by
  have : expansionIn A q hco f = C f := by
    apply map_algebraMap_injective A q.N
    rw [map_algebraMap_expansionIn, MvPowerSeries.map_C]; exact hf
  rw [this, MvPowerSeries.map_C, hC]

theorem eval_map_expansionIn_of_eq_C_add_C_mul_X (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (e : A →+* O)
    (ψ : MvPowerSeries (Fin q.N) O →+* O) (par : Fin q.N → O) (hψ : IsPowerSeriesEval Vp par ψ) (x y : A) (k : Fin q.N)
    (hf : q.τ (x : K) = C (x : K) + C (y : K) * X k) :
    ψ (MvPowerSeries.map e (expansionIn A q hco x)) = e x + e y * par k := by
  have : expansionIn A q hco x = C x + C y * X k := by
    apply map_algebraMap_injective A q.N
    rw [map_algebraMap_expansionIn, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X]; exact hf
  rw [this, map_add, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_C, MvPowerSeries.map_X, map_add, map_mul,
    hψ.2.1, hψ.2.1, hψ.1]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.FiberTorusMoves
