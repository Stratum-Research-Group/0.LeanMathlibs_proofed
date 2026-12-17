import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RefinedChartData
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueFieldLift
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace MonomialElements
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

abbrev IsMonomial {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) (g : Ω) : Prop :=
  IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) g

abbrev IsMonomialPair {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) (pr : Ω × Ω) : Prop :=
  (pr.1 = 0 ∨ IsMonomial d pr.1) ∧ (pr.2 = 0 ∨ IsMonomial d pr.2)

variable {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}

theorem isMonomial_one (d : RegularLocalChartData p w κ τ) : IsMonomial d 1 := isMonomialInCompletion_one w d.R.toSubring _

theorem isMonomial_mul (d : RegularLocalChartData p w κ τ) {a b : Ω} (ha : IsMonomial d a) (hb : IsMonomial d b) : IsMonomial d (a * b) :=
  AdicCompletionMembership.isMonomialInCompletion_mul w _ (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) ha hb

theorem isMonomial_pow (d : RegularLocalChartData p w κ τ) {a : Ω} (ha : IsMonomial d a) : ∀ k : ℕ, IsMonomial d (a ^ k)
  | 0 => by simpa using isMonomial_one d
  | k + 1 => by rw [pow_succ]; exact isMonomial_mul d (isMonomial_pow d ha k) ha

theorem isMonomial_unit_mul_of_mem_adicCompletion (d : RegularLocalChartData p w κ τ) {m u : Ω} (hm : IsMonomial d m) (hu : u ∈ adicCompletion w d.R.toSubring) (hu0 : u ≠ 0)
    (hui : u⁻¹ ∈ adicCompletion w d.R.toSubring) : IsMonomial d (u * m) :=
  AdicCompletionMembership.isMonomialInCompletion_unit_mul w _ (regularLocalChartData_valuation_le_one d) _ hm hu hu0 hui

theorem isMonomial_inv (d : RegularLocalChartData p w κ τ) {a : Ω} (ha : IsMonomial d a) : IsMonomial d a⁻¹ := by
  obtain ⟨e, he, he0, hei, c, rfl⟩ := ha
  refine ⟨e⁻¹, hei, inv_ne_zero he0, by simpa using he, -c, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem isMonomial_zpow (d : RegularLocalChartData p w κ τ) {a : Ω} (ha : IsMonomial d a) : ∀ k : ℤ, IsMonomial d (a ^ k)
  | (k : ℕ) => by simpa using isMonomial_pow d ha k
  | Int.negSucc k => by rw [zpow_negSucc]; exact isMonomial_inv d (isMonomial_pow d ha _)

theorem isMonomial_prod_pow (d : RegularLocalChartData p w κ τ) {r : ℕ} (y : Fin r → Ω) (hy : ∀ i, IsMonomial d (y i)) (A : Fin r → ℕ) :
    IsMonomial d (∏ i, y i ^ A i) := by
  classical
  have : ∀ s : Finset (Fin r), IsMonomial d (∏ i ∈ s, y i ^ A i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isMonomial_one d
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact isMonomial_mul d (isMonomial_pow d (hy a) _) ih
  exact this _

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

private theorem spanFinrank_span_finset_le {R : Type*} [CommRing R] (s : Finset R) :
    Submodule.spanFinrank (Ideal.span (s : Set R)) ≤ s.card := by
  have h2 : (Ideal.span (s : Set R)).FG := Submodule.fg_span s.finite_toSet
  have h1 : (Ideal.span (s : Set R)).spanRank ≤ Cardinal.mk ((s : Set R)) :=
    Submodule.spanRank_span_le_card _
  rw [Submodule.FG.spanRank_eq_spanFinrank h2] at h1
  have h3 : Cardinal.mk ((s : Set R)) = (s.card : Cardinal) := by simp
  rw [h3] at h1
  exact_mod_cast h1

theorem valuation_boundary_lt_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) : w (C.boundary p w i) < 1 := by
  obtain ⟨hreg, _, _, _, hmaxC, hspan, _⟩ := C.regm
  have := hreg.toIsLocalRing
  have hm : Fin.append C.x C.y (Fin.castAdd C.c i) ∈ IsLocalRing.maximalIdeal C.S :=
    hspan ▸ Ideal.subset_span ⟨_, rfl⟩
  have h := (hmaxC _).mp hm
  rw [Fin.append_left] at h
  exact h

theorem boundary_ne_param {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) (j : Fin C.c)
    (h : C.boundary p w i = ((C.y j : C.S) : Ω)) : False := by
  classical
  obtain ⟨hreg, _, _, _, _, hspan, hdim⟩ := C.regm
  have := hreg.toIsLocalRing
  have hxy : C.x i = C.y j := Subtype.ext (Subtype.ext h)
  let s : Finset C.S := Finset.univ.image (Fin.append C.x C.y)
  have hs : ((s : Set C.S)) = Set.range (Fin.append C.x C.y) := by simp [s]
  have hcard : s.card < Desingularization.rationalRank (Desingularization.restrict w l) + C.c := by
    have hle : s.card ≤ (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c))).card := Finset.card_image_le
    have hne : s.card ≠ (Finset.univ : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + C.c))).card := by
      intro heq
      have hinj := Finset.card_image_iff.mp heq
      have := hinj (Finset.mem_coe.2 (Finset.mem_univ (Fin.castAdd C.c i)))
        (Finset.mem_coe.2 (Finset.mem_univ (Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w l)) j)))
        (by simp only [Fin.append_left, Fin.append_right, hxy])
      rw [Fin.ext_iff] at this
      simp at this
      omega
    simp only [Finset.card_univ, Fintype.card_fin] at hle hne
    omega
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal C.S
  rw [← hspan, ← hs, hdim] at h1
  have h2 := spanFinrank_span_finset_le s
  have h3 : Desingularization.rationalRank (Desingularization.restrict w l) + C.c ≤ (Ideal.span (s : Set C.S)).spanFinrank := by exact_mod_cast h1
  omega

theorem valuation_residueCoord_eq_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (k : Fin C.s) :
    w ((C.W k : C.S) : Ω) = 1 := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let e : Fin C.s → Fin p := fun k' => if k' = k then ⟨1, hp⟩ else ⟨0, by omega⟩
  let a : (Fin C.s → Fin p) → C.S := fun I => if I = e then 1 else 0
  have h := C.resInd a ⟨e, by simp [a]⟩
  have hprod : (∏ k', ((C.W k' : C.S) : l) ^ ((e k' : Fin p) : ℕ)) = ((C.W k : C.S) : l) := by
    rw [Finset.prod_eq_single k]
    · simp [e]
    · intro b _ hb; simp [e, hb]
    · simp
  have hsum : ∑ I, (∏ k', ((C.W k' : C.S) : l) ^ (I k' : ℕ)) * ((a I : C.S) : l) ^ p = ((C.W k : C.S) : l) := by
    rw [Finset.sum_eq_single e]
    · simp [a, hprod]
    · intro I _ hI
      simp [a, hI, (Fact.out : p.Prime).ne_zero]
    · simp
  rw [hsum] at h
  exact h

theorem boundary_ne_residueCoord {κ : Subfield Ω} {l : IntermediateField κ Ω} (C : CoordinateChart p w κ l) (i) (k : Fin C.s)
    (h : C.boundary p w i = ((C.W k : C.S) : Ω)) : False := by
  have h1 := valuation_boundary_lt_one C i
  rw [h, valuation_residueCoord_eq_one C k] at h1
  exact lt_irrefl _ h1

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem eq_of_valuationHasSum_const_term {DD : ℕ → Ω → Ω} {t δ s : Ω} (hSW : ValuationHasSum w (fun i => DD i t * δ ^ i) s) (h0 : DD 0 t = t)
    (h1 : ∀ j, 1 ≤ j → DD j t = 0) : s = t := by
  refine ExchangeStepMonomialClosure.valuationHasSum_unique w hSW (ExchangeStepMonomialClosure.valuationHasSum_of_eventually_eq w 1 fun M hM => ?_)
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hM) (fun j hj hj2 => by
    rw [h1 j (by simp at hj2; omega)]; simp)]
  simp [h0]

theorem eq_add_mul_of_valuationHasSum_linear {DD : ℕ → Ω → Ω} {t δ s v : Ω} (hSW : ValuationHasSum w (fun i => DD i t * δ ^ i) s) (h0 : DD 0 t = t)
    (h1 : DD 1 t = v) (h2 : ∀ j, 2 ≤ j → DD j t = 0) : s = t + v * δ := by
  refine ExchangeStepMonomialClosure.valuationHasSum_unique w hSW (ExchangeStepMonomialClosure.valuationHasSum_of_eventually_eq w 2 fun M hM => ?_)
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hM) (fun j hj hj2 => by
    rw [h2 j (by simp at hj2; omega)]; simp)]
  simp [Finset.sum_range_succ, h0, h1]

theorem ne_zero_and_eq_mul_one_add_of_valuation_lt_one {wc s U' δ : Ω} (hs : s = wc + wc * δ) (hU : U' = wc / s - 1) (hwU : w U' < 1) :
    s ≠ 0 ∧ wc = s * (1 + U') := by
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, div_zero, zero_sub] at hU
    rw [hU, Valuation.map_neg, map_one] at hwU
    exact lt_irrefl _ hwU
  refine ⟨hs0, ?_⟩
  rw [hU]; field_simp; ring

end

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem inv_mem_centerRing_of_valuation_eq_one (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : ∀ x : σ.centerSubring, w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ σ.centerSubring := by
  rintro ⟨x, hx⟩ hx1
  have hx' : x ∈ TriviallyValuedLift.centerSubring (w := w) σ.κ (σ.ch.S.map σ.l.val ⊔ Algebra.adjoin σ.κ {σ.U}) :=
    (Subring.closure_le.mpr (fun y hy => hy)) hx
  obtain ⟨g, hg, h, hh, hw1, rfl⟩ := hx'
  have hg1 : w g = 1 := by
    have : w (g / h) = 1 := hx1
    rwa [map_div₀, hw1, div_one] at this
  exact Subring.subset_closure ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

variable {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}

theorem mem_adicCompletion_of_mem_centerRing {d : RegularLocalChartData p w κ τ} {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (hM : RefinesStateBoundary d σ) {f : Ω} (hf : f ∈ σ.centerSubring) :
    f ∈ adicCompletion w d.R.toSubring :=
  hM.1 (mem_adicCompletion_of_mem w _ hf)

theorem mem_adicCompletion_of_mem_chart_ambientSubring {d : RegularLocalChartData p w κ τ} {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (hM : RefinesStateBoundary d σ) {f : Ω} (hf : f ∈ σ.ch.ambientSubring) :
    f ∈ adicCompletion w d.R.toSubring :=
  mem_adicCompletion_of_mem_centerRing hM (mem_of_mem_chart_ambientSubring hf)

theorem isMonomial_of_isMonomialInStateChart {d : RegularLocalChartData p w κ τ} {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (hM : RefinesStateBoundary d σ) {g : Ω}
    (hg : IsMonomialInChart p w σ.ch g) : IsMonomial d g :=
  isMonomialInCompletion_of_isMonomialInChart σ.ch _ (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) (fun f hf => mem_adicCompletion_of_mem_chart_ambientSubring hM hf) hM.2 hg

theorem isMonomial_of_isMonomialInChart (d : RegularLocalChartData p w κ τ) {κ' : Subfield Ω} {l : IntermediateField κ' Ω} (C : CoordinateChart p w κ' l)
    (hCR : ∀ f ∈ C.ambientSubring, f ∈ adicCompletion w d.R.toSubring) (hbd : ∀ i, IsMonomial d (C.boundary p w i)) {g : Ω}
    (hg : IsMonomialInChart p w C g) : IsMonomial d g :=
  isMonomialInCompletion_of_isMonomialInChart C _ (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) hCR hbd hg

theorem isMonomial_mul_unit_of_refinesStateBoundary {d : RegularLocalChartData p w κ τ} {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} (hM : RefinesStateBoundary d σ) {m u : Ω} (hm : IsMonomial d m)
    (hu : u ∈ σ.centerSubring) (hu1 : w u = 1) : IsMonomial d (m * u) := by
  have hinv := inv_mem_centerRing_of_valuation_eq_one σ ⟨u, hu⟩ hu1
  rw [mul_comm]
  exact isMonomial_unit_mul_of_mem_adicCompletion d hm (mem_adicCompletion_of_mem_centerRing hM hu) (TriviallyValuedLift.ne_zero_of_valuation_eq_one hu1) (mem_adicCompletion_of_mem_centerRing hM hinv)

theorem one_add_U_mem_and_valuation_eq_one {σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} : 1 + σ.U ∈ σ.centerSubring ∧ w (1 + σ.U) = 1 :=
  ⟨Subring.add_mem _ (Subring.one_mem _) (U_mem_centerRing σ), Valuation.map_one_add_of_lt w σ.hU⟩

end

end MonomialElements
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace MonomialElements
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
variable {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}

theorem isMonomial_backwardMonomial_of_isRecentreStepFull (d : RegularLocalChartData p w κ τ) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} {β' : Ω} (βb : Ω)
    (h : IsRecentreStepFull p w σ σ' rc) (hM1 : RefinesStateBoundary d σ.toUniformizationState) (hM1' : RefinesStateBoundary d σ'.toUniformizationState) (hβ' : IsMonomial d β') :
    IsMonomial d (backwardMonomial σ rc β') ∧ ∀ pr ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb, IsMonomialPair d pr := by
  obtain ⟨hk, hRef, _, _, _, _, _, _, hdist, _, _, hSpR, _, _, hbdM, hyM, hcM, hhM, hfM⟩ := h
  have hb : backwardMonomial σ rc β' = rc.c := by simp [backwardMonomial, hk]
  have hc0 : rc.c ≠ 0 := by
    intro h0
    rw [h0, sub_zero] at hdist
    have : infDist w σ.U (σ.l : Set Ω) ≤ w σ.U := by
      have := ciInf_le (OrderBot.bddBelow (Set.range fun c : (σ.l : Set Ω) => w (σ.U - c))) (⟨(0 : Ω), σ.l.zero_mem⟩ : (σ.l : Set Ω))
      simpa [infDist] using this
    exact absurd hdist (not_lt.2 this)
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => mem_adicCompletion_of_mem_chart_ambientSubring hM1' (hSpR hf)
  have hSpbd : ∀ i, IsMonomial d (rc.Sp.boundary p w i) := fun i => isMonomial_of_isMonomialInStateChart hM1' (hbdM i)
  have hcm : IsMonomial d rc.c := isMonomial_of_isMonomialInStateChart hM1' (hcM hc0)
  rw [hb]
  refine ⟨hcm, ?_⟩
  rintro pr ⟨hpr, -⟩
  rcases hpr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | ⟨-, hk0⟩ | ⟨hk1, -⟩ | ⟨hk2, -⟩
  · exact ⟨Or.inr (hM1.2 i), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (isMonomial_of_isMonomialInChart d rc.Sp hSpH hSpbd ⟨_, rfl, hRef.2 i⟩), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (hSpbd i), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (isMonomial_of_isMonomialInStateChart hM1' (hyM i)), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr hcm, Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr hβ', Or.inr (isMonomial_one d)⟩
  · rcases hk0 with rfl | ⟨j, hj, rfl⟩
    · exact ⟨Or.inr hβ', Or.inr hcm⟩
    · refine ⟨?_, Or.inr (isMonomial_of_isMonomialInStateChart hM1' hfM)⟩
      by_cases hz : (hasseDeriv j rc.f).eval rc.c = 0
      · left; simp [hz]
      · exact Or.inr (isMonomial_mul d (isMonomial_pow d hβ' _) (isMonomial_of_isMonomialInStateChart hM1' (hhM j hj hz)))
  · exact absurd (hk.symm.trans hk1) (by decide)
  · exact absurd (hk.symm.trans hk2) (by decide)

theorem namedStepPairs_isMonomialPair_of_isAdjoinRootStep (d : RegularLocalChartData p w κ τ) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} {β' : Ω} (βb : Ω)
    (h : IsAdjoinRootStep p w σ σ' rc) (hM1 : RefinesStateBoundary d σ.toUniformizationState) (hM1' : RefinesStateBoundary d σ'.toUniformizationState) (hβ' : IsMonomial d β') :
    IsMonomial d (backwardMonomial σ rc β') ∧ ∀ pr ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb, IsMonomialPair d pr := by
  obtain ⟨hk, hRef, _, _, _, _, _, _, _, _, _, _, _, hSpR, _, _, hbdM, hyM, _, _, _⟩ := h
  have hb : backwardMonomial σ rc β' = β' := by simp [backwardMonomial, hk]
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => mem_adicCompletion_of_mem_chart_ambientSubring hM1' (hSpR hf)
  have hSpbd : ∀ i, IsMonomial d (rc.Sp.boundary p w i) := fun i => isMonomial_of_isMonomialInStateChart hM1' (hbdM i)
  rw [hb]
  refine ⟨hβ', ?_⟩
  rintro pr ⟨hpr, -⟩
  rcases hpr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | ⟨hk0, -⟩ | ⟨hk1, -⟩ | ⟨hk2, -⟩
  · exact ⟨Or.inr (hM1.2 i), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (isMonomial_of_isMonomialInChart d rc.Sp hSpH hSpbd ⟨_, rfl, hRef.2 i⟩), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (hSpbd i), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (isMonomial_of_isMonomialInStateChart hM1' (hyM i)), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr hβ', Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr hβ', Or.inr (isMonomial_one d)⟩
  · exact absurd (hk.symm.trans hk0) (by decide)
  · exact absurd (hk.symm.trans hk1) (by decide)
  · exact absurd (hk.symm.trans hk2) (by decide)

end MonomialElements
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace MonomialElements
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
variable {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}

theorem namedStepPairs_isMonomialPair_of_isExchangeStepFull (d : RegularLocalChartData p w κ τ) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} {β' : Ω} (βb : Ω)
    (h : IsExchangeStepFull p w σ σ' rc) (hM1 : RefinesStateBoundary d σ.toUniformizationState) (hM1' : RefinesStateBoundary d σ'.toUniformizationState) (hβ' : IsMonomial d β') :
    IsMonomial d (backwardMonomial σ rc β') ∧ ∀ pr ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb, IsMonomialPair d pr := by
  obtain ⟨hk, _, hSpR, hRef, _, _, _, _, _, _, _, _, ⟨hcM, -⟩, ⟨hbM, -⟩, hHA, hL⟩ := h
  obtain ⟨_, _, _, hSig, _, _, _, _, _, hUf, hUt, hrange, _, _, hsigM, hhl⟩ := hL
  obtain ⟨hD0, -, -, hcoord, hDj, hD1, hD2⟩ := hHA
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => hM1'.1 (hSpR hf)
  have hfix : ∀ g : rc.Sp.ambientSubring, ((∃ i, (g : Ω) = rc.Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((rc.Sp.y i : rc.Sp.S) : Ω)) →
      (g : Ω) ≠ (rc.wc : Ω) → rc.sig g = g := fun g hg hne =>
    eq_of_valuationHasSum_const_term (hSig g) (hD0 _ (mem_adicCompletion_of_mem w _ g.2))
      (fun j hj => hDj j hj _ hne (hg.elim Or.inl (fun h => Or.inr (Or.inl h))))
  have hsigMH : ∀ g : rc.Sp.ambientSubring, ((∃ i, (g : Ω) = rc.Sp.boundary p w i) ∨ ∃ i, (g : Ω) = ((rc.Sp.y i : rc.Sp.S) : Ω)) →
      IsMonomial d (rc.sig g) := fun g hg => isMonomial_of_isMonomialInStateChart hM1' (hsigM g hg)
  have hwcM : rc.wlog = true → IsMonomial d (rc.wc : Ω) := by
    intro hl
    have hs := eq_add_mul_of_valuationHasSum_linear (v := (rc.wc : Ω)) (hSig rc.wc) (hD0 _ (mem_adicCompletion_of_mem w _ rc.wc.2)) (by rw [hD1]; simp [hl]) hD2
    obtain ⟨_, hwc⟩ := ne_zero_and_eq_mul_one_add_of_valuation_lt_one hs (hUt hl) σ'.hU
    obtain ⟨i0, hi0⟩ : ∃ i, (rc.wc : Ω) = rc.Sp.boundary p w i := by
      rcases hcoord with ⟨-, h⟩ | ⟨hf, -⟩
      · exact h
      · rw [hl] at hf; exact absurd hf (by decide)
    rw [hwc]
    exact isMonomial_mul_unit_of_refinesStateBoundary hM1' (hsigMH rc.wc (Or.inl ⟨i0, hi0⟩)) (one_add_U_mem_and_valuation_eq_one (σ := σ'.toUniformizationState)).1
      (one_add_U_mem_and_valuation_eq_one (σ := σ'.toUniformizationState)).2
  have hSpbd : ∀ i, IsMonomial d (rc.Sp.boundary p w i) := by
    intro i
    by_cases he : rc.Sp.boundary p w i = (rc.wc : Ω)
    · cases hl : rc.wlog
      · exfalso
        rcases hcoord with ⟨hf, -⟩ | ⟨-, ⟨j, hj⟩ | ⟨j, hj⟩⟩
        · rw [hl] at hf; exact absurd hf (by decide)
        · exact boundary_ne_param rc.Sp i j (he.trans hj)
        · exact boundary_ne_residueCoord rc.Sp i j (he.trans hj)
      · rw [he]; exact hwcM hl
    · have h1 := hfix ⟨_, boundary_mem_ambientSubring rc.Sp i⟩ (Or.inl ⟨i, rfl⟩) he
      have h2 := hsigMH ⟨_, boundary_mem_ambientSubring rc.Sp i⟩ (Or.inl ⟨i, rfl⟩)
      rwa [h1] at h2
  have hSpM : ∀ g, IsMonomialInChart p w rc.Sp g → IsMonomial d g := fun g hg => isMonomial_of_isMonomialInChart d rc.Sp hSpH hSpbd hg
  have hbm : IsMonomial d rc.b := hSpM _ hbM
  have hβ : IsMonomial d (backwardMonomial σ rc β') := by
    by_cases hc : rc.c = 0
    · have : backwardMonomial σ rc β' = rc.b := by simp [backwardMonomial, hk, hc]
      rw [this]; exact hbm
    · have : backwardMonomial σ rc β' = rc.c := by simp [backwardMonomial, hk, hc]
      rw [this]; exact hSpM _ (hcM.resolve_left hc)
  refine ⟨hβ, ?_⟩
  rintro pr ⟨hpr, hnd⟩
  rcases hpr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | ⟨hk0, -⟩ | ⟨hk1, -⟩ | ⟨-, hk2⟩
  · exact ⟨Or.inr (hM1.2 i), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (hSpM _ ⟨_, rfl, hRef.2 i⟩), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (hSpbd i), Or.inr (isMonomial_one d)⟩
  · refine ⟨Or.inr ?_, Or.inr (isMonomial_one d)⟩
    by_cases he : ((rc.Sp.y i : rc.Sp.S) : Ω) = (rc.wc : Ω)
    · cases hl : rc.wlog
      · exact absurd (Or.inl ⟨hk, hl, by rw [he]⟩) hnd
      · rw [he]; exact hwcM hl
    · have h1 := hfix ⟨_, coe_localization_mem_ambientSubring rc.Sp _⟩ (Or.inr ⟨i, rfl⟩) he
      have h2 := hsigMH ⟨_, coe_localization_mem_ambientSubring rc.Sp _⟩ (Or.inr ⟨i, rfl⟩)
      rwa [h1] at h2
  · exact ⟨Or.inr hβ, Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr hβ', Or.inr (isMonomial_one d)⟩
  · exact absurd (hk.symm.trans hk0) (by decide)
  · exact absurd (hk.symm.trans hk1) (by decide)
  · rcases hk2 with rfl | ⟨hl', hl'h, rfl⟩ | ⟨g, hg, rfl⟩
    · exact ⟨Or.inr hbm, hcM.elim Or.inl (fun h => Or.inr (hSpM _ h))⟩
    · obtain ⟨hl, hlh, hlM⟩ := hhl
      have : hl' = hl := Subtype.ext (hl'h.trans hlh.symm)
      subst this
      exact ⟨Or.inr hβ', Or.inr (isMonomial_of_isMonomialInStateChart hM1' hlM)⟩
    · exact ⟨Or.inr (hsigMH g hg), Or.inr (isMonomial_one d)⟩

theorem isMonomial_backwardMonomial_of_isRamifiedStepFull (d : RegularLocalChartData p w κ τ) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} {β' : Ω} (βb : Ω)
    (h : IsRamifiedStepFull p w σ σ' rc) (hM1 : RefinesStateBoundary d σ.toUniformizationState) (hM1' : RefinesStateBoundary d σ'.toUniformizationState) (hβ' : IsMonomial d β') :
    IsMonomial d (backwardMonomial σ rc β') ∧ ∀ pr ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb, IsMonomialPair d pr := by
  obtain ⟨hk, _, hSpR, _, _, _, hRef, _, _, hcM', _, _, _, hζ1, _, _, _, _, _, hUc, _, _, _, _, _, _, _, _, _, _,
    S1, hS1, _, ⟨hrange, hyrange⟩, hSpbd', hF, hT⟩ := h
  have hcM := hcM'.1
  have hSpH : ∀ f ∈ rc.Sp.ambientSubring, f ∈ adicCompletion w d.R.toSubring := fun f hf => hM1'.1 (hSpR hf)
  have hSpbd : ∀ i, IsMonomial d (rc.Sp.boundary p w i) := fun i =>
    isMonomialInCompletion_of_adicCompletion_subset w _ (regularLocalChartData_valuation_le_one d) _ (regularLocalChartData_boundaryCoord_ne_zero d) σ'.centerSubring (σ'.ch.boundary p w) hM1'.1 hM1'.2 (hSpbd' i)
  have hSpM : ∀ g, IsMonomialInChart p w rc.Sp g → IsMonomial d g := fun g hg => isMonomial_of_isMonomialInChart d rc.Sp hSpH hSpbd hg
  have hζR : rc.ζ ∈ σ'.centerSubring := by
    cases hfo : rc.fold
    · obtain ⟨_, hc2R, _, _, _, _, _, _, _, _, hU'⟩ := hF hfo
      have : rc.ζ = σ'.U + rc.c2 := by rw [hU']; ring
      rw [this]; exact Subring.add_mem _ (U_mem_centerRing _) (mem_of_mem_chart_ambientSubring hc2R)
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hζR, _, _, _, _⟩ := hT hfo
      exact mem_of_mem_chart_ambientSubring hζR
  have hζM : IsMonomial d rc.ζ := by simpa using isMonomial_mul_unit_of_refinesStateBoundary hM1' (isMonomial_one d) hζR hζ1
  have hS1p : rc.fold = true → ∃ S1p : CoordinateChart p w rc.κ1 rc.l1, rc.S1p = some S1p ∧ RefinesMonomially p w S1 S1p ∧
      (∀ f ∈ S1p.ambientSubring, f ∈ adicCompletion w d.R.toSubring) ∧ ∀ i, IsMonomial d (S1p.boundary p w i) := by
    intro hfo
    obtain ⟨S1p, hS1p, hRef1, _, _, _, _, _, _, hw1S, hHA1, _, _, _, hSig1, _, _, _, _, _, hS1pR, _, _, _, hUt, _, _, _, hsbd, _, _⟩ := hT hfo
    refine ⟨S1p, hS1p, hRef1, fun f hf => hM1'.1 (hS1pR hf), fun i => ?_⟩
    obtain ⟨hD0, -, -, hcoord, hDj, hD1, hD2⟩ := hHA1
    by_cases he : S1p.boundary p w i = rc.w1
    · cases hl : rc.w1log
      · exfalso
        rcases hcoord with ⟨hf, -⟩ | ⟨-, ⟨j, hj⟩ | ⟨j, hj⟩⟩
        · rw [hl] at hf; exact absurd hf (by decide)
        · exact boundary_ne_param S1p i j (he.trans hj)
        · exact boundary_ne_residueCoord S1p i j (he.trans hj)
      · have hs := eq_add_mul_of_valuationHasSum_linear (v := rc.w1) (hSig1 _ hw1S) (hD0 _ (mem_adicCompletion_of_mem w _ hw1S)) (by rw [hD1]; simp [hl]) hD2
        obtain ⟨_, hwc⟩ := ne_zero_and_eq_mul_one_add_of_valuation_lt_one hs (hUt hl) σ'.hU
        rw [he, hwc]
        have h2 := isMonomial_of_isMonomialInStateChart hM1' (hsbd i)
        rw [he] at h2
        exact isMonomial_mul_unit_of_refinesStateBoundary hM1' h2 (one_add_U_mem_and_valuation_eq_one (σ := σ'.toUniformizationState)).1 (one_add_U_mem_and_valuation_eq_one (σ := σ'.toUniformizationState)).2
    · have hfix := eq_of_valuationHasSum_const_term (hSig1 _ (boundary_mem_ambientSubring S1p i)) (hD0 _ (mem_adicCompletion_of_mem w _ (boundary_mem_ambientSubring S1p i)))
        (fun j hj => hDj j hj _ he (Or.inl ⟨i, rfl⟩))
      have h2 := isMonomial_of_isMonomialInStateChart hM1' (hsbd i)
      rwa [hfix] at h2
  have hS1bd : ∀ i, IsMonomial d (S1.boundary p w i) := by
    intro i
    cases hfo : rc.fold
    · obtain ⟨_, _, _, _, _, _, _, hb, _, _, _⟩ := hF hfo
      exact isMonomial_of_isMonomialInStateChart hM1' (hb i)
    · obtain ⟨S1p, -, hRef1, hH, hbd⟩ := hS1p hfo
      exact isMonomial_of_isMonomialInChart d S1p hH hbd ⟨_, rfl, hRef1.1.2.2 i⟩
  have hS1y : ∀ j, IsMonomial d ((S1.y j : S1.S) : Ω) := by
    intro j
    cases hfo : rc.fold
    · obtain ⟨_, _, _, _, _, _, _, _, hy, _, _⟩ := hF hfo
      exact isMonomial_of_isMonomialInStateChart hM1' (hy j)
    · obtain ⟨S1p, -, hRef1, hH, hbd⟩ := hS1p hfo
      exact isMonomial_of_isMonomialInChart d S1p hH hbd ⟨_, rfl, hRef1.2 j⟩
  have hxn : ∀ k, IsMonomial d (rc.xn k) := by
    intro k
    have hm : rc.xn k ∈ Set.range (S1.boundary p w) := by rw [hrange]; exact ⟨k, rfl⟩
    obtain ⟨i, hi⟩ := hm
    rw [← hi]; exact hS1bd i
  have hUcM : IsMonomial d (σ.U - rc.c) := by
    obtain ⟨A, B, -, hA⟩ := hUc
    rw [hA]; exact isMonomial_mul d (isMonomial_prod_pow d _ hxn A) (isMonomial_zpow d hζM B)
  have hβ : IsMonomial d (backwardMonomial σ rc β') := by
    by_cases hc : rc.c = 0
    · have : backwardMonomial σ rc β' = σ.U := by simp [backwardMonomial, hk, hc]
      rw [this]; simpa [hc] using hUcM
    · have : backwardMonomial σ rc β' = rc.c := by simp [backwardMonomial, hk, hc]
      rw [this]; exact hSpM _ (hcM.resolve_left hc)
  refine ⟨hβ, ?_⟩
  rintro pr ⟨hpr, hnd⟩
  rcases hpr with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | ⟨hk0, -⟩ | ⟨-, hk1⟩ | ⟨hk2, -⟩
  · exact ⟨Or.inr (hM1.2 i), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (hSpM _ ⟨_, rfl, hRef.2 i⟩), Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr (hSpbd i), Or.inr (isMonomial_one d)⟩
  · have hm : ((rc.Sp.y i : rc.Sp.S) : Ω) ∈ Set.range (fun j => ((S1.y j : S1.S) : Ω)) := by
      rw [hyrange]; exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hm
    refine ⟨Or.inr ?_, Or.inr (isMonomial_one d)⟩
    rw [← hj]; exact hS1y j
  · exact ⟨Or.inr hβ, Or.inr (isMonomial_one d)⟩
  · exact ⟨Or.inr hβ', Or.inr (isMonomial_one d)⟩
  · exact absurd (hk.symm.trans hk0) (by decide)
  · rcases hk1 with rfl | ⟨S1', hS1', hcases⟩
    · exact ⟨Or.inr hUcM, hcM.elim Or.inl (fun h => Or.inr (hSpM _ h))⟩
    · have := Option.some.inj (hS1.symm.trans hS1')
      subst this
      rcases hcases with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨hfo, rfl | ⟨S1p', hS1p', ⟨i, rfl⟩ | ⟨i, rfl⟩⟩⟩
      · exact ⟨Or.inr (hS1bd i), Or.inr (isMonomial_one d)⟩
      · exact ⟨Or.inr (hS1y j), Or.inr (isMonomial_one d)⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh⟩ := hT hfo
        exact ⟨Or.inr hβ', Or.inr (isMonomial_of_isMonomialInStateChart hM1' hsh)⟩
      · obtain ⟨S1p, hS1p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsbd, _, _⟩ := hT hfo
        have := Option.some.inj (hS1p.symm.trans hS1p')
        subst this
        exact ⟨Or.inr (isMonomial_of_isMonomialInStateChart hM1' (hsbd i)), Or.inr (isMonomial_one d)⟩
      · obtain ⟨S1p, hS1p, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsy, _⟩ := hT hfo
        have := Option.some.inj (hS1p.symm.trans hS1p')
        subst this
        exact ⟨Or.inr (isMonomial_of_isMonomialInStateChart hM1' (hsy i)), Or.inr (isMonomial_one d)⟩
  · exact absurd (hk.symm.trans hk2) (by decide)

end MonomialElements
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace MonomialElements
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ClosedBallIdeal Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
variable {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω}

theorem U_ne_zero (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) : σ.U ≠ 0 := fun h0 => σ.Utr (h0 ▸ isAlgebraic_zero)

theorem div_boundaryProd_mem_adicCompletion_of_eq_add (d : RegularLocalChartData p w κ τ) {t s U' β' : Ω} (ht : t = s + U') (hβ0 : β' ≠ 0)
    (hs : s / 1 / d.boundaryProd ∈ adicCompletion w d.R.toSubring) (hU : U' / β' ∈ adicCompletion w d.R.toSubring)
    (hβ : β' / 1 / d.boundaryProd ∈ adicCompletion w d.R.toSubring) : t / 1 / d.boundaryProd ∈ adicCompletion w d.R.toSubring := by
  have e : t / 1 / d.boundaryProd = s / 1 / d.boundaryProd + U' / β' * (β' / 1 / d.boundaryProd) := by
    rw [ht]; field_simp
  rw [e]
  exact add_mem_adicCompletion w _ hs (mul_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) hU hβ)

theorem exchangeCoord_mem_adicCompletion_of_isExchangeStepFull (d : RegularLocalChartData p w κ τ) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} {β' βb : Ω}
    (h : IsExchangeStepFull p w σ σ' rc) (hl : rc.wlog = false) (hM1' : RefinesStateBoundary d σ'.toUniformizationState) (hM3 : IsMonomialFactorOfU d σ'.toUniformizationState β')
    (hβ1 : QuotientsOfPairsIntegral d {(β', 1)}) (hNP : QuotientsOfPairsIntegral d (namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb)) :
    (w (rc.wc : Ω) ≤ w 1 → (rc.wc : Ω) / 1 ∈ adicCompletion w d.R.toSubring) ∧
      (w (rc.wc : Ω) < w 1 → (rc.wc : Ω) / 1 / d.boundaryProd ∈ adicCompletion w d.R.toSubring) := by
  obtain ⟨hk, _, hSpR, _, _, _, _, _, _, _, _, _, _, _, hHA, hL⟩ := h
  obtain ⟨_, _, _, hSig, _, _, _, _, _, hUf, _⟩ := hL
  obtain ⟨hD0, -, -, hcoord, -, hD1, hD2⟩ := hHA
  have hwcH : (rc.wc : Ω) ∈ adicCompletion w d.R.toSubring := hM1'.1 (hSpR rc.wc.2)
  refine ⟨fun _ => by simpa using hwcH, fun hlt => ?_⟩
  have hs := eq_add_mul_of_valuationHasSum_linear (v := (1 : Ω)) (hSig rc.wc) (hD0 _ (mem_adicCompletion_of_mem w _ rc.wc.2)) (by rw [hD1]; simp [hl]) hD2
  have hU' := hUf hl
  have hne : rc.sig rc.wc ≠ (rc.wc : Ω) := by
    intro he; apply U_ne_zero σ'; rw [hU', he, sub_self]
  obtain ⟨j, hj⟩ : ∃ j, (rc.wc : Ω) = ((rc.Sp.y j : rc.Sp.S) : Ω) := by
    rcases hcoord with ⟨hf, -⟩ | ⟨-, hy | ⟨j, hj⟩⟩
    · rw [hl] at hf; exact absurd hf (by decide)
    · exact hy
    · rw [hj, valuation_residueCoord_eq_one, map_one] at hlt; exact absurd hlt (lt_irrefl _)
  have hmem : (rc.sig rc.wc, (1 : Ω)) ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb := by
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, Or.inr (Or.inr
      ⟨rc.wc, Or.inr ⟨j, hj⟩, rfl⟩)⟩))))))), ?_⟩
    rintro (⟨-, -, he⟩ | ⟨hk1, -⟩)
    · exact hne (Prod.ext_iff.1 he).1
    · exact absurd (hk.symm.trans hk1) (by decide)
  have hwU : w σ'.U < 1 := σ'.hU
  have hws : w (rc.sig rc.wc) < w 1 := by
    rw [map_one]
    have e : rc.sig rc.wc = (rc.wc : Ω) - σ'.U := by rw [hU']; ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans_lt (max_lt (by simpa using hlt) hwU)
  have hsμ := (hNP _ hmem one_ne_zero).2 hws
  obtain ⟨hβM, hβw, hUβ⟩ := hM3
  have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ (regularLocalChartData_boundaryCoord_ne_zero d) hβM
  have hβμ := (hβ1 (β', 1) rfl one_ne_zero).2 (by rw [hβw, map_one]; exact hwU)
  exact div_boundaryProd_mem_adicCompletion_of_eq_add d (by rw [hU']; ring) hβ0 hsμ hUβ hβμ

theorem foldedExchangeCoord_mem_adicCompletion_of_isRamifiedStepFull (d : RegularLocalChartData p w κ τ) {σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ} {rc : StepRecord p w σ.toUniformizationState} {β' βb : Ω}
    (h : IsRamifiedStepFull p w σ σ' rc) (hfo : rc.fold = true) (hl : rc.w1log = false) (hM1' : RefinesStateBoundary d σ'.toUniformizationState)
    (hM3 : IsMonomialFactorOfU d σ'.toUniformizationState β')
    (hβ1 : QuotientsOfPairsIntegral d {(β', 1)}) (hNP : QuotientsOfPairsIntegral d (namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb)) :
    (w rc.w1 ≤ w 1 → rc.w1 / 1 ∈ adicCompletion w d.R.toSubring) ∧
      (w rc.w1 < w 1 → rc.w1 / 1 / d.boundaryProd ∈ adicCompletion w d.R.toSubring) := by
  obtain ⟨hk, _, hSpR, _, _, _, hRef, _, _, hcM, _, _, _, hζ1, _, _, _, _, _, hUc, _, _, _, _, _, _, _, _, _, _,
    S1, hS1, _, hrange, hSpbd', hF, hT⟩ := h
  obtain ⟨S1p, hS1p, _, _, _, _, _, _, _, hw1S, hHA1, _, _, _, hSig1, _, _, _, _, _, _, _, _, hUf, _, himg, _, _, _, _, _⟩ := hT hfo
  obtain ⟨hD0, -, -, hcoord, -, hD1, hD2⟩ := hHA1
  have hs := eq_add_mul_of_valuationHasSum_linear (v := (1 : Ω)) (hSig1 _ hw1S) (hD0 _ (mem_adicCompletion_of_mem w _ hw1S)) (by rw [hD1]; simp [hl]) hD2
  have hU' := hUf hl
  have hne : rc.sig1 rc.w1 ≠ rc.w1 := by
    intro he; apply U_ne_zero σ'; rw [hU', he, sub_self]
  have hsH : rc.sig1 rc.w1 ∈ adicCompletion w d.R.toSubring := mem_adicCompletion_of_mem_chart_ambientSubring hM1' (himg ⟨rc.w1, hw1S, rfl⟩)
  have hUH : σ'.U ∈ adicCompletion w d.R.toSubring := mem_adicCompletion_of_mem_centerRing hM1' (U_mem_centerRing _)
  have e1 : rc.w1 = rc.sig1 rc.w1 + σ'.U := by rw [hU']; ring
  refine ⟨fun _ => by rw [div_one, e1]; exact add_mem_adicCompletion w _ hsH hUH, fun hlt => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, rc.w1 = ((S1p.y j : S1p.S) : Ω) := by
    rcases hcoord with ⟨hf, -⟩ | ⟨-, hy | ⟨j, hj⟩⟩
    · rw [hl] at hf; exact absurd hf (by decide)
    · exact hy
    · rw [hj, valuation_residueCoord_eq_one, map_one] at hlt; exact absurd hlt (lt_irrefl _)
  have hmem : (rc.sig1 rc.w1, (1 : Ω)) ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb := by
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, Or.inr ⟨S1, hS1,
      Or.inr (Or.inr ⟨hfo, Or.inr ⟨S1p, hS1p, Or.inr ⟨j, by rw [hj]⟩⟩⟩)⟩⟩))))))), ?_⟩
    rintro (⟨hk2, -⟩ | ⟨-, -, -, he⟩)
    · exact absurd (hk.symm.trans hk2) (by decide)
    · exact hne (Prod.ext_iff.1 he).1
  have hwU : w σ'.U < 1 := σ'.hU
  have hws : w (rc.sig1 rc.w1) < w 1 := by
    rw [map_one]
    have e : rc.sig1 rc.w1 = rc.w1 - σ'.U := by rw [hU']; ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans_lt (max_lt (by simpa using hlt) hwU)
  have hsμ := (hNP _ hmem one_ne_zero).2 hws
  obtain ⟨hβM, hβw, hUβ⟩ := hM3
  have hβ0 : β' ≠ 0 := ne_zero_of_isMonomialInCompletion w _ _ (regularLocalChartData_boundaryCoord_ne_zero d) hβM
  have hβμ := (hβ1 (β', 1) rfl one_ne_zero).2 (by rw [hβw, map_one]; exact hwU)
  exact div_boundaryProd_mem_adicCompletion_of_eq_add d e1 hβ0 hsμ hUβ hβμ

end MonomialElements
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def StepPairsOkOfNamedPairsAndBackwardPairOk : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ σ' : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState),
    IsStepFull p w σ σ' rc → ∀ (κ : Subfield Ω) (N : ℕ) (τ : Fin N → Ω) (d : RegularLocalChartData p w κ τ) (β' βb : Ω),
      RefinesStateBoundary d σ.toUniformizationState → RefinesStateBoundary d σ'.toUniformizationState → IsMonomialFactorOfU d σ'.toUniformizationState β' → QuotientsOfPairsIntegral d {(β', 1)} →
      QuotientsOfPairsIntegral d (namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb) →
      QuotientsOfPairsIntegral d (stepPairsFull p w σ rc (backwardMonomial σ rc β') β' βb)

variable {p}

theorem namedStepPairs_monomial : NamedStepPairsMonomial.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hrel κ N τ d β' βb hM1 hM1' hβ'
  rcases hrel with h | h | h | h
  · exact MonomialElements.isMonomial_backwardMonomial_of_isRecentreStepFull d βb h hM1 hM1' hβ'
  · exact MonomialElements.namedStepPairs_isMonomialPair_of_isAdjoinRootStep d βb h hM1 hM1' hβ'
  · exact MonomialElements.isMonomial_backwardMonomial_of_isRamifiedStepFull d βb h hM1 hM1' hβ'
  · exact MonomialElements.namedStepPairs_isMonomialPair_of_isExchangeStepFull d βb h hM1 hM1' hβ'

theorem stepPairsOk_of_namedPairs_of_backwardPairOk : StepPairsOkOfNamedPairsAndBackwardPairOk.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE hF σ σ' rc hrel κ N τ d β' βb hM1 hM1' hM3 hβ1 hNP pr hpr
  by_cases hd : pr ∈ namedStepPairs p w σ rc (backwardMonomial σ rc β') β' βb
  · exact hNP pr hd
  · have hdrop : (rc.kind = 2 ∧ rc.wlog = false ∧ pr = (((rc.wc : rc.Sp.ambientSubring) : Ω), 1)) ∨
        (rc.kind = 1 ∧ rc.fold = true ∧ rc.w1log = false ∧ pr = (rc.w1, 1)) := by
      by_contra hnd; exact hd ⟨hpr, hnd⟩
    rcases hdrop with ⟨hk, hl, rfl⟩ | ⟨hk, hfo, hl, rfl⟩
    · have h34 : IsExchangeStepFull p w σ σ' rc := by
        rcases hrel with h | h | h | h
        · exact absurd (hk.symm.trans h.1) (by decide)
        · exact absurd (hk.symm.trans h.1) (by decide)
        · exact absurd (hk.symm.trans h.1) (by decide)
        · exact h
      intro _
      exact MonomialElements.exchangeCoord_mem_adicCompletion_of_isExchangeStepFull d h34 hl hM1' hM3 hβ1 hNP
    · have hRamifiedStepFull : IsRamifiedStepFull p w σ σ' rc := by
        rcases hrel with h | h | h | h
        · exact absurd (hk.symm.trans h.1) (by decide)
        · exact absurd (hk.symm.trans h.1) (by decide)
        · exact h
        · exact absurd (hk.symm.trans h.1) (by decide)
      intro _
      exact MonomialElements.foldedExchangeCoord_mem_adicCompletion_of_isRamifiedStepFull d hRamifiedStepFull hfo hl hM1' hM3 hβ1 hNP

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
