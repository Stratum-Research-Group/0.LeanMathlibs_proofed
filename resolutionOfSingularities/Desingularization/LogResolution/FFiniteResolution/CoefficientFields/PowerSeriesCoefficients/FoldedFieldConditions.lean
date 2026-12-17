import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedNextChart
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeFieldConditions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AbsoluteCoordinatesPIndependence
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem nextField_subset_of_generators_subset (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (T : Subfield Ω)
    (hk : ((nextGround σ rc : Subfield Ω) : Set Ω) ⊆ T) (hg : nextFieldGenerators σ rc ⊆ T) : ∀ x ∈ nextField σ rc, x ∈ T := by
  intro x hx
  have hx' : x ∈ ((nextField σ rc : IntermediateField (nextGround σ rc) Ω) : Set Ω) := hx
  rw [nextField, coe_adjoin_eq_closure_union] at hx'
  exact (Subfield.closure_le.2 (Set.union_subset hk hg)) hx'

theorem nextFieldGenerators_of_not_folded (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = false) :
    nextFieldGenerators σ rc = (rc.κS : Set Ω) ∪ Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)) := by
  rw [nextFieldGenerators, if_neg (by simp [hf])]

theorem nextCoord_eq_ramifiedUnit_sub_foldCenter (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = false) :
    nextCoord σ rc = rc.ζ - rc.c2 := by
  rw [nextCoord, if_neg (by simp [hf])]

theorem mem_nextField_of_mem_nextFieldGenerators (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) {x : Ω} (hx : x ∈ nextFieldGenerators σ rc) :
    x ∈ nextField σ rc :=
  IntermediateField.subset_adjoin _ _ hx

theorem mem_nextField_of_mem_foldBaseField (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) (hf : rc.fold = false)
    (hl1 : (rc.l1 : Set Ω) = (IntermediateField.adjoin rc.κ1 ((rc.κS : Set Ω) ∪ Set.range rc.xn ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) : Set Ω)) {x : Ω} (hx : x ∈ rc.l1) : x ∈ nextField σ rc := by
  have h1 : x ∈ (rc.l1 : Set Ω) := hx
  rw [hl1, coe_adjoin_eq_closure_union] at h1
  show x ∈ ((nextField σ rc : IntermediateField (nextGround σ rc) Ω) : Set Ω)
  rw [nextField, coe_adjoin_eq_closure_union, nextGround_eq_of_not_folded σ rc hf, nextFieldGenerators_of_not_folded σ rc hf]
  exact h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem nextField_le_and_nextCoord_mem_of_not_folded (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = false) (T : Subfield Ω)
    (hl : ∀ x ∈ σ.l, x ∈ T) (hU : σ.U ∈ T) (hhat : adicCompletion w rc.Sp.ambientSubring ⊆ T) :
    (∀ x ∈ nextField σ.toUniformizationState rc, x ∈ T) ∧ nextCoord σ.toUniformizationState rc ∈ T ∧ rc.ζ ∈ T := by
  obtain ⟨-, -, -, -, -, hc, -, -, -, -, ⟨ν, hζ⟩, -, -, hxn, -, -, hκS, -, -, hκ1S, -, -, -, -, -, hl1, S1, -, -, -,
    hfib, -⟩ := hC
  have hSp : ∀ g ∈ rc.Sp.ambientSubring, g ∈ T := fun g hg => hhat (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ hg)
  have hbd : ∀ i, rc.Sp.boundary p w i ∈ T := fun i => hSp _ (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeStepMonomialClosure.boundary_mem_ambientSubring rc.Sp i)
  have hUc : σ.U - rc.c ∈ T := sub_mem hU (hl _ hc)
  have hx : ∀ k, rc.xn k ∈ T := by
    intro k
    obtain ⟨e, b, hk⟩ := hxn k
    rw [hk]
    exact mul_mem (prod_mem fun i _ => zpow_mem (hbd i) _) (zpow_mem hUc _)
  have hy : ∀ i, ((rc.Sp.y i : rc.Sp.S) : Ω) ∈ T := fun i => hSp _ (Subalgebra.mem_map.2 ⟨_, (rc.Sp.y i).2, rfl⟩)
  have hS : ∀ x ∈ rc.κS, x ∈ T := fun x hx => hhat (hκS x hx)
  have hl33 : ∀ x ∈ nextField σ.toUniformizationState rc, x ∈ T := by
    apply nextField_subset_of_generators_subset
    · rw [nextGround_eq_of_not_folded σ.toUniformizationState rc hf]
      exact fun x hx => hS x (hκ1S hx)
    · rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]
      rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
      · exact hS x hx
      · exact hx k
      · exact hy i
  have hζT : rc.ζ ∈ T := by
    rw [hζ]
    exact div_mem (pow_mem hUc _) (prod_mem fun i _ => zpow_mem (hbd i) _)
  refine ⟨hl33, ?_, hζT⟩
  rw [nextCoord_eq_ramifiedUnit_sub_foldCenter σ.toUniformizationState rc hf]
  exact sub_mem hζT (hl33 _ (mem_nextField_of_mem_foldBaseField σ.toUniformizationState rc hf hl1 (hfib hf).1))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem rationalRank_pos {κ : Subfield Ω} (L : IntermediateField κ Ω) (hv : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    0 < Desingularization.rationalRank (Desingularization.restrict w L) := by
  obtain ⟨x, hx0, hx1⟩ := hv.2.2
  have hmem : 1 ∈ {m | ∃ x : Fin m → L, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) x} := by
    refine ⟨fun _ => x, fun _ h => hx0 (by rw [show x = 0 from h, map_zero]), fun a ha => ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    rw [Fin.prod_univ_one] at ha
    show a 0 = 0
    exact (zpow_eq_one_iff_right₀ (by positivity) hx1).1 ha
  unfold Desingularization.rationalRank
  exact lt_of_lt_of_le one_pos (le_csSup (ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card κ L hv) hmem)

theorem U_mem_of_nextField_sup_nextCoord_le (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = false) (T : Subfield Ω)
    (hL : ∀ x ∈ (nextField σ.toUniformizationState rc ⊔ (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ :
      IntermediateField (nextGround σ.toUniformizationState rc) Ω), x ∈ T) (hc : rc.c ∈ T) : σ.U ∈ T := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨A, B, -, hUc⟩, -, -, -, -, -, -, -, -, -, hl1, S1, -, -, -,
    hfib, -⟩ := hC
  have hl33 : ∀ x ∈ nextField σ.toUniformizationState rc, x ∈ T := fun x hx =>
    hL x ((le_sup_left : nextField σ.toUniformizationState rc ≤ _) hx)
  have hU' : nextCoord σ.toUniformizationState rc ∈ T := hL _ ((le_sup_right : (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ ≤ _)
    (IntermediateField.mem_adjoin_simple_self _ _))
  have hζ : rc.ζ ∈ T := by
    have e : rc.ζ = nextCoord σ.toUniformizationState rc + rc.c2 := by rw [nextCoord_eq_ramifiedUnit_sub_foldCenter σ.toUniformizationState rc hf]; ring
    rw [e]
    exact add_mem hU' (hl33 _ (mem_nextField_of_mem_foldBaseField σ.toUniformizationState rc hf hl1 (hfib hf).1))
  have hx : ∀ k, rc.xn k ∈ T := fun k =>
    hl33 _ (mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inr ⟨k, rfl⟩)))
  have e : σ.U = rc.c + (∏ k, rc.xn k ^ A k) * rc.ζ ^ B := by rw [← hUc]; ring
  rw [e]
  exact add_mem hc (mul_mem (prod_mem fun k _ => pow_mem (hx k) _) (zpow_mem hζ _))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem trdeg_nextField_add_one_eq (hΩ : ThickLocalUniformization.IsCompleteValuation w) (K0 : Subfield Ω) (hK0 : (K0 : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (φ : σ.κ ≃+* nextGround σ.toUniformizationState rc)
    (hvff : Desingularization.IsRankOneFunctionFieldValuation (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)))
    {n m : ℕ} (hn : PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w K0) n) (hm : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc).toSubfield m)
    (hmn : m + 1 = n) :
    Algebra.trdeg (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) + 1 = (n₀ : Cardinal) := by
  classical
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hFp : PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w K0) (e + d + 1) := by
    set F := valuationClosure w K0
    have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
      (mem_valuationClosure w).2 fun ε hε => by
        obtain ⟨c, hc, h⟩ := hx ε hε
        exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
    have hlF : σ.l.toSubfield ≤ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
    have hUF : σ.U ∈ F := hmemF _ σ.Uin
    set K : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯
    let FI : IntermediateField σ.κ Ω := F.toIntermediateField fun x => hlF (σ.l.algebraMap_mem x)
    have hKF : K ≤ FI := sup_le (fun x hx => hlF hx) (IntermediateField.adjoin_simple_le_iff.2 hUF)
    have hFK : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K, w (x - g) < ε := by
      intro x hx ε hε
      obtain ⟨c, hc, h1⟩ := (mem_valuationClosure w).1 hx (ε / 2) (half_pos hε)
      have hc' : c ∈ K₀ := by rw [← hK0]; exact hc
      obtain ⟨g, hg, h2⟩ := σ.dense c hc' (ε / 2) (half_pos hε)
      refine ⟨g, hg, ?_⟩
      rw [show x - g = (x - c) + (c - g) by ring]
      exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1.trans (half_lt_self hε)) (h2.trans (half_lt_self hε)))
    have hfK : Algebra.EssFiniteType σ.κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup σ.vff.1 σ.U
    have hKd : Algebra.trdeg σ.κ K = (d + 1 : ℕ) := by
      rw [Desingularization.LogResolution.LocalMonomialization.trdeg_sup_adjoin_of_transcendental σ.Utr, hd]; norm_cast
    have hKp : PBasisAndFrobeniusFiniteness.HasPDegree p K (e + (d + 1)) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ K e (d + 1) he hKd
    obtain ⟨m', hm'le, hm'⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeLeOfDense_of_prime p Ω w hΩ K.toSubfield F (fun x hx => hKF hx)
      (isClosedForValuation_valuationClosure w K0) (fun x hx ε hε => hFK x hx ε hε) (e + (d + 1)) hKp
    have hle := GaussNormRoots.le_of_hasPDegree_of_dense w K.toSubfield F (fun x hx => hKF hx) (fun x hx ε hε => hFK x hx ε hε)
      σ.thickU hKp hm'
    have hm : m' = e + d + 1 := by omega
    rw [← hm]; exact hm'
  have : Algebra.EssFiniteType (nextGround σ.toUniformizationState rc) (nextField σ.toUniformizationState rc) := hvff.1
  have : CharP (nextGround σ.toUniformizationState rc) p :=
    (nextGround σ.toUniformizationState rc).subtype.charP (nextGround σ.toUniformizationState rc).subtype.injective p
  have : CharP (nextField σ.toUniformizationState rc) p :=
    (algebraMap (nextField σ.toUniformizationState rc) Ω).charP (algebraMap (nextField σ.toUniformizationState rc) Ω).injective p
  have : CharP (valuationClosure w K0) p := (valuationClosure w K0).subtype.charP (valuationClosure w K0).subtype.injective p
  have hke : PBasisAndFrobeniusFiniteness.HasPDegree p (nextGround σ.toUniformizationState rc) e := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv φ he
  obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat (nextField σ.toUniformizationState rc)
  have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc) (e + d') :=
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e d' hke hd'
  have hnn := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p (valuationClosure w K0)
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ hn)).2 _ _ hn hFp
  have hm2 : m = e + d := by omega
  have h2 : PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc) (e + d) := hm2 ▸ hm
  have heq := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p (nextField σ.toUniformizationState rc)
    (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ h1)).2 _ _ h1 h2
  have hdd : d' = d := by omega
  rw [hd', hdd]
  have htr := σ.trdeg
  rw [hd] at htr
  exact htr

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

def MemClosureAdjoin (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  ∀ x ∈ σ.l, x ∈ valuationClosure w (nextField σ rc ⊔ (nextGround σ rc)⟮nextCoord σ rc⟯ : IntermediateField (nextGround σ rc) Ω).toSubfield

variable (p) in
def PDegreeDrops (σ : UniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ) : Prop :=
  ∀ F : Subfield Ω, (F : Set Ω) = K₀ → ∃ n m : ℕ, PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w F) n ∧
    PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ rc).toSubfield m ∧ m + 1 ≤ n

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem rationalRank_add_numParams_add_numResidueCoords_le (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (S : CoordinateChart p w σ.κ σ.l) {e d : ℕ}
    (hl : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d)) : Desingularization.rationalRank (Desingularization.restrict w σ.l) + S.c + S.s ≤ e + d := by
  have hCP := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff S
  obtain ⟨t', ht'⟩ := hl
  have hsp := (linearIndependent_pMonomial_and_spans_of_isPBasis σ.l.toSubfield t' ht').2
  have hi := AbsoluteCoordinatePBasis.linearIndependent_pMonomial_absoluteCoords S hCP
  have hmon : ∀ I, pMonomial (p := p) (S.absoluteCoords p w) I ∈ σ.l.toSubfield := fun I =>
    prod_mem fun i _ => pow_mem (ExchangeFieldConditions.mem_of_mem_ambientSubring S (AbsoluteCoordinatePBasis.absoluteCoords_mem_ambientSubring S i)) _
  have hc := (card_le_of_linearIndependent_of_mem_span (frobeniusImage p σ.l.toSubfield) _ _ hi (fun I => hsp _ (hmon I))).1
  simp only [Fintype.card_fun, Fintype.card_fin] at hc
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hc

theorem eq_zero_of_valuation_lt_one {K : Subfield Ω} (hK : ∀ x ∈ K, w x ≤ 1) {y : Ω} (hy : y ∈ K) (h : w y < 1) : y = 0 := by
  by_contra h0
  have h1 := hK _ (inv_mem hy)
  rw [map_inv₀] at h1
  have hpos : 0 < w y := (Valuation.pos_iff w).2 h0
  have : 1 ≤ w y := by
    rw [inv_le_one₀ hpos] at h1
    exact h1
  exact absurd h (not_lt.2 this)

theorem exists_pBasis_expansion_residueCoord (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) {x : Ω} (hx : x ∈ rc.κS) :
    ∃ b : (Fin rc.Sp.s → Fin p) → Ω, (∀ I, b I ∈ rc.κS) ∧
      x = ∑ I, (∏ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ^ (I k : ℕ)) * b I ^ p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hκS, hWS, hres, -⟩ := hC
  have hS1 : ∀ g ∈ rc.Sp.ambientSubring, w g ≤ 1 := fun g hg => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.valuation_le_one_of_mem_ambientSubring rc.Sp hg
  have hK1 : ∀ y ∈ rc.κS, w y ≤ 1 := fun y hy => ExchangeFieldConditions.valuation_le_one_of_mem_adicCompletion rc.Sp.ambientSubring hS1 (hκS y hy)
  obtain ⟨r, -, hr⟩ := hκS x hx
  obtain ⟨N, hN⟩ := hr 1 one_pos
  have hxf := hN N le_rfl
  obtain ⟨f, hfS, hf⟩ := Subalgebra.mem_map.1 (r N).2
  obtain ⟨aa, haa⟩ := rc.Sp.resSpan ⟨f, hfS⟩
  have haR : ∀ I, (((aa I : rc.Sp.S) : σ.l) : Ω) ∈ rc.Sp.ambientSubring := fun I =>
    Subalgebra.mem_map.2 ⟨_, (aa I).2, rfl⟩
  have hb : ∀ I, ∃ g ∈ rc.κS, w ((((aa I : rc.Sp.S) : σ.l) : Ω) - g) < 1 := fun I =>
    hres _ (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ (haR I))
  choose b hbS hbl using hb
  refine ⟨b, hbS, ?_⟩
  have hWl : ∀ k, w ((((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω)) ≤ 1 := fun k =>
    hS1 _ (Subalgebra.mem_map.2 ⟨_, (rc.Sp.W k).2, rfl⟩)
  set Y := x - ∑ I, (∏ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ^ (I k : ℕ)) * b I ^ p with hY
  have hYK : Y ∈ rc.κS := sub_mem hx (sum_mem fun I _ => mul_mem (prod_mem fun k _ => pow_mem (hWS k) _)
    (pow_mem (hbS I) _))
  have hf' : ((f : σ.l) : Ω) = ((r N : rc.Sp.ambientSubring) : Ω) := by rw [← hf]; rfl
  have haa' : w (((f : σ.l) : Ω) - ∑ I, (∏ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ^ (I k : ℕ)) *
      (((aa I : rc.Sp.S) : σ.l) : Ω) ^ p) < 1 := by
    have := haa
    simp only [Desingularization.restrict, Valuation.comap_apply, IntermediateField.algebraMap_apply] at this
    push_cast at this
    exact this
  have e : Y = (x - ((r N : rc.Sp.ambientSubring) : Ω)) +
      ((((f : σ.l) : Ω) - ∑ I, (∏ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ^ (I k : ℕ)) *
        (((aa I : rc.Sp.S) : σ.l) : Ω) ^ p) +
      ∑ I, (∏ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ^ (I k : ℕ)) *
        ((((aa I : rc.Sp.S) : σ.l) : Ω) - b I) ^ p) := by
    rw [hY, hf']
    simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    ring
  have hlast : w (∑ I, (∏ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ^ (I k : ℕ)) *
      ((((aa I : rc.Sp.S) : σ.l) : Ω) - b I) ^ p) < 1 := by
    refine Valuation.map_sum_lt w one_ne_zero (fun I _ => ?_)
    rw [map_mul, map_prod, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
      (Finset.prod_le_one₀ (fun _ _ => by positivity) (fun k _ => by rw [map_pow]; exact pow_le_one₀ (by positivity) (hWl k)))) ?_
    exact pow_lt_one₀ (by positivity) (hbl I) hp.out.pos.ne'
  have hYlt : w Y < 1 := by
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt hxf (lt_of_le_of_lt (w.map_add _ _) (max_lt haa' hlast)))
  have := eq_zero_of_valuation_lt_one hK1 hYK hYlt
  rw [hY] at this
  exact sub_eq_zero.1 this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_hasPDegree_nextField_le (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = false) :
    ∃ j0 ≤ Desingularization.rationalRank (Desingularization.restrict w σ.l) + rc.Sp.c + rc.Sp.s, PBasisAndFrobeniusFiniteness.HasPDegree p (nextField σ.toUniformizationState rc).toSubfield j0 := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hWS, -, hκ1S, -⟩ := id hC
  set L : Subfield Ω := (nextField σ.toUniformizationState rc).toSubfield with hL
  let g : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + rc.Sp.c + rc.Sp.s) → Ω :=
    Fin.append (Fin.append rc.xn (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)))
      (fun k => (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω))
  have hSL : ∀ x ∈ rc.κS, x ∈ L := fun x hx =>
    mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inl hx))
  have hxR : ∀ k, rc.xn k ∈ Set.range g := fun k =>
    ⟨Fin.castAdd _ (Fin.castAdd _ k), by simp [g]⟩
  have hyR : ∀ k, ((rc.Sp.y k : rc.Sp.S) : Ω) ∈ Set.range g := fun k =>
    ⟨Fin.castAdd _ (Fin.natAdd _ k), by simp [g]⟩
  have hWR : ∀ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ∈ Set.range g := fun k =>
    ⟨Fin.natAdd _ k, by simp [g]⟩
  have hRL : ∀ z ∈ Set.range g, z ∈ L := by
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i'
      · simp only [g, Fin.append_left]
        exact mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inr ⟨k, rfl⟩))
      · simp only [g, Fin.append_left, Fin.append_right]
        exact mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inr ⟨k, rfl⟩)
    · simp only [g, Fin.append_right]
      exact hSL _ (hWS k)
  have hgL : ∀ i, g i ∈ L := fun i => hRL _ ⟨i, rfl⟩
  have hκS : ∀ y ∈ rc.κS, y ∈ IntermediateField.adjoin (frobeniusImage p L) (Set.range g) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := exists_pBasis_expansion_residueCoord σ j a rc hC hy
    refine sum_mem fun I _ => mul_mem (prod_mem fun k _ => pow_mem (IntermediateField.subset_adjoin _ _ (hWR k)) _) ?_
    exact IntermediateField.algebraMap_mem _ (⟨b I ^ p, pow_mem_frobeniusImage (hSL _ (hb I))⟩ : frobeniusImage p L)
  have hLA : ∀ x ∈ L, x ∈ IntermediateField.adjoin (frobeniusImage p L) (Set.range g) := by
    intro x hx
    have hx' : x ∈ ((nextField σ.toUniformizationState rc : IntermediateField (nextGround σ.toUniformizationState rc) Ω) : Set Ω) := hx
    rw [nextField, coe_adjoin_eq_closure_union, nextGround_eq_of_not_folded σ.toUniformizationState rc hf, nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin (frobeniusImage p L) (Set.range g)).toSubfield)).2 ?_ hx'
    rintro y (hy | ((hy | ⟨k, rfl⟩) | ⟨k, rfl⟩))
    · exact hκS y (hκ1S hy)
    · exact hκS y hy
    · exact IntermediateField.subset_adjoin _ _ (hxR k)
    · exact IntermediateField.subset_adjoin _ _ (hyR k)
  exact exists_hasPDegree_le_of_span L g hgL (fun f hf => mem_span_pMonomial_of_mem_adjoin (frobeniusImage p L) g (fun i => pow_mem_frobeniusImage (hgL i)) f (hLA f hf))

theorem hasPDegree_valuationClosure_add_trdeg (hΩ : ThickLocalUniformization.IsCompleteValuation w) (K0 : Subfield Ω) (hK0 : (K0 : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {e d : ℕ} (he : PBasisAndFrobeniusFiniteness.HasPDegree p σ.κ e) (hd : Algebra.trdeg σ.κ σ.l = d) :
    PBasisAndFrobeniusFiniteness.HasPDegree p (valuationClosure w K0) (e + d + 1) := by
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  set F := valuationClosure w K0
  have hmemF : ∀ x : Ω, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ K₀, w (x - c) < ε) → x ∈ F := fun x hx =>
    (mem_valuationClosure w).2 fun ε hε => by
      obtain ⟨c, hc, h⟩ := hx ε hε
      exact ⟨c, by rw [← SetLike.mem_coe, hK0]; exact hc, h⟩
  have hlF : σ.l.toSubfield ≤ F := fun x hx => hmemF x fun ε hε => σ.inF x hx ε hε
  have hUF : σ.U ∈ F := hmemF _ σ.Uin
  set K : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯
  let FI : IntermediateField σ.κ Ω := F.toIntermediateField fun x => hlF (σ.l.algebraMap_mem x)
  have hKF : K ≤ FI := sup_le (fun x hx => hlF hx) (IntermediateField.adjoin_simple_le_iff.2 hUF)
  have hFK : ∀ x ∈ F, ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ K, w (x - g) < ε := by
    intro x hx ε hε
    obtain ⟨c, hc, h1⟩ := (mem_valuationClosure w).1 hx (ε / 2) (half_pos hε)
    have hc' : c ∈ K₀ := by rw [← hK0]; exact hc
    obtain ⟨g, hg, h2⟩ := σ.dense c hc' (ε / 2) (half_pos hε)
    refine ⟨g, hg, ?_⟩
    rw [show x - g = (x - c) + (c - g) by ring]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt (h1.trans (half_lt_self hε)) (h2.trans (half_lt_self hε)))
  have hfK : Algebra.EssFiniteType σ.κ K := Desingularization.LogResolution.LocalUniformizationCharts.HenselizationInvariance.essFiniteType_sup σ.vff.1 σ.U
  have hKd : Algebra.trdeg σ.κ K = (d + 1 : ℕ) := by
    rw [Desingularization.LogResolution.LocalMonomialization.trdeg_sup_adjoin_of_transcendental σ.Utr, hd]; norm_cast
  have hKp : PBasisAndFrobeniusFiniteness.HasPDegree p K (e + (d + 1)) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ K e (d + 1) he hKd
  obtain ⟨m', hm'le, hm'⟩ := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeLeOfDense_of_prime p Ω w hΩ K.toSubfield F (fun x hx => hKF hx)
    (isClosedForValuation_valuationClosure w K0) (fun x hx ε hε => hFK x hx ε hε) (e + (d + 1)) hKp
  have hle := GaussNormRoots.le_of_hasPDegree_of_dense w K.toSubfield F (fun x hx => hKF hx) (fun x hx ε hε => hFK x hx ε hε)
    σ.thickU hKp hm'
  have hm : m' = e + d + 1 := by omega
  rw [← hm]; exact hm'

theorem pDegreeDrops_of_not_folded (hΩ : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState) (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = false) : PDegreeDrops p σ.toUniformizationState rc := by
  classical
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hl : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ σ.l e d he hd
  have hN := rationalRank_add_numParams_add_numResidueCoords_le σ rc.Sp hl
  obtain ⟨j0, hj0, hp0⟩ := exists_hasPDegree_nextField_le σ j a rc hC hf
  intro F hF
  exact ⟨e + d + 1, j0, hasPDegree_valuationClosure_add_trdeg hΩ F hF σ he hd, hp0, by omega⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem nextFieldConditions_of_memClosureAdjoin (hΩ : ThickLocalUniformization.IsCompleteValuation w) (hK : ∃ F : Subfield Ω, (F : Set Ω) = K₀)
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState) (hH : StepHypotheses σ j a rc)
    (hf : rc.fold = false) (hT : MemClosureAdjoin σ.toUniformizationState rc) :
    HasNextFieldInvariants σ.toUniformizationState rc := by
  have hC : RamifiedStepData p w σ j a rc := hH.2.2.1.1
  have hPDegreeDrops : PDegreeDrops p σ.toUniformizationState rc := pDegreeDrops_of_not_folded hΩ σ j a rc hC hf
  obtain ⟨φ, ρ1, hρ1, hφ, -⟩ := nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2
  have hk := nextGround_eq_of_not_folded σ.toUniformizationState rc hf
  obtain ⟨-, -, -, -, -, hcl, -, -, -, -, -, hxI, hxlt, -, -, -, -, -, hres, -, htv1, -, -, -, ⟨G, hG⟩, -, -, -, -, -, -,
    -⟩ := id hC
  obtain ⟨F, hF⟩ := hK
  subst hF
  have hl : ∀ x ∈ σ.l, x ∈ valuationClosure w F := fun x hx => (mem_valuationClosure w).2 (σ.inF x hx)
  have hU : σ.U ∈ valuationClosure w F := (mem_valuationClosure w).2 σ.Uin
  have hhat : adicCompletion w rc.Sp.ambientSubring ⊆ valuationClosure w F :=
    ExchangeFieldConditions.adicCompletion_subset_valuationClosure F rc.Sp.ambientSubring (fun g hg => hl g (ExchangeFieldConditions.mem_of_mem_ambientSubring rc.Sp hg))
  obtain ⟨hl33, hU33, -⟩ := nextField_le_and_nextCoord_mem_of_not_folded σ j a rc hC hf (valuationClosure w F) hl hU hhat
  set L : IntermediateField (nextGround σ.toUniformizationState rc) Ω :=
    nextField σ.toUniformizationState rc ⊔ (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ with hLdef
  set M : IntermediateField σ.κ Ω := σ.l ⊔ σ.κ⟮σ.U⟯ with hM
  have hkapF : ∀ x : nextGround σ.toUniformizationState rc, algebraMap (nextGround σ.toUniformizationState rc) Ω x ∈ valuationClosure w F := fun x =>
    hl33 _ (IntermediateField.algebraMap_mem _ x)
  have hLF : ∀ x ∈ L, x ∈ valuationClosure w F := by
    have : L ≤ (valuationClosure w F).toIntermediateField hkapF :=
      sup_le (fun x hx => hl33 x hx) (IntermediateField.adjoin_simple_le_iff.2 hU33)
    exact fun x hx => this hx
  have hUL : σ.U ∈ valuationClosure w L.toSubfield :=
    U_mem_of_nextField_sup_nextCoord_le σ j a rc hC hf (valuationClosure w L.toSubfield) (fun x hx => le_valuationClosure w L.toSubfield hx) (hT _ hcl)
  have hκL : ∀ x : σ.κ, algebraMap σ.κ Ω x ∈ valuationClosure w L.toSubfield := fun x =>
    hT _ (IntermediateField.algebraMap_mem σ.l x)
  have hML : ∀ x ∈ M, x ∈ valuationClosure w L.toSubfield := by
    have : M ≤ (valuationClosure w L.toSubfield).toIntermediateField hκL :=
      sup_le (fun x hx => hT x hx) (IntermediateField.adjoin_simple_le_iff.2 hUL)
    exact fun x hx => this hx
  have hMemValuationClosure : ∀ x ∈ F, x ∈ valuationClosure w M.toSubfield := fun x hx => (mem_valuationClosure w).2 (σ.dense x hx)
  have hFL : ∀ x ∈ F, x ∈ valuationClosure w L.toSubfield := fun x hx =>
    ExchangeFieldConditions.mem_valuationClosure_trans M.toSubfield L.toSubfield hML x (hMemValuationClosure x hx)
  have hD : ThickLocalUniformization.InValuationClosure w (F : Set Ω) (L : Set Ω) := fun x hx => (mem_valuationClosure w).1 (hFL x hx)
  have h12 : ThickLocalUniformization.InValuationClosure w (L : Set Ω) (M : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F M.toSubfield hMemValuationClosure x (hLF x hx))
  have h21 : ThickLocalUniformization.InValuationClosure w (M : Set Ω) (L : Set Ω) := fun x hx => (mem_valuationClosure w).1 (hML x hx)
  obtain ⟨n, m, hn, hm, hmn⟩ := hPDegreeDrops F rfl
  set C : Subfield Ω := Subfield.closure (((nextField σ.toUniformizationState rc).toSubfield : Set Ω) ∪ {nextCoord σ.toUniformizationState rc})
    with hCdef
  have hkC : ∀ x : nextGround σ.toUniformizationState rc, algebraMap (nextGround σ.toUniformizationState rc) Ω x ∈ C := fun x =>
    Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ x))
  have hLC : L ≤ C.toIntermediateField hkC :=
    sup_le (fun x hx => Subfield.subset_closure (Or.inl hx))
      (IntermediateField.adjoin_simple_le_iff.2 (Subfield.subset_closure (Or.inr rfl)))
  have hCL : C = L.toSubfield := by
    refine le_antisymm ?_ (fun x hx => hLC hx)
    rw [hCdef, Subfield.closure_le]
    rintro x (hx | hx)
    · exact (le_sup_left : nextField σ.toUniformizationState rc ≤ L) hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact (le_sup_right : (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ ≤ L)
        (IntermediateField.mem_adjoin_simple_self _ _)
  have hFC : ∀ x ∈ F, x ∈ valuationClosure w C := fun x hx => by rw [hCL]; exact hFL x hx
  have hdense : ThickLocalUniformization.InValuationClosure w ((valuationClosure w F : Subfield Ω) : Set Ω) (C : Set Ω) := fun x hx =>
    (mem_valuationClosure w).1 (ExchangeFieldConditions.mem_valuationClosure_trans F C hFC x hx)
  have hlF : (nextField σ.toUniformizationState rc).toSubfield ≤ valuationClosure w F := fun x hx => hl33 x hx
  have hb := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.pDegreeEqAndTranscendentalOfDense_of_prime p Ω w hΩ (nextField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc) n m
    hlF hU33 (isClosedForValuation_valuationClosure w F) hdense hn hm hmn
  have hc := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.thickOfDenseAdjoin_of_prime p Ω w hΩ (nextField σ.toUniformizationState rc).toSubfield (valuationClosure w F) (nextCoord σ.toUniformizationState rc) n m
    hlF hU33 (isClosedForValuation_valuationClosure w F) hdense hn hm hb.1
  rw [← hCdef, hCL] at hc
  have htrans : Transcendental (nextField σ.toUniformizationState rc) (nextCoord σ.toUniformizationState rc) := by
    rintro ⟨q, hq0, hqU⟩
    apply hb.2 (q.map (algebraMap (nextField σ.toUniformizationState rc) Ω))
    · exact (Polynomial.map_ne_zero_iff (algebraMap (nextField σ.toUniformizationState rc) Ω).injective).2 hq0
    · intro i ε hε
      refine ⟨((q.coeff i : nextField σ.toUniformizationState rc) : Ω), (q.coeff i).2, ?_⟩
      rw [Polynomial.coeff_map]
      simpa using hε
    · rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hqU
  have hxL : ∀ k, rc.xn k ∈ nextField σ.toUniformizationState rc := fun k =>
    mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inr ⟨k, rfl⟩))
  have hSL : ∀ x ∈ rc.κS, x ∈ nextField σ.toUniformizationState rc := fun x hx =>
    mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inl hx))
  have hyL : ∀ i, ((rc.Sp.y i : rc.Sp.S) : Ω) ∈ nextField σ.toUniformizationState rc := fun i =>
    mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inr ⟨i, rfl⟩)
  have hvM : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w M) := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.isRankOneFunctionFieldValuation_sup_adjoin w σ.κ σ.l σ.U σ.vff
  have hd : ThickLocalUniformization.InValuationClosure w ((nextField σ.toUniformizationState rc : IntermediateField (nextGround σ.toUniformizationState rc) Ω) : Set Ω)
      (M : Set Ω) := fun x hx => h12 x ((le_sup_left : nextField σ.toUniformizationState rc ≤ L) hx)
  have hrr : Desingularization.rationalRank (Desingularization.restrict w (nextField σ.toUniformizationState rc)) = r₀ := by
    have hbM := ExchangeFieldConditions.bddAbove_multiplicativelyIndependentValues_card σ.κ M hvM
    have hsub : {m | ∃ x : Fin m → nextField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (nextField σ.toUniformizationState rc)) x} ⊆
        {m | ∃ x : Fin m → M, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w M) x} := by
      rintro m ⟨x, hx⟩
      exact Desingularization.LogResolution.FFiniteRings.GroundFieldChange.exists_multiplicativelyIndependentValues_of_inValuationClosure w hd x hx
    have hmem : Desingularization.rationalRank (Desingularization.restrict w σ.l) ∈
        {m | ∃ x : Fin m → nextField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (nextField σ.toUniformizationState rc)) x} := by
      refine ⟨fun i => ⟨rc.xn i, hxL i⟩, ?_⟩
      rw [Desingularization.LogResolution.LocalMonomialization.multiplicativelyIndependentValues_restrict_iff (w := w)]
      exact hxI
    have hrr0 := σ.rr
    have hrrU := σ.rrU
    have hmem' : r₀ ∈ {m | ∃ x : Fin m → nextField σ.toUniformizationState rc, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (nextField σ.toUniformizationState rc)) x} :=
      (congrArg (fun n => n ∈ {m | ∃ x : Fin m → nextField σ.toUniformizationState rc,
        Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w (nextField σ.toUniformizationState rc)) x}) hrr0).mp hmem
    unfold Desingularization.rationalRank at hrrU ⊢
    exact le_antisymm (csSup_le ⟨_, hmem'⟩ fun m hm => (le_csSup hbM (hsub hm)).trans_eq hrrU)
      (le_csSup (hbM.mono hsub) hmem')
  let ek : rc.κ1 ≃+* nextGround σ.toUniformizationState rc := RingEquiv.subfieldCongr hk.symm
  let e : σ.κ ≃+* nextGround σ.toUniformizationState rc := φ.trans ek
  have he : ∀ g : σ.κ, ((e g : nextGround σ.toUniformizationState rc) : Ω) = (φ g : Ω) := fun _ => rfl
  have hclose : ∀ g : σ.κ, w ((g : Ω) - (e g : nextGround σ.toUniformizationState rc)) < 1 := by
    intro g
    rw [he, Valuation.map_sub_swap]
    exact lt_of_le_of_lt (hφ g) hρ1
  have hkap1 : ∀ c : nextGround σ.toUniformizationState rc, w (c : Ω) ≤ 1 := by
    intro c
    have hc1 : (c : Ω) ∈ rc.κ1 := by rw [← hk]; exact c.2
    by_cases h0 : (c : Ω) = 0
    · rw [h0, map_zero]; exact zero_le
    · exact (htv1 ⟨c, hc1⟩ h0).le
  have hκ1 : ∀ c : σ.κ, w (c : Ω) ≤ 1 := by
    intro c
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le
    · exact (σ.triv c hc).le
  have hj2 : ∀ c : nextGround σ.toUniformizationState rc, w ((c : Ω) - (e.symm c : Ω)) < 1 := by
    intro c
    have hc : (c : Ω) = (e (e.symm c) : nextGround σ.toUniformizationState rc) := by rw [RingEquiv.apply_symm_apply]
    rw [hc, ← Valuation.map_sub_swap]
    exact hclose _
  have hdd : Desingularization.residueTrdeg (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) = d₀ := by
    have hbM := ExchangeFieldConditions.bddAbove_algebraicIndependentResidues_card σ.κ M hvM
    have hsub := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (K₂ := M) (e : σ.κ →+* nextGround σ.toUniformizationState rc)
      (fun g => by rw [RingHom.coe_coe]; exact hclose g) hkap1 hd
    obtain ⟨W, hW⟩ := rc.Sp.chart.2.2
    have hz : ∀ i, ∃ g ∈ rc.κS, w ((((W i : rc.Sp.S) : σ.l) : Ω) - g) < 1 := fun i =>
      hres _ (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ (Subalgebra.mem_map.2 ⟨_, (W i).2, rfl⟩))
    choose z hzS hzl using hz
    have hmem : Desingularization.residueTrdeg σ.κ (Desingularization.restrict w σ.l) ∈
        {m | ∃ W : Fin m → nextField σ.toUniformizationState rc,
          Desingularization.AlgebraicIndependentResidues (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) W} :=
      ⟨_, ExchangeFieldConditions.algebraicIndependentResidues_of_close (K₁ := σ.l) (e.symm : nextGround σ.toUniformizationState rc →+* σ.κ)
        (fun c => by rw [RingHom.coe_coe]; exact hj2 c) hκ1 _ hW z (fun i => hSL _ (hzS i)) hzl⟩
    have hdd0 := σ.dd
    have hddU := σ.ddU
    have hmem' : d₀ ∈ {m | ∃ W : Fin m → nextField σ.toUniformizationState rc,
        Desingularization.AlgebraicIndependentResidues (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) W} :=
      (congrArg (fun n => n ∈ {m | ∃ W : Fin m → nextField σ.toUniformizationState rc,
        Desingularization.AlgebraicIndependentResidues (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) W}) hdd0).mp hmem
    unfold Desingularization.residueTrdeg at hddU ⊢
    exact le_antisymm (csSup_le ⟨_, hmem'⟩ fun m hm => (le_csSup hbM (hsub hm)).trans_eq hddU)
      (le_csSup (hbM.mono hsub) hmem')
  have hrrU : Desingularization.rationalRank (Desingularization.restrict w L) = r₀ := (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.rationalRank_eq_of_inValuationClosure w h12 h21).trans σ.rrU
  have hddU : Desingularization.residueTrdeg (nextGround σ.toUniformizationState rc) (Desingularization.restrict w L) = d₀ := by
    have s1 := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (e : σ.κ →+* nextGround σ.toUniformizationState rc)
      (fun g => by rw [RingHom.coe_coe]; exact hclose g) hkap1 h12
    have s2 := Desingularization.LogResolution.FFiniteRings.GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (e.symm : nextGround σ.toUniformizationState rc →+* σ.κ)
      (fun c => by rw [RingHom.coe_coe]; exact hj2 c) hκ1 h21
    have hdd := σ.ddU
    unfold Desingularization.residueTrdeg at hdd ⊢
    rw [Set.Subset.antisymm s1 s2]
    exact hdd
  have hvff : Desingularization.IsRankOneFunctionFieldValuation (nextGround σ.toUniformizationState rc) (Desingularization.restrict w (nextField σ.toUniformizationState rc)) := by
    classical
    set s : Finset Ω := G ∪ Finset.univ.image rc.xn ∪ Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))
      with hs
    refine ⟨?_, ?_, ?_⟩
    · refine IntermediateField.essFiniteType_iff.2 ⟨s, le_antisymm ?_ ?_⟩
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [hs, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
          Finset.mem_coe, Set.mem_range] at hx
        rcases hx with (hx | ⟨k, rfl⟩) | ⟨i, rfl⟩
        · apply hSL
          have : x ∈ (rc.κS : Set Ω) := by rw [hG]; exact IntermediateField.subset_adjoin _ _ hx
          exact this
        · exact hxL k
        · exact hyL i
      · show IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (nextFieldGenerators σ.toUniformizationState rc) ≤ _
        rw [IntermediateField.adjoin_le_iff, nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]
        rintro x ((hx | ⟨k, rfl⟩) | ⟨i, rfl⟩)
        · have hx' : x ∈ (rc.κS : Set Ω) := hx
          rw [hG, coe_adjoin_eq_closure_union] at hx'
          refine (Subfield.closure_le (t := (IntermediateField.adjoin (nextGround σ.toUniformizationState rc)
            (s : Set Ω)).toSubfield)).2 (Set.union_subset ?_ ?_) hx'
          · intro y hy
            have hy' : y ∈ nextGround σ.toUniformizationState rc := by rw [hk]; exact hy
            exact IntermediateField.algebraMap_mem (IntermediateField.adjoin (nextGround σ.toUniformizationState rc) (s : Set Ω))
              (⟨y, hy'⟩ : nextGround σ.toUniformizationState rc)
          · intro y hy
            apply IntermediateField.subset_adjoin
            simp [hs, hy]
        · apply IntermediateField.subset_adjoin
          simp [hs]
        · apply IntermediateField.subset_adjoin
          simp [hs]
    · intro c hc
      have hc1 : (c : Ω) ∈ rc.κ1 := by rw [← hk]; exact c.2
      show w (c : Ω) = 1
      exact htv1 ⟨c, hc1⟩ (fun h => hc (Subtype.ext h))
    · have hr := rationalRank_pos σ.l σ.vff
      refine ⟨⟨rc.xn ⟨0, hr⟩, hxL _⟩, ?_, ?_⟩
      · show w (rc.xn ⟨0, hr⟩) ≠ 0
        exact (Valuation.ne_zero_iff w).2 (hxI.1 _)
      · show w (rc.xn ⟨0, hr⟩) ≠ 1
        exact (hxlt _).ne
  refine ⟨hvff, hc.1, trdeg_nextField_add_one_eq hΩ F rfl σ rc e hvff hn hm hb.1, fun x hx => (mem_valuationClosure w).1 (hl33 x hx), hrr, hdd, (mem_valuationClosure w).1 hU33, hD, hc.2, hrrU,
    hddU, htrans⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable (p : ℕ) [Fact p.Prime]

def MemClosureAdjoinOfFiber : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → rc.fold = false →
    MemClosureAdjoin σ.toUniformizationState rc

def FieldConditionsOfFold : Prop :=
  ForallStateContextOfSubfield.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω)
    (rc : StepRecord p w σ.toUniformizationState), StepHypotheses σ j a rc → rc.fold = true → HasNextFieldInvariants σ.toUniformizationState rc

variable {p}

theorem fieldConditions_of_memClosureAdjoin_of_fold (hR : MemClosureAdjoinOfFiber.{u} p) (hFo : FieldConditionsOfFold.{u} p) : HasNextFieldInvariantsOfStepHypotheses.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH
  cases hf : rc.fold with
  | true => exact hFo Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf
  | false =>
    exact nextFieldConditions_of_memClosureAdjoin hΩ hK σ j a rc hH hf (hR Ω w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem mem_foldBaseField_of_mem_generators (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState)
    (hl1 : (rc.l1 : Set Ω) = (IntermediateField.adjoin rc.κ1 ((rc.κS : Set Ω) ∪ Set.range rc.xn ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) : Set Ω)) {x : Ω}
    (hx : x ∈ (rc.κS : Set Ω) ∪ Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) : x ∈ rc.l1 := by
  show x ∈ (rc.l1 : Set Ω)
  rw [hl1]
  exact IntermediateField.subset_adjoin _ _ hx

theorem exists_hasPDegree_foldBaseField_le (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) :
    ∃ j0 ≤ Desingularization.rationalRank (Desingularization.restrict w σ.l) + rc.Sp.c + rc.Sp.s, PBasisAndFrobeniusFiniteness.HasPDegree p rc.l1.toSubfield j0 := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hWS, -, hκ1S, -, -, -, -, -, hl1, -⟩ := id hC
  set L : Subfield Ω := rc.l1.toSubfield with hL
  let g : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l) + rc.Sp.c + rc.Sp.s) → Ω :=
    Fin.append (Fin.append rc.xn (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)))
      (fun k => (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω))
  have hSL : ∀ x ∈ rc.κS, x ∈ L := fun x hx => mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inl (Or.inl hx))
  have hxR : ∀ k, rc.xn k ∈ Set.range g := fun k =>
    ⟨Fin.castAdd _ (Fin.castAdd _ k), by simp [g]⟩
  have hyR : ∀ k, ((rc.Sp.y k : rc.Sp.S) : Ω) ∈ Set.range g := fun k =>
    ⟨Fin.castAdd _ (Fin.natAdd _ k), by simp [g]⟩
  have hWR : ∀ k, (((rc.Sp.W k : rc.Sp.S) : σ.l) : Ω) ∈ Set.range g := fun k =>
    ⟨Fin.natAdd _ k, by simp [g]⟩
  have hRL : ∀ z ∈ Set.range g, z ∈ L := by
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i'
      · simp only [g, Fin.append_left]
        exact mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inl (Or.inr ⟨k, rfl⟩))
      · simp only [g, Fin.append_left, Fin.append_right]
        exact mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inr ⟨k, rfl⟩)
    · simp only [g, Fin.append_right]
      exact hSL _ (hWS k)
  have hgL : ∀ i, g i ∈ L := fun i => hRL _ ⟨i, rfl⟩
  have hκS : ∀ y ∈ rc.κS, y ∈ IntermediateField.adjoin (frobeniusImage p L) (Set.range g) := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := exists_pBasis_expansion_residueCoord σ j a rc hC hy
    refine sum_mem fun I _ => mul_mem (prod_mem fun k _ => pow_mem (IntermediateField.subset_adjoin _ _ (hWR k)) _) ?_
    exact IntermediateField.algebraMap_mem _ (⟨b I ^ p, pow_mem_frobeniusImage (hSL _ (hb I))⟩ : frobeniusImage p L)
  have hLA : ∀ x ∈ L, x ∈ IntermediateField.adjoin (frobeniusImage p L) (Set.range g) := by
    intro x hx
    have hx' : x ∈ (rc.l1 : Set Ω) := hx
    rw [hl1, coe_adjoin_eq_closure_union] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin (frobeniusImage p L) (Set.range g)).toSubfield)).2 ?_ hx'
    rintro y (hy | ((hy | ⟨k, rfl⟩) | ⟨k, rfl⟩))
    · exact hκS y (hκ1S hy)
    · exact hκS y hy
    · exact IntermediateField.subset_adjoin _ _ (hxR k)
    · exact IntermediateField.subset_adjoin _ _ (hyR k)
  exact exists_hasPDegree_le_of_span L g hgL (fun f hf => mem_span_pMonomial_of_mem_adjoin (frobeniusImage p L) g (fun i => pow_mem_frobeniusImage (hgL i)) f (hLA f hf))

theorem foldBaseField_fg (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) : rc.l1.FG := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨G, hG⟩, hl1, -⟩ := id hC
  refine ⟨G ∪ Finset.univ.image rc.xn ∪ Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)), ?_⟩
  set s : Finset Ω := G ∪ Finset.univ.image rc.xn ∪ Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))
    with hs
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [hs, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
      Finset.mem_coe, Set.mem_range] at hx
    rcases hx with (hx | ⟨k, rfl⟩) | ⟨i, rfl⟩
    · have : x ∈ (rc.κS : Set Ω) := by rw [hG]; exact IntermediateField.subset_adjoin _ _ hx
      exact mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inl (Or.inl this))
    · exact mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inl (Or.inr ⟨k, rfl⟩))
    · exact mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inr ⟨i, rfl⟩)
  · intro x hx
    have hx' : x ∈ (rc.l1 : Set Ω) := hx
    rw [hl1, coe_adjoin_eq_closure_union] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin rc.κ1 (s : Set Ω)).toSubfield)).2 ?_ hx'
    rintro y (hy | ((hy | ⟨k, rfl⟩) | ⟨k, rfl⟩))
    · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin rc.κ1 (s : Set Ω)) (⟨y, hy⟩ : rc.κ1)
    · have hy' : y ∈ (rc.κS : Set Ω) := hy
      rw [hG, coe_adjoin_eq_closure_union] at hy'
      refine (Subfield.closure_le (t := (IntermediateField.adjoin rc.κ1 (s : Set Ω)).toSubfield)).2
        (Set.union_subset ?_ ?_) hy'
      · intro z hz
        exact IntermediateField.algebraMap_mem (IntermediateField.adjoin rc.κ1 (s : Set Ω)) (⟨z, hz⟩ : rc.κ1)
      · intro z hz
        apply IntermediateField.subset_adjoin
        simp [hs, hz]
    · apply IntermediateField.subset_adjoin
      simp [hs]
    · apply IntermediateField.subset_adjoin
      simp [hs]

theorem trdeg_foldBaseField_add_one_le (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hH : StepHypotheses σ j a rc) : Algebra.trdeg rc.κ1 rc.l1 + 1 ≤ (n₀ : Cardinal) := by
  classical
  have hC : RamifiedStepData p w σ j a rc := hH.2.2.1.1
  obtain ⟨φ, -, -, -, -⟩ := nextGroundProperties_of_monomialCaseListConditions σ j a rc hH.2.2
  have hfl : Algebra.EssFiniteType σ.κ σ.l := σ.vff.1
  obtain ⟨e, he⟩ := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p σ.κ σ.ffin).1
  obtain ⟨d, hd⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat σ.l
  have hl : PBasisAndFrobeniusFiniteness.HasPDegree p σ.l (e + d) := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p σ.κ σ.l e d he hd
  have hN := rationalRank_add_numParams_add_numResidueCoords_le σ rc.Sp hl
  obtain ⟨j0, hj0, hp0⟩ := exists_hasPDegree_foldBaseField_le σ j a rc hC
  have : Algebra.EssFiniteType rc.κ1 rc.l1 := IntermediateField.essFiniteType_iff.2 (foldBaseField_fg σ j a rc hC)
  have : CharP rc.κ1 p := rc.κ1.subtype.charP rc.κ1.subtype.injective p
  have : CharP rc.l1 p := (algebraMap rc.l1 Ω).charP (algebraMap rc.l1 Ω).injective p
  have hke : PBasisAndFrobeniusFiniteness.HasPDegree p rc.κ1 e := AbsoluteCoordinatePBasis.hasPDegree_of_ringEquiv φ he
  obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat rc.l1
  have h1 : PBasisAndFrobeniusFiniteness.HasPDegree p rc.l1 (e + d') := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.pDegreeAddTrdeg p _ _ e d' hke hd'
  have h2 : PBasisAndFrobeniusFiniteness.HasPDegree p rc.l1 j0 := hp0
  have heq := (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p rc.l1 (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.frobeniusFiniteOfHasPDegree p _ _ h1)).2 _ _ h1 h2
  have hdd : d' ≤ d := by omega
  have htr := σ.trdeg
  rw [hd] at htr
  rw [hd', ← htr]
  exact_mod_cast Nat.add_le_add_right hdd 1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {r₀ d₀ : ℕ} {ψ : Ω}

theorem trdeg_foldBaseField_le {n : ℕ} (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hH : StepHypotheses σ j a rc) :
    letI : Algebra rc.κ1 rc.l1 := rc.l1.toSubalgebra.algebra
    Algebra.trdeg rc.κ1 rc.l1 ≤ (n : Cardinal.{u}) := by
  have h := trdeg_foldBaseField_add_one_le σ j a rc hH
  have : Algebra.EssFiniteType rc.κ1 rc.l1 := IntermediateField.essFiniteType_iff.2 (foldBaseField_fg σ j a rc hH.2.2.1.1)
  obtain ⟨d', hd'⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat rc.l1
  rw [hd'] at h ⊢
  have h2 : d' + 1 ≤ n + 1 := by exact_mod_cast h
  exact_mod_cast Nat.le_of_add_le_add_right h2

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem exists_bound_lt_one_of_valuation_lt_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    ∃ ρ₀ : ℝ≥0, ρ₀ < 1 ∧ ∀ z : S.S, w ((z : l) : Ω) < 1 → w ((z : l) : Ω) ≤ ρ₀ := by
  classical
  obtain ⟨hreg, -, -, hle, hmax, hspan, -⟩ := S.regm
  have : IsLocalRing S.S := hreg.toIsLocalRing
  refine ⟨Finset.univ.sup (fun k => w (((Fin.append S.x S.y k : S.S) : l) : Ω)), ?_, ?_⟩
  · rw [Finset.sup_lt_iff zero_lt_one]
    intro k _
    exact (hmax _).1 (hspan ▸ Ideal.subset_span ⟨k, rfl⟩)
  · have key : ∀ z : S.S, z ∈ Ideal.span (Set.range (Fin.append S.x S.y)) →
        w ((z : l) : Ω) ≤ Finset.univ.sup (fun k => w (((Fin.append S.x S.y k : S.S) : l) : Ω)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        exact Finset.le_sup (f := fun k => w (((Fin.append S.x S.y k : S.S) : l) : Ω)) (Finset.mem_univ k)
      | zero => simp
      | add x y _ _ hx hy => exact (w.map_add (((x : S.S) : l) : Ω) ((y : S.S) : l)).trans (max_le hx hy)
      | smul a x _ hx =>
        show w ((((a * x : S.S) : l) : Ω)) ≤ _
        have e : (((a * x : S.S) : l) : Ω) = (((a : S.S) : l) : Ω) * (((x : S.S) : l) : Ω) := rfl
        rw [e, map_mul]
        exact (mul_le_of_le_one_left zero_le (hle a)).trans hx
    intro z hz
    exact key z (hspan ▸ (hmax z).2 hz)

theorem mem_valuationClosure_of_mem_ambientSubring (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (T : Subfield Ω) (hT : ∀ x ∈ rc.κS, x ∈ T)
    (hcoord : ∀ i, rc.Sp.absoluteCoords p w i ∈ T) : ∀ f ∈ rc.Sp.ambientSubring, f ∈ valuationClosure w T := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hκS, -, hres, -⟩ := hC
  obtain ⟨ρ₀, hρ₀, hb⟩ := exists_bound_lt_one_of_valuation_lt_one rc.Sp
  have hS1 : ∀ g ∈ rc.Sp.ambientSubring, w g ≤ 1 := fun g hg => Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.valuation_le_one_of_mem_ambientSubring rc.Sp hg
  have hCP := Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.chartCoordsArePBasis p Ω w σ.κ σ.l σ.ffin σ.vff rc.Sp
  have step0 : ∀ c ∈ rc.Sp.ambientSubring, ∃ g ∈ T, w (c - g) ≤ ρ₀ := by
    intro c hc
    obtain ⟨g, hgS, hcg⟩ := hres c (Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExchangeNextChart.mem_adicCompletion_of_mem _ hc)
    refine ⟨g, hT g hgS, ?_⟩
    by_contra hlt0
    have hlt : ρ₀ < w (c - g) := lt_of_not_ge hlt0
    obtain ⟨r, -, hr⟩ := hκS g hgS
    obtain ⟨N, hN⟩ := hr (w (c - g)) (lt_of_le_of_lt zero_le hlt)
    have h1 := hN N le_rfl
    have e1 : w (c - r N) = w (c - g) := by
      rw [show c - (r N : Ω) = (c - g) + (g - r N) by ring]
      exact Valuation.map_add_eq_of_lt_left w h1
    obtain ⟨c', hc'S, hc'⟩ := Subalgebra.mem_map.1 hc
    obtain ⟨s', hs'S, hs'⟩ := Subalgebra.mem_map.1 (r N).2
    let z : rc.Sp.S := ⟨c', hc'S⟩ - ⟨s', hs'S⟩
    have hz : ((z : σ.l) : Ω) = c - r N := by
      show (c' : Ω) - (s' : Ω) = c - r N
      rw [← hc', ← hs']; rfl
    have h2 := hb z (by rw [hz, e1]; exact hcg)
    rw [hz, e1] at h2
    exact absurd hlt (not_lt.2 h2)
  have P : ∀ k : ℕ, ∀ f ∈ rc.Sp.ambientSubring, ∃ h ∈ T, w (f - h) ≤ ρ₀ ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro f hf; simpa using step0 f hf
    | succ k ih =>
      intro f hf
      obtain ⟨aa, haa, rfl⟩ := hCP.1 f hf
      have hI : ∀ I, ∃ h ∈ T, w (aa I - h) ≤ ρ₀ ^ (p ^ k) := fun I => ih _ (haa I)
      choose hh hhT hhl using hI
      refine ⟨∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (rc.Sp.absoluteCoords p w) I * hh I ^ p,
        sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem (hcoord i) _) (pow_mem (hhT I) _), ?_⟩
      rw [← Finset.sum_sub_distrib]
      refine Valuation.map_sum_le w (fun I _ => ?_)
      rw [← mul_sub, ← sub_pow_char, map_mul, map_pow]
      have hm : w (PBasisAndFrobeniusFiniteness.pMonomial p (rc.Sp.absoluteCoords p w) I) ≤ 1 := by
        unfold PBasisAndFrobeniusFiniteness.pMonomial
        rw [map_prod]
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun i _ => by
          rw [map_pow]; exact pow_le_one₀ zero_le (hS1 _ (AbsoluteCoordinatePBasis.absoluteCoords_mem_ambientSubring rc.Sp i)))
      calc w (PBasisAndFrobeniusFiniteness.pMonomial p (rc.Sp.absoluteCoords p w) I) * w (aa I - hh I) ^ p
          ≤ 1 * (ρ₀ ^ (p ^ k)) ^ p := mul_le_mul' hm (pow_le_pow_left₀ zero_le (hhl I) p)
        _ = ρ₀ ^ (p ^ (k + 1)) := by rw [one_mul, ← pow_mul, pow_succ]
  intro f hf
  rw [mem_valuationClosure]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ₀
  obtain ⟨h, hhT, hh⟩ := P n f hf
  refine ⟨h, hhT, lt_of_le_of_lt (hh.trans ?_) hn⟩
  exact pow_le_pow_of_le_one zero_le hρ₀.le (Nat.lt_pow_self hp.out.one_lt).le

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem memClosureAdjoin_of_not_folded (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (hf : rc.fold = false) : MemClosureAdjoin σ.toUniformizationState rc := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hbd, -, -, hWS, -, -, -, -, -, -, -, hl1, S1, -, -, -,
    hfib, -⟩ := id hC
  set T : Subfield Ω := (nextField σ.toUniformizationState rc ⊔ (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ :
    IntermediateField (nextGround σ.toUniformizationState rc) Ω).toSubfield with hTdef
  have hl33 : ∀ x ∈ nextField σ.toUniformizationState rc, x ∈ T := fun x hx =>
    (le_sup_left : nextField σ.toUniformizationState rc ≤ _) hx
  have hU' : nextCoord σ.toUniformizationState rc ∈ T := (le_sup_right : (nextGround σ.toUniformizationState rc)⟮nextCoord σ.toUniformizationState rc⟯ ≤ _)
    (IntermediateField.mem_adjoin_simple_self _ _)
  have hζ : rc.ζ ∈ T := by
    have e : rc.ζ = nextCoord σ.toUniformizationState rc + rc.c2 := by rw [nextCoord_eq_ramifiedUnit_sub_foldCenter σ.toUniformizationState rc hf]; ring
    rw [e]
    exact add_mem hU' (hl33 _ (mem_nextField_of_mem_foldBaseField σ.toUniformizationState rc hf hl1 (hfib hf).1))
  have hSL : ∀ x ∈ rc.κS, x ∈ T := fun x hx =>
    hl33 _ (mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inl hx)))
  have hxT : ∀ k, rc.xn k ∈ T := fun k =>
    hl33 _ (mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inl (Or.inr ⟨k, rfl⟩)))
  have hyT : ∀ k, ((rc.Sp.y k : rc.Sp.S) : Ω) ∈ T := fun k =>
    hl33 _ (mem_nextField_of_mem_nextFieldGenerators _ _ (by rw [nextFieldGenerators_of_not_folded σ.toUniformizationState rc hf]; exact Or.inr ⟨k, rfl⟩))
  have hcoord : ∀ i, rc.Sp.absoluteCoords p w i ∈ T := by
    intro i
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i'
      · simp only [CoordinateChart.absoluteCoords, Fin.append_left]
        obtain ⟨A, B, hAB⟩ := hbd k
        rw [hAB]
        exact mul_mem (prod_mem fun m _ => pow_mem (hxT m) _) (zpow_mem hζ _)
      · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]
        exact hyT k
    · simp only [CoordinateChart.absoluteCoords, Fin.append_right]
      exact hSL _ (hWS k)
  have hR := mem_valuationClosure_of_mem_ambientSubring σ j a rc hC T hSL hcoord
  intro x hx
  obtain ⟨-, -, hfrac, -⟩ := rc.Sp.regm
  obtain ⟨a', b', -, hab⟩ := IsFractionRing.div_surjective (A := rc.Sp.S) (⟨x, hx⟩ : σ.l)
  have hx' : x = ((a' : σ.l) : Ω) / ((b' : σ.l) : Ω) := by
    have := congrArg (fun z : σ.l => (z : Ω)) hab
    simp only [IntermediateField.coe_div] at this
    exact this.symm
  rw [hx']
  exact div_mem (hR _ (Subalgebra.mem_map.2 ⟨_, a'.2, rfl⟩)) (hR _ (Subalgebra.mem_map.2 ⟨_, b'.2, rfl⟩))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

variable {p : ℕ} [Fact p.Prime]

theorem memClosureAdjoin_forall_of_not_folded : MemClosureAdjoinOfFiber.{u} p := by
  intro Ω _ _ _ w hΩ κ₀ K₀ n r₀ d₀ ψ hψ hMonomialChartUniformization hK σ j a rc hH hf
  exact memClosureAdjoin_of_not_folded σ j a rc hH.2.2.1.1 hf

theorem fieldConditions_of_fieldConditionsOfFold (hFo : FieldConditionsOfFold.{u} p) : Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart.HasNextFieldInvariantsOfStepHypotheses.{u} p :=
  fieldConditions_of_memClosureAdjoin_of_fold memClosureAdjoin_forall_of_not_folded hFo

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextChart Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PMonomialSpan

variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
  {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem baseField_and_U_mem_of_isClosedForValuation (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (j : ℕ) (a : Ω) (rc : StepRecord p w σ.toUniformizationState)
    (hC : RamifiedStepData p w σ j a rc) (T : Subfield Ω) (hTc : IsClosedForValuation w (T : Set Ω))
    (hl1T : ∀ x ∈ rc.l1, x ∈ T) (hζ : rc.ζ ∈ T) : (∀ x ∈ σ.l, x ∈ T) ∧ σ.U ∈ T := by
  classical
  obtain ⟨-, -, -, -, -, hcl, -, -, -, -, -, -, -, -, hbd, ⟨A, B, -, hUc⟩, -, hWS, -, -, -, -, -, -, -, hl1, -⟩ :=
    id hC
  have hSL : ∀ x ∈ rc.κS, x ∈ T := fun x hx => hl1T _ (mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inl (Or.inl hx)))
  have hxT : ∀ k, rc.xn k ∈ T := fun k => hl1T _ (mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inl (Or.inr ⟨k, rfl⟩)))
  have hyT : ∀ k, ((rc.Sp.y k : rc.Sp.S) : Ω) ∈ T := fun k => hl1T _ (mem_foldBaseField_of_mem_generators σ rc hl1 (Or.inr ⟨k, rfl⟩))
  have hcoord : ∀ i, rc.Sp.absoluteCoords p w i ∈ T := by
    intro i
    refine Fin.addCases (fun i' => ?_) (fun k => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i'
      · simp only [CoordinateChart.absoluteCoords, Fin.append_left]
        obtain ⟨A', B', hAB⟩ := hbd k
        rw [hAB]
        exact mul_mem (prod_mem fun m _ => pow_mem (hxT m) _) (zpow_mem hζ _)
      · simp only [CoordinateChart.absoluteCoords, Fin.append_left, Fin.append_right]
        exact hyT k
    · simp only [CoordinateChart.absoluteCoords, Fin.append_right]
      exact hSL _ (hWS k)
  have hR : ∀ f ∈ rc.Sp.ambientSubring, f ∈ T := fun f hf =>
    valuationClosure_le w T T le_rfl hTc (mem_valuationClosure_of_mem_ambientSubring σ j a rc hC T hSL hcoord f hf)
  have hl : ∀ x ∈ σ.l, x ∈ T := by
    intro x hx
    obtain ⟨-, -, hfrac, -⟩ := rc.Sp.regm
    obtain ⟨a', b', -, hab⟩ := IsFractionRing.div_surjective (A := rc.Sp.S) (⟨x, hx⟩ : σ.l)
    have hx' : x = ((a' : σ.l) : Ω) / ((b' : σ.l) : Ω) := by
      have := congrArg (fun z : σ.l => (z : Ω)) hab
      simp only [IntermediateField.coe_div] at this
      exact this.symm
    rw [hx']
    exact div_mem (hR _ (Subalgebra.mem_map.2 ⟨_, a'.2, rfl⟩)) (hR _ (Subalgebra.mem_map.2 ⟨_, b'.2, rfl⟩))
  refine ⟨hl, ?_⟩
  have e : σ.U = rc.c + (∏ k, rc.xn k ^ A k) * rc.ζ ^ B := by rw [← hUc]; ring
  rw [e]
  exact add_mem (hl _ hcl) (mul_mem (prod_mem fun k _ => pow_mem (hxT k) _) (zpow_mem hζ _))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.NextFieldConditions
