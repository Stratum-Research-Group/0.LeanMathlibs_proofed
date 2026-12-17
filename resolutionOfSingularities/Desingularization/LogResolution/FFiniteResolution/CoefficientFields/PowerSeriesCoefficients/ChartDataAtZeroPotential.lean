import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ChartDataOfZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.StepCompletionInclusions
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisMonomial
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundedHigherDerivation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.HasseDerivationChart
import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartValuationClosure

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData

variable {p : ℕ} [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem inValuationClosure_trans {A B C : Set Ω} (h1 : ThickLocalUniformization.InValuationClosure w A B) (h2 : ThickLocalUniformization.InValuationClosure w B C) :
    ThickLocalUniformization.InValuationClosure w A C := by
  intro a ha ε hε
  obtain ⟨b, hb, hab⟩ := h1 a ha ε hε
  obtain ⟨c, hc, hbc⟩ := h2 b hb ε hε
  refine ⟨c, hc, ?_⟩
  have e : a - c = (a - b) + (b - c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hab hbc)

theorem inValuationClosure_sup_adjoin {κ κ₀ : Subfield Ω} (l : IntermediateField κ Ω) (K : IntermediateField κ₀ Ω) (U : Ω)
    (hl : ThickLocalUniformization.InValuationClosure w (l : Set Ω) (K : Set Ω)) (hU : ∀ ε : ℝ≥0, 0 < ε → ∃ g ∈ (K : Set Ω), w (U - g) < ε) :
    ThickLocalUniformization.InValuationClosure w ((l ⊔ IntermediateField.adjoin κ {U} : IntermediateField κ Ω) : Set Ω) (K : Set Ω) := by
  have hκ : ∀ x : κ, algebraMap κ Ω x ∈ GroundFieldChange.topologicalClosure w K.toSubfield := fun x => hl _ (l.algebraMap_mem x)
  let C : IntermediateField κ Ω := (GroundFieldChange.topologicalClosure w K.toSubfield).toIntermediateField hκ
  have hle : l ⊔ IntermediateField.adjoin κ {U} ≤ C := by
    refine sup_le (fun x hx => hl x hx) ?_
    rw [IntermediateField.adjoin_simple_le_iff]
    exact hU
  exact fun x hx => hle hx

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem baseField_sup_adjoin_U_inValuationClosure (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (K : IntermediateField κ₀ Ω) (hK : (K : Set Ω) = K₀) :
    ThickLocalUniformization.InValuationClosure w ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω) (K : Set Ω) := by
  have hl : ThickLocalUniformization.InValuationClosure w (σ.l : Set Ω) (K : Set Ω) := by rw [hK]; exact σ.inF
  refine inValuationClosure_sup_adjoin w σ.l K σ.U hl ?_
  rw [hK]; exact σ.Uin

theorem inValuationClosure_baseField_sup_adjoin_U (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (K : IntermediateField κ₀ Ω) (hK : (K : Set Ω) = K₀) :
    ThickLocalUniformization.InValuationClosure w (K : Set Ω) ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω) := by
  rw [hK]; exact σ.dense

theorem residueTrdeg_eq_of_inValuationClosure (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (K : IntermediateField κ₀ Ω)
    (l' : IntermediateField σ.κ Ω) (h1 : ThickLocalUniformization.InValuationClosure w (l' : Set Ω) (K : Set Ω))
    (h2 : ThickLocalUniformization.InValuationClosure w (K : Set Ω) (l' : Set Ω)) :
    Desingularization.residueTrdeg σ.κ (Desingularization.restrict w l') = Desingularization.residueTrdeg κ₀ (Desingularization.restrict w K) := by
  have hj1 : ∀ c : κ₀, w ((c : Ω) - (σ.ι c : Ω)) < 1 := fun c => by
    rw [← Valuation.map_neg, neg_sub]; exact lt_of_le_of_lt (σ.hι c) σ.hρ
  have hj2 : ∀ c : σ.κ, w ((c : Ω) - (σ.ι.symm c : Ω)) < 1 := fun c => by
    have h := σ.hι (σ.ι.symm c)
    rw [RingEquiv.apply_symm_apply] at h
    exact lt_of_le_of_lt h σ.hρ
  have hκ1 : ∀ c : σ.κ, w (c : Ω) ≤ 1 := fun c => by
    by_cases hc : (c : Ω) = 0
    · rw [hc, map_zero]; exact zero_le_one
    · exact (σ.triv c hc).le
  have hκ01 : ∀ c : κ₀, w (c : Ω) ≤ 1 := fun c => by
    have e : (c : Ω) = (σ.ι c : Ω) + ((c : Ω) - (σ.ι c : Ω)) := by ring
    rw [e]
    exact le_trans (w.map_add _ _) (max_le (hκ1 _) (hj1 c).le)
  unfold Desingularization.residueTrdeg
  congr 1
  ext m
  constructor
  · intro hm
    exact GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (σ.ι : κ₀ →+* σ.κ) hj1 hκ1 h1 hm
  · intro hm
    exact GroundFieldChange.residueTrdeg_set_subset_of_inValuationClosure w (σ.ι.symm : σ.κ →+* κ₀) hj2 hκ01 h2 hm

theorem valuation_aeval_cast_eq_one {κ : Subfield Ω} (l' : IntermediateField κ Ω) {n m : ℕ} (h : m = n) (W : Fin n → l')
    (hW : Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w l') W) (P : MvPolynomial (Fin m) κ) (hP : P ≠ 0) :
    w (MvPolynomial.aeval (fun i => ((W (Fin.cast h i) : l') : Ω)) P) = 1 := by
  subst h
  have h1 := hW P hP
  have e : MvPolynomial.aeval (fun i => ((W (Fin.cast rfl i) : l') : Ω)) P =
      l'.val (MvPolynomial.aeval W P) := by
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [e]
  exact h1

theorem hasRankAndResidueCoords_dataOfChart (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (K : IntermediateField κ₀ Ω) {N : ℕ} (τ : Fin N → Ω)
    (l' : IntermediateField σ.κ Ω) (C : CoordinateChart p w σ.κ l') (hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l'))
    (hinv : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
      (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p)
    (h1 : ThickLocalUniformization.InValuationClosure w (l' : Set Ω) (K : Set Ω)) (h2 : ThickLocalUniformization.InValuationClosure w (K : Set Ω) (l' : Set Ω)) :
    HasRankAndResidueCoords p w K (dataOfChart C κ₀ τ σ.triv (forall_exists_valuation_sub_lt_one_of_ringEquiv w σ.ι σ.hρ σ.hι) hr hinv) := by
  have hrr : Desingularization.rationalRank (Desingularization.restrict w l') = Desingularization.rationalRank (Desingularization.restrict w K) := GroundFieldChange.rationalRank_eq_of_inValuationClosure w h1 h2
  have hd := residueTrdeg_eq_of_inValuationClosure σ K l' h1 h2
  refine ⟨hrr, ?_⟩
  obtain ⟨_, _, W, hW⟩ := C.chart
  exact ⟨fun i => chartRingEquivImage p C (W (Fin.cast hd.symm i)), fun P hP =>
    valuation_aeval_cast_eq_one l' hd.symm (fun i => ((W i : C.S) : l')) hW P hP⟩

end

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem pow_mem_topologicalClosure_frobeniusImage {k : Subfield Ω} (l' : IntermediateField k Ω) {a : Ω}
    (ha : a ∈ GroundFieldChange.topologicalClosure w l'.toSubfield) : a ^ p ∈ GroundFieldChange.topologicalClosure w (GroundFieldChange.frobeniusImage p l'.toSubfield) := by
  intro ε hε
  obtain ⟨z, hz, hza⟩ := ha (min 1 ε) (lt_min one_pos hε)
  refine ⟨z ^ p, (GroundFieldChange.mem_frobeniusImage p).2 ⟨z, hz, rfl⟩, ?_⟩
  rw [← sub_pow_char, map_pow]
  have h1 : w (a - z) ≤ 1 := (lt_of_lt_of_le hza (min_le_left _ _)).le
  calc w (a - z) ^ p ≤ w (a - z) := pow_le_of_le_one (by positivity) h1 (Fact.out : p.Prime).ne_zero
    _ < min 1 ε := hza
    _ ≤ ε := min_le_right _ _

theorem coordsIsPBasisOfClosure_dataOfChart (hc : ThickLocalUniformization.IsCompleteValuation w) (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (K : IntermediateField κ₀ Ω)
    {N : ℕ} (τ : Fin N → Ω)
    (l' : IntermediateField σ.κ Ω) (C : CoordinateChart p w σ.κ l') (hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l'))
    (hinv : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
      (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p)
    (hvff : Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w l')) (hth : ThickLocalUniformization.IsThick p (Desingularization.restrict w l'))
    (h1 : ThickLocalUniformization.InValuationClosure w (l' : Set Ω) (K : Set Ω)) (h2 : ThickLocalUniformization.InValuationClosure w (K : Set Ω) (l' : Set Ω)) :
    CoordsIsPBasisOfClosure p w K (dataOfChart C κ₀ τ σ.triv (forall_exists_valuation_sub_lt_one_of_ringEquiv w σ.ι σ.hρ σ.hι) hr hinv) := by
  classical
  have hCB : IsCoordPBasis p w C := chartCoordsArePBasis p Ω w σ.κ l' σ.ffin hvff C
  have hpb := HasseDerivativeAlong.isPBasis_coordinatesInField C hCB
  have ht : (fun k => ((HasseDerivativeAlong.coordinatesInField C k : l') : Ω)) = C.absoluteCoords p w := by
    funext k; rw [HasseDerivativeAlong.absoluteCoords_eq_chartRingInclusion]; rfl
  have hcl : ∀ f ∈ closureSubfield w (K : Set Ω), f ∈ GroundFieldChange.topologicalClosure w l'.toSubfield := by
    intro f hf
    refine (Subfield.closure_le.2 ?_) hf
    intro x hx
    apply GroundFieldChange.mem_topologicalClosure_of_forall_lt
    intro ε hε
    obtain ⟨g, hg, hxg⟩ := hx ε hε
    exact ⟨g, h2 g hg, hxg⟩
  have hcl' : ∀ f ∈ GroundFieldChange.topologicalClosure w l'.toSubfield, f ∈ closureSubfield w (K : Set Ω) := by
    intro f hf
    refine Subfield.subset_closure ?_
    intro ε hε
    obtain ⟨y, hy, hfy⟩ := hf ε hε
    obtain ⟨z, hz, hyz⟩ := h1 y hy ε hε
    refine ⟨z, hz, ?_⟩
    have e : f - z = (f - y) + (y - z) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt hfy hyz)
  refine ⟨?_, ?_⟩
  · intro f hf
    obtain ⟨a, ha, hfa⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.exists_eq_sum_pMonomial_mul_pow w l' hc hth (HasseDerivativeAlong.coordinatesInField C) hpb f (hcl f hf)
    refine ⟨a, fun I => hcl' _ (ha I), ?_⟩
    rw [ht] at hfa
    exact hfa
  · intro a ha hsum
    have hb : ∀ d : (Fin (Desingularization.rationalRank (Desingularization.restrict w l') + C.c + C.s) → Fin p) → l',
        ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p (HasseDerivativeAlong.coordinatesInField C) I * d I ^ p = 0 → ∀ I, d I = 0 :=
      fun d hd I => congrFun (HasseDerivativeAlong.eq_zero_of_sum_pMonomial_mul_pow_eq_zero C hCB d hd) I
    have hli := GroundFieldChange.linearIndependent_of_isThick p w l' hth (fun I => PBasisAndFrobeniusFiniteness.pMonomial p (HasseDerivativeAlong.coordinatesInField C) I) hb
      (GroundFieldChange.topologicalClosure w (GroundFieldChange.frobeniusImage p l'.toSubfield)) le_rfl
    have hmem : ∀ I, a I ^ p ∈ GroundFieldChange.topologicalClosure w (GroundFieldChange.frobeniusImage p l'.toSubfield) :=
      fun I => pow_mem_topologicalClosure_frobeniusImage l' (hcl _ (ha I))
    have key := Fintype.linearIndependent_iff.1 hli (fun I => ⟨a I ^ p, hmem I⟩) (by
      rw [← hsum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
      congr 1
      simp only [PBasisAndFrobeniusFiniteness.pMonomial, IntermediateField.coe_prod, IntermediateField.coe_pow]
      exact Finset.prod_congr rfl fun i _ => by rw [congrFun ht i]; rfl)
    intro I
    have h := congrArg Subtype.val (key I)
    simp only [ZeroMemClass.coe_zero] at h
    exact pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 h

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartValuationClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartData Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ChartValuationClosure

variable (p : ℕ) [Fact p.Prime]

def ChartDataSpansAndRankResidue : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
    ∀ (κ₀ : Subfield Ω) (K₀ : Set Ω) (n₀ r₀ d₀ : ℕ) (ψ : Ω) (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (N : ℕ) (τ : Fin N → Ω) (l' : IntermediateField σ.κ Ω)
      (C : CoordinateChart p w σ.κ l') (hr : 0 < Desingularization.rationalRank (Desingularization.restrict w l'))
      (hinv : ∀ f ∈ adicCompletion w C.ambientSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w C.ambientSubring) ∧
          (∏ i, C.boundary p w i) ^ K * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p),
      Desingularization.IsRankOneFunctionFieldValuation σ.κ (Desingularization.restrict w l') → ThickLocalUniformization.IsThick p (Desingularization.restrict w l') →
      ThickLocalUniformization.InValuationClosure w (l' : Set Ω) ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω) →
      ThickLocalUniformization.InValuationClosure w ((σ.l ⊔ IntermediateField.adjoin σ.κ {σ.U} : IntermediateField σ.κ Ω) : Set Ω) (l' : Set Ω) →
      CoordsIsPBasisOfClosure p w K (dataOfChart C κ₀ τ σ.triv (forall_exists_valuation_sub_lt_one_of_ringEquiv w σ.ι σ.hρ σ.hι) hr hinv) ∧
        HasRankAndResidueCoords p w K (dataOfChart C κ₀ τ σ.triv (forall_exists_valuation_sub_lt_one_of_ringEquiv w σ.ι σ.hρ σ.hι) hr hinv)

variable {p}

theorem chartDataSpansAndRankResidue : ChartDataSpansAndRankResidue.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ K hK σ N τ l' C hr hinv hvff hth hcl1 hcl2
  have h1 : ThickLocalUniformization.InValuationClosure w (l' : Set Ω) (K : Set Ω) := inValuationClosure_trans w hcl1 (baseField_sup_adjoin_U_inValuationClosure σ K hK)
  have h2 : ThickLocalUniformization.InValuationClosure w (K : Set Ω) (l' : Set Ω) := inValuationClosure_trans w (inValuationClosure_baseField_sup_adjoin_U σ K hK) hcl2
  exact ⟨coordsIsPBasisOfClosure_dataOfChart hc σ K τ l' C hr hinv hvff hth h1 h2, hasRankAndResidueCoords_dataOfChart σ K τ l' C hr hinv h1 h2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
