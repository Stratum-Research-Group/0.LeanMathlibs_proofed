import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.FoldedJacobianMembership
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExchangeStepJacobianSet
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.BoundaryPSpanningStability
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace FoldBaseField
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem ringHom_apply_coord_mem_of_pow_mem {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (hκ : ThickLocalUniformization.IsFFinite κ p)
    (hvff : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l)) (L : Subring Ω) (sig : S.ambientSubring →+* Ω) (wc : S.ambientSubring) (wlog : Bool)
    (DD : ℕ → Ω → Ω) (hH : IsHasseDerivationAlong p w S (wc : Ω) wlog DD)
    (hcL : ∀ i, S.absoluteCoords p w i ≠ (wc : Ω) → sig ⟨S.absoluteCoords p w i, ExchangeChartCoordinates.absoluteCoords_mem_ambientSubring S i⟩ ∈ L)
    (hpL : ∀ z : S.ambientSubring, sig z ^ p ∈ L) (a : S.ambientSubring) (haL : sig a ∈ L) (hl : S.ambientSubring)
    (hhl : (hl : Ω) = DD 1 (a : Ω)) (hsh0 : sig hl ≠ 0) (hshp : (sig hl)⁻¹ ^ p ∈ L)
    (hx0 : wlog = true → sig wc ≠ 0) : sig wc ∈ L := by
  classical
  obtain ⟨H0, H1, _, _, H5, H6, _⟩ := hH
  set Hs := StepCompletionInclusions.completionSubring w S.ambientSubring with hHs
  have hHsR : ∀ z : S.ambientSubring, (z : Ω) ∈ Hs := fun z => AdicCompletionMembership.mem_adicCompletion_of_mem _ _ z.2
  have D_mul : ∀ f ∈ Hs, ∀ g ∈ Hs, DD 1 (f * g) = f * DD 1 g + DD 1 f * g := by
    intro f hf g hg
    rw [(H1 1 f hf g hg).2, Finset.sum_range_succ, Finset.sum_range_one, H0 f hf,
      show (1 - 1 : ℕ) = 0 from rfl, H0 g hg]
  have D_one : DD 1 1 = 0 := by
    have h1' := D_mul 1 Hs.one_mem 1 Hs.one_mem
    simp only [one_mul, mul_one] at h1'
    linear_combination -h1'
  have D_pow : ∀ f ∈ Hs, ∀ n : ℕ, DD 1 (f ^ n) = (n : Ω) * f ^ (n - 1) * DD 1 f := by
    intro f hf n
    induction n with
    | zero => simp [D_one]
    | succ n ih =>
      rw [pow_succ, D_mul _ (Hs.pow_mem hf n) _ hf, ih]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have D_sum : ∀ (s : Finset ((Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) → Fin p)) (F : _ → Ω),
      (∀ I ∈ s, F I ∈ Hs) → DD 1 (∑ I ∈ s, F I) = ∑ I ∈ s, DD 1 (F I) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using (show DD 1 0 = 0 by
        have h0 := (H1 1 0 Hs.zero_mem 0 Hs.zero_mem).1; simp only [add_zero] at h0; linear_combination -h0)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, (H1 1 _ (hF i (Finset.mem_insert_self _ _)) _
        (Hs.sum_mem fun I hI => hF I (Finset.mem_insert_of_mem hI))).1,
        ih fun I hI => hF I (Finset.mem_insert_of_mem hI)]
  have D_prod0 : ∀ (s : Finset (Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s))) (F : _ → Ω),
      (∀ i ∈ s, F i ∈ Hs ∧ DD 1 (F i) = 0) → DD 1 (∏ i ∈ s, F i) = 0 := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using D_one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, D_mul _ (hF i (Finset.mem_insert_self _ _)).1 _
        (Hs.prod_mem fun k hk => (hF k (Finset.mem_insert_of_mem hk)).1),
        ih fun k hk => hF k (Finset.mem_insert_of_mem hk), (hF i (Finset.mem_insert_self _ _)).2]
      ring
  have hB := chartCoordsArePBasis p Ω w κ l hκ hvff S
  set t := S.absoluteCoords p w with ht
  set tS : _ → S.ambientSubring := fun i => (⟨t i, ExchangeChartCoordinates.absoluteCoords_mem_ambientSubring S i⟩ : S.ambientSubring) with htS
  obtain ⟨cc, hcc, hea⟩ := hB.1 _ a.2
  set ccS : _ → S.ambientSubring := fun I => (⟨cc I, hcc I⟩ : S.ambientSubring) with hccS
  set ne := Finset.univ.filter (fun i => t i ≠ (wc : Ω)) with hne
  set eq := Finset.univ.filter (fun i => t i = (wc : Ω)) with heq
  set eI : ((Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) → Fin p) → ℕ := fun I => ∑ i ∈ eq, (I i : ℕ) with heI
  set kS : ((Fin (Desingularization.rationalRank (Desingularization.restrict w l) + S.c + S.s)) → Fin p) → S.ambientSubring :=
    fun I => (∏ i ∈ ne, tS i ^ (I i : ℕ)) * ccS I ^ p with hkS
  have hpm : ∀ I, PBasisAndFrobeniusFiniteness.pMonomial p t I = (∏ i ∈ ne, t i ^ (I i : ℕ)) * (wc : Ω) ^ eI I := by
    intro I
    unfold PBasisAndFrobeniusFiniteness.pMonomial
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => t i = (wc : Ω)), mul_comm]
    congr 1
    rw [heI, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  have hkS_coe : ∀ I, (kS I : Ω) = (∏ i ∈ ne, t i ^ (I i : ℕ)) * cc I ^ p := fun I => by
    simp [hkS, htS, hccS]
  rw [← ht] at hea
  have hexpΩ : (a : Ω) = ∑ I, (kS I : Ω) * (wc : Ω) ^ eI I := by
    rw [hea]
    exact Finset.sum_congr rfl fun I _ => by rw [hpm, hkS_coe]; ring
  have hexp : a = ∑ I, kS I * wc ^ eI I := by
    apply Subtype.ext
    rw [hexpΩ]; push_cast; rfl
  have hkD : ∀ I, DD 1 (kS I : Ω) = 0 ∧ (kS I : Ω) ∈ Hs := by
    intro I
    have hc1 : cc I ∈ Hs := hHsR (ccS I)
    have htH : ∀ i, t i ∈ Hs := fun i => hHsR (tS i)
    refine ⟨?_, hHsR _⟩
    rw [hkS_coe]
    rw [D_mul _ (Hs.prod_mem fun i _ => Hs.pow_mem (htH i) _) _ (Hs.pow_mem hc1 _), D_pow _ hc1,
      CharP.cast_eq_zero, zero_mul, zero_mul, mul_zero, D_prod0]
    · ring
    · intro i hi
      refine ⟨Hs.pow_mem (htH i) _, ?_⟩
      rw [D_pow _ (htH i), H5 1 le_rfl (t i) (Finset.mem_filter.1 hi).2 (ExchangeChartCoordinates.absoluteCoords_eq_boundary_or_param_or_residueCoord S i), mul_zero]
  set DwS : S.ambientSubring := if wlog then wc else 1 with hDwS
  have hDw : DD 1 (wc : Ω) = (DwS : Ω) := by
    rw [H6, hDwS]; split_ifs <;> rfl
  have hhl' : hl = ∑ I, kS I * ((eI I : S.ambientSubring) * wc ^ (eI I - 1)) * DwS := by
    apply Subtype.ext
    rw [hhl, hexpΩ]
    push_cast
    rw [D_sum _ _ fun I _ => Hs.mul_mem (hkD I).2 (Hs.pow_mem (hHsR wc) _)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [D_mul _ (hkD I).2 _ (Hs.pow_mem (hHsR wc) _), (hkD I).1, D_pow _ (hHsR wc), hDw]
    ring
  set x := sig wc with hx
  have hxp : x ^ p ∈ L := hpL wc
  have hkL : ∀ I, sig (kS I) ∈ L := by
    intro I
    simp only [hkS, map_mul, map_prod, map_pow]
    exact L.mul_mem (L.prod_mem fun i hi => L.pow_mem (hcL i (Finset.mem_filter.1 hi).2) _) (hpL _)
  have hsa : sig a = ∑ I, sig (kS I) * x ^ eI I := by
    conv_lhs => rw [hexp]
    rw [map_sum]; simp only [map_mul, map_pow, hx]
  let kL : _ → L := fun I => ⟨sig (kS I), hkL I⟩
  let Q : Polynomial L := ∑ I, Polynomial.C (kL I) * Polynomial.X ^ eI I - Polynomial.C ⟨_, haL⟩
  have hQ : Q.eval₂ L.subtype x = 0 := by
    simp only [Q, Polynomial.eval₂_sub, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Subring.coe_subtype, kL]
    rw [hsa]; ring
  have hdQ : (Polynomial.derivative Q).eval₂ L.subtype x = ∑ I, sig (kS I) * ((eI I : Ω) * x ^ (eI I - 1)) := by
    simp only [Q, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_sum,
      Polynomial.derivative_C_mul_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Subring.coe_subtype, map_mul, map_natCast, kL]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Polynomial.eval₂_natCast]; ring
  have hsh : sig hl = (Polynomial.derivative Q).eval₂ L.subtype x * sig DwS := by
    rw [hdQ, hhl', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [map_mul, map_pow, map_natCast]; ring
  have hvL : (if wlog then x ^ p else 1) * (sig hl)⁻¹ ^ p ∈ L := by
    refine L.mul_mem ?_ hshp
    split_ifs
    · exact hxp
    · exact L.one_mem
  obtain ⟨l', hl'⟩ := PurelyInseparablePolynomial.exists_eq_of_root_of_derivative_pow_isUnit L.subtype Subtype.val_injective x ⟨x ^ p, hxp⟩ rfl Q hQ
    ⟨_, hvL⟩ (by
      show ((if wlog then x ^ p else 1) * (sig hl)⁻¹ ^ p) * _ = 1
      have hsD : sig DwS = if wlog then x else 1 := by
        rw [hDwS]; split_ifs <;> simp [hx]
      rw [hsD] at hsh
      cases hwl : wlog
      · simp only [hwl, if_false, mul_one, Bool.false_eq_true] at hsh ⊢
        rw [← hsh, one_mul, ← mul_pow, inv_mul_cancel₀ hsh0, one_pow]
      · simp only [hwl, if_true] at hsh ⊢
        have hx0' := hx0 hwl
        have e : (Polynomial.derivative Q).eval₂ L.subtype x = sig hl / x := by
          rw [hsh]; field_simp
        have key : x * (sig hl)⁻¹ * (sig hl / x) = 1 := by field_simp
        rw [e, ← mul_pow, ← mul_pow, key, one_pow])
  rw [← hl']; exact l'.2

end FoldBaseField
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace FoldBaseField
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}
variable {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}

theorem isRankOneFunctionFieldValuation_foldBaseField (σ σ' : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) (rc : StepRecord p w σ.toUniformizationState) (hrel : IsRamifiedStepFull p w σ σ' rc) :
    Desingularization.IsRankOneFunctionFieldValuation rc.κ1 (Desingularization.restrict w rc.l1) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvi, hxl, -, -, -, -, -, -, -, htriv, -, -, -, ⟨G, hG⟩,
    hl1, -⟩ := hrel
  have hl1' : rc.l1 = IntermediateField.adjoin rc.κ1 ((rc.κS : Set Ω) ∪ Set.range rc.xn ∪
      Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) := SetLike.coe_injective hl1
  refine ⟨?_, fun c hc => ?_, ?_⟩
  · rw [IntermediateField.essFiniteType_iff]
    refine ⟨G ∪ Finset.univ.image rc.xn ∪ Finset.univ.image (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω)), ?_⟩
    rw [hl1']
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union] at hz
      rcases hz with (hz | hz) | hz
      · apply IntermediateField.subset_adjoin
        left; left
        show z ∈ (rc.κS : Set Ω)
        rw [hG]; exact IntermediateField.subset_adjoin _ _ hz
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr hz))
      · exact IntermediateField.subset_adjoin _ _ (Or.inr hz)
    · rw [IntermediateField.adjoin_le_iff]
      rintro z ((hz | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · have hz' : z ∈ (IntermediateField.adjoin rc.κ1 (G : Set Ω) : Set Ω) := by
          rw [← hG]; exact hz
        refine IntermediateField.adjoin.mono _ _ _ ?_ hz'
        intro y hy; simp [hy]
      · apply IntermediateField.subset_adjoin; simp
      · apply IntermediateField.subset_adjoin; simp
  · have h1 := htriv c (fun h0 => hc (Subtype.ext h0))
    have e : Desingularization.restrict w rc.l1 (algebraMap rc.κ1 rc.l1 c) = w (c : Ω) := rfl
    rw [e]; exact h1
  · have hpos := MonomialFractions.rationalRank_pos_of_isRankOneFunctionFieldValuation σ.κ σ.l σ.vff
    have hmem : rc.xn ⟨0, hpos⟩ ∈ rc.l1 := by
      rw [hl1']; exact IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨_, rfl⟩))
    refine ⟨⟨_, hmem⟩, ?_, ?_⟩
    · simpa [Desingularization.restrict] using hvi.1 ⟨0, hpos⟩
    · simpa [Desingularization.restrict] using ne_of_lt (hxl ⟨0, hpos⟩)

end FoldBaseField

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.JacobianPBasis Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.RefinedCenterRing Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.FoldBaseField

variable {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem foldedNextCoordInInvariantSet_of_completionPBasis (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hRefinementLocal : RefinementRingLocalWithPBasis.{u} p) (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) :
    FoldedNextCoordInInvariantSet.{u} p := by
  intro Ω _ _ _ w hc κ₀ K₀ n₀ r₀ d₀ ψ σ σ' rc N τ hrel hinv hτ hM hf
  have hrel0 := hrel
  refine ⟨isRankOneFunctionFieldValuation_foldBaseField σ σ' rc hrel, ?_⟩
  obtain ⟨-, -, hSpS, -, -, -, href, -, -, ⟨-, hcSp⟩, -, -, ⟨ie, hie, hie1⟩, hζ1, ⟨ν, hζ⟩, -, -, hxn, -, -, hκS, -, -,
    hκ1, -, hκFF, -, -, -, -, S1₀, hS1₀, hS1ring, -, hbdM, -, hT⟩ := hrel
  obtain ⟨_, _, hdom, -, -⟩ := hSI Ω w hc σ'
  set R' := σ'.centerSubring with hR'
  set μ' := ∏ i, σ'.ch.boundary p w i with hμ'def
  have hw' : ∀ y : R', w (y : Ω) ≤ 1 := fun y => (hdom y).1
  have hμ'h : μ' ∈ adicCompletion w R' :=
    (completionSubring w R' hw').prod_mem fun i _ => mem_adicCompletion_of_mem w R' (boundary_mem_closure_centerLocalization w σ'.ch σ'.U i)
  have hτ' : ∀ i, τ i ∈ adicCompletion w R' := fun i => hM (hτ i)
  let L := pPowerSpanLocalizedSubring R' hw' hμ'h τ hτ'
  have hinvL : ∀ y ∈ L, y ≠ 0 → (∃ m : ℕ, μ' ^ m * y⁻¹ ∈ adicCompletion w R') → y⁻¹ ∈ L := fun y hy hy0 ⟨m, hm⟩ =>
    inv_mem_pPowerSpanLocalized R' hw' hμ'h τ hτ' hy hy0 hm
  have hunit : ∀ x : R', w (x : Ω) = 1 → (x : Ω)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState
  have hPinv := (isPPowerInvariant_refinedCenterRing_of_refinesMonomially hHat hRefinementLocal w hc σ rc.Sp τ href hinv hτ).1
  have hUh : σ.U ∈ adicCompletion w R' := hM (mem_adicCompletion_of_mem w σ.centerSubring (MonomialCompletionOfClosure.U_mem_centerRing σ.toUniformizationState))
  have hPh : adicCompletion w (refinedCenterRing p σ.toUniformizationState rc.Sp) ⊆ adicCompletion w R' :=
    StepCompletionInclusions.adicCompletion_subset_of_subset w (refinedCenterRing_le_completionSubring σ.toUniformizationState rc.Sp hunit hSpS hUh)
  have hbdden : ∀ i, ∃ m : ℕ, μ' ^ m * (rc.Sp.boundary p w i)⁻¹ ∈ adicCompletion w R' := fun i =>
    exists_pow_prod_mul_inv_mem_adicCompletion hw' (fun i => boundary_mem_closure_centerLocalization w σ'.ch σ'.U i) (fun i => boundary_ne_zero σ'.ch i) (hbdM i)
  have hPL : ∀ f ∈ adicCompletion w (refinedCenterRing p σ.toUniformizationState rc.Sp), f ∈ L :=
    adicCompletion_subset_pPowerSpanLocalized hw' τ (rc.Sp.boundary p w) (fun i => boundary_ne_zero rc.Sp i) hbdden hPh hPinv
  have hSpL : ∀ f ∈ rc.Sp.ambientSubring, f ∈ L := fun f hf =>
    hPL f (mem_adicCompletion_of_mem w _ (ambientSubring_le_refinedCenterRing σ.toUniformizationState rc.Sp hf))
  have hbdL : ∀ i, rc.Sp.boundary p w i ∈ L := fun i =>
    hSpL _ (Subalgebra.mem_map.2 ⟨((rc.Sp.x i : rc.Sp.S) : σ.l), (rc.Sp.x i).2, rfl⟩)
  have hbdiL : ∀ i, (rc.Sp.boundary p w i)⁻¹ ∈ L := fun i =>
    hinvL _ (hbdL i) (boundary_ne_zero rc.Sp i) (hbdden i)
  have hUL : σ.U ∈ L := hPL _ (mem_adicCompletion_of_mem w _ (U_mem_closure_centerLocalization rc.Sp σ.U))
  have hUcL : σ.U - rc.c ∈ L := L.sub_mem hUL (hSpL _ hcSp)
  have hPzL : ∀ a : Fin (Desingularization.rationalRank (Desingularization.restrict w σ.l)) → ℤ, (∏ i, rc.Sp.boundary p w i ^ a i) ∈ L := fun a =>
    L.prod_mem fun i _ => zpow_mem_of_mem_of_inv_mem L (hbdL i) (hbdiL i) (a i)
  have hP0 : (∏ i, rc.Sp.boundary p w i ^ ν i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (boundary_ne_zero rc.Sp i)
  have hPinvL : (∏ i, rc.Sp.boundary p w i ^ ν i)⁻¹ ∈ L := by
    have e : (∏ i, rc.Sp.boundary p w i ^ ν i)⁻¹ = ∏ i, rc.Sp.boundary p w i ^ (-ν i) := by
      rw [← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl fun i _ => (zpow_neg _ _).symm
    rw [e]; exact hPzL _
  have hζL : rc.ζ ∈ L := by
    rw [hζ, div_eq_mul_inv]; exact L.mul_mem (L.pow_mem hUcL _) hPinvL
  have hζ0 : rc.ζ ≠ 0 := fun h0 => by rw [h0, map_zero] at hζ1; exact zero_ne_one hζ1
  obtain ⟨S1p, hS1p, hrefp, -, -, -, ha1S, -, -, hw1S, hHas, hh1, hh1S, -, hsigW, hsigHom, hsig1, hsa1, -, -,
    hS1ph, -, -, hU0, hU1, hsigR, hζR', -, hmono, -, hmh1⟩ := hT hf
  have hζR : rc.ζ ∈ R' := MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hζR'
  have hζiL : rc.ζ⁻¹ ∈ L := hinvL _ hζL hζ0 ⟨0, by simpa using mem_adicCompletion_of_mem w R' (hunit ⟨_, hζR⟩ hζ1)⟩
  have he1 : 1 ≤ rc.e := by rw [hie]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hUc0 : σ.U - rc.c ≠ 0 := by
    intro h0
    apply hζ0
    rw [hζ, h0, zero_pow (by omega), zero_div]
  have hUciL : (σ.U - rc.c)⁻¹ ∈ L := by
    have e : (σ.U - rc.c)⁻¹ = (σ.U - rc.c) ^ (rc.e - 1) * rc.ζ⁻¹ * (∏ i, rc.Sp.boundary p w i ^ ν i)⁻¹ := by
      obtain ⟨k, hk⟩ : ∃ k, rc.e = k + 1 := ⟨rc.e - 1, by omega⟩
      rw [hζ, inv_div, hk, Nat.add_sub_cancel, pow_succ]
      have hk0 : (σ.U - rc.c) ^ k ≠ 0 := pow_ne_zero _ hUc0
      field_simp
    rw [e]; exact L.mul_mem (L.mul_mem (L.pow_mem hUcL _) hζiL) hPinvL
  have hxnL : ∀ k, rc.xn k ∈ L := fun k => by
    obtain ⟨a, b, hab⟩ := hxn k
    rw [hab]; exact L.mul_mem (hPzL a) (zpow_mem_of_mem_of_inv_mem L hUcL hUciL b)
  have hyL : ∀ i, ((rc.Sp.y i : rc.Sp.S) : Ω) ∈ L := fun i =>
    hSpL _ (Subalgebra.mem_map.2 ⟨((rc.Sp.y i : rc.Sp.S) : σ.l), (rc.Sp.y i).2, rfl⟩)
  have hκSL : ∀ x ∈ rc.κS, x ∈ L := fun x hx =>
    hPL x (JacobianPBasis.adicCompletion_mono (ambientSubring_le_refinedCenterRing σ.toUniformizationState rc.Sp) (hκS x hx))
  let LS : Subalgebra rc.κS Ω :=
    { carrier := {z | z ∈ L}
      mul_mem' := fun {x y} hx hy => L.mul_mem hx hy
      add_mem' := fun {x y} hx hy => L.add_mem hx hy
      one_mem' := L.one_mem
      zero_mem' := L.zero_mem
      algebraMap_mem' := fun c => hκSL (c : Ω) c.2 }
  have hadj : Algebra.adjoin rc.κS (Set.range rc.xn ∪ Set.range (fun i => ((rc.Sp.y i : rc.Sp.S) : Ω))) ≤ LS := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · exact hxnL k
    · exact hyL i
  have hκ1L : ∀ x ∈ rc.κ1, x ∈ L := fun x hx => hκSL x (hκ1 hx)
  have hS1pr : ∀ f ∈ S1₀.ambientSubring, f ∈ S1p.ambientSubring := StepCompletionInclusions.ambientSubring_subset_of_isDenRefinement hrefp.1
  have hS1L' : ∀ f ∈ S1₀.ambientSubring, f ∈ L := by
    intro f hf
    obtain ⟨g, hg, h, hh, hw1, rfl⟩ := (hS1ring f).1 hf
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hw1; exact zero_ne_one hw1
    have hhi : h⁻¹ ∈ S1₀.ambientSubring := (hS1ring _).2 ⟨1, Subalgebra.one_mem _, h, hh, hw1, (one_div h).symm⟩
    rw [div_eq_mul_inv]
    exact L.mul_mem (hadj hg) (hinvL _ (hadj hh) hh0 ⟨0, by simpa using hS1ph (hS1pr _ hhi)⟩)
  have hs1den : ∀ i, ∃ m : ℕ, μ' ^ m * (S1p.boundary p w i)⁻¹ ∈ adicCompletion w R' := by
    intro i
    set t := S1p.boundary p w i with htdef
    have htS : t ∈ S1p.ambientSubring := Subalgebra.mem_map.mpr ⟨((S1p.x i : S1p.S) : rc.l1), (S1p.x i).2, rfl⟩
    have htH : t ∈ adicCompletion w S1p.ambientSubring := mem_adicCompletion_of_mem _ _ htS
    obtain ⟨gl, hgl, hgm⟩ := hmono i
    obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' (coe_mem_closure_centerLocalization σ'.ch σ'.U) hgm
    rw [hgl, ← htdef] at hm
    obtain ⟨H0, -, -, H3, H4, -, -⟩ := hHas
    by_cases hwc : t = rc.w1
    · cases hwl : rc.w1log
      · exfalso
        rcases H3 with ⟨h1, _⟩ | ⟨_, ⟨j, hj⟩ | ⟨j, hj⟩⟩
        · rw [hwl] at h1; exact Bool.false_ne_true h1
        · exact StepCompletionInclusions.boundary_ne_param S1p i j (hwc.trans hj)
        · exact StepCompletionInclusions.boundary_ne_residueCoord S1p i j (hwc.trans hj)
      · have hU := hU1 hwl
        rw [hwc] at hm
        have hs0 : rc.sig1 rc.w1 ≠ 0 := by
          intro h0
          have h2 := σ'.hU
          rw [hU, h0, div_zero, zero_sub, Valuation.map_neg, map_one] at h2
          exact lt_irrefl _ h2
        have ht : t = rc.sig1 rc.w1 * (1 + σ'.U) := by rw [hwc, hU]; field_simp; ring
        have hu : 1 + σ'.U ∈ R' := R'.add_mem R'.one_mem (MonomialCompletionOfClosure.U_mem_centerRing σ'.toUniformizationState)
        have hu1 : w (1 + σ'.U) = 1 := Valuation.map_one_add_of_lt w σ'.hU
        have hui : (1 + σ'.U)⁻¹ ∈ R' := StepCompletionInclusions.inv_mem_centerRing_of_valuation_eq_one σ'.toUniformizationState ⟨_, hu⟩ hu1
        refine ⟨m, mem_adicCompletion_of_mem w R' ?_⟩
        rw [ht, mul_inv, ← mul_assoc]; exact R'.mul_mem hm hui
    · have hser : ValuationHasSum w (fun j => rc.DD1 j t * rc.δ1 ^ j) t := by
        have := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => rc.DD1 j t * rc.δ1 ^ j) (fun j hj => by
          show rc.DD1 j t * rc.δ1 ^ j = 0
          rw [H4 j hj t hwc (Or.inl ⟨i, rfl⟩), zero_mul])
        simpa [H0 t htH] using this
      have hst : rc.sig1 t = t := ValuationSummation.valuationHasSum_unique w (hsigW t htS) hser
      rw [hst] at hm
      exact ⟨m, mem_adicCompletion_of_mem w R' hm⟩
  have hS1pL := localization_mem_of_isDenRefinement S1₀ S1p hrefp.1 L (StepCompletionInclusions.completionSubring w R')
    (fun z hz => hS1L' _ (mem_ambientSubring_of_mem_map_base S1₀ (Subalgebra.mem_map.2 ⟨z, hz, rfl⟩)))
    (fun c => hκ1L _ c.2)
    (fun s => hS1ph (Subalgebra.mem_map.2 ⟨_, s.2, rfl⟩)) (fun y hy hy0 h => hinvL y hy hy0 h) hs1den
  have hw1L : rc.w1 ∈ L := by
    obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.mp hw1S
    rw [← hzw]; exact hS1pL ⟨z, hz⟩
  have hS1pL' : ∀ f ∈ S1p.ambientSubring, f ∈ L := fun f hf' => by
    obtain ⟨z, hz, hzw⟩ := Subalgebra.mem_map.mp hf'
    rw [← hzw]; exact hS1pL ⟨z, hz⟩
  have hsig0 : rc.sig1 0 = 0 := by
    have h := (hsigHom 0 S1p.ambientSubring.zero_mem 0 S1p.ambientSubring.zero_mem).2
    rw [add_zero] at h; linear_combination -h
  have hsigpow : ∀ g ∈ S1p.ambientSubring, ∀ n : ℕ, rc.sig1 (g ^ n) = rc.sig1 g ^ n := fun g hg n => by
    induction n with
    | zero => simpa using hsig1
    | succ n ih => rw [pow_succ, (hsigHom _ (S1p.ambientSubring.pow_mem hg n) g hg).1, ih, pow_succ]
  let sigR : S1p.ambientSubring →+* Ω :=
    { toFun := fun g => rc.sig1 (g : Ω)
      map_one' := hsig1
      map_mul' := fun a b => (hsigHom a a.2 b b.2).1
      map_zero' := hsig0
      map_add' := fun a b => (hsigHom a a.2 b b.2).2 }
  have hpL : ∀ z : S1p.ambientSubring, sigR z ^ p ∈ L := by
    intro z
    show rc.sig1 (z : Ω) ^ p ∈ L
    have hy : rc.sig1 (z : Ω) ∈ adicCompletion w R' := mem_adicCompletion_of_mem w R' (MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring (hsigR ⟨z, z.2, rfl⟩))
    refine mem_pPowerSpanLocalized_of_mem_pPowerSpan R' hw' hμ'h τ ?_
    have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) hy
    simpa using this
  have hcL : ∀ i, S1p.absoluteCoords p w i ≠ rc.w1 →
      sigR ⟨S1p.absoluteCoords p w i, ExchangeChartCoordinates.absoluteCoords_mem_ambientSubring S1p i⟩ ∈ L := by
    intro i hne
    show rc.sig1 (S1p.absoluteCoords p w i) ∈ L
    have htS := ExchangeChartCoordinates.absoluteCoords_mem_ambientSubring S1p i
    obtain ⟨H0, -, -, -, H4, -, -⟩ := hHas
    have hser : ValuationHasSum w (fun j => rc.DD1 j (S1p.absoluteCoords p w i) * rc.δ1 ^ j) (S1p.absoluteCoords p w i) := by
      have := StepCompletionInclusions.valuationHasSum_sum_range_of_eventually_zero w 1 (a := fun j => rc.DD1 j (S1p.absoluteCoords p w i) * rc.δ1 ^ j) (fun j hj => by
        show rc.DD1 j (S1p.absoluteCoords p w i) * rc.δ1 ^ j = 0
        rw [H4 j hj _ hne (ExchangeChartCoordinates.absoluteCoords_eq_boundary_or_param_or_residueCoord S1p i), zero_mul])
      simpa [H0 _ (mem_adicCompletion_of_mem _ _ htS)] using this
    rw [ValuationSummation.valuationHasSum_unique w (hsigW _ htS) hser]
    exact hS1pL' _ htS
  have haL : sigR ⟨rc.a1, ha1S⟩ ∈ L := by
    show rc.sig1 rc.a1 ∈ L
    rw [ValuationSummation.valuationHasSum_unique w (hsigW _ ha1S) hsa1]
    exact L.pow_mem hζL _
  have hsh0 : rc.sig1 rc.h1 ≠ 0 := AdicCompletionMembership.ne_zero_of_isMonomialInCompletion w _ _ (fun i => boundary_ne_zero σ'.ch i)
    (StepCompletionInclusions.isMonomialInCompletion_of_isMonomialInChart σ'.ch (fun f hf => MonomialCompletionOfClosure.mem_centerRing_of_mem_ambientSubring hf) hmh1)
  have hshp : (rc.sig1 rc.h1)⁻¹ ^ p ∈ L := by
    obtain ⟨gl, hgl, hgm⟩ := hmh1
    obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' (coe_mem_closure_centerLocalization σ'.ch σ'.U) hgm
    rw [hgl] at hm
    refine ⟨m, ?_⟩
    have := frobenius_mul_mem_pPowerSpan R' hw' τ ((pPowerSpanSubring (p := p) R' hw' τ hτ').one_mem) (mem_adicCompletion_of_mem w R' hm)
    rw [mul_one, mul_pow, ← pow_mul, mul_comm m p] at this
    exact this
  have hx0 : rc.w1log = true → sigR ⟨rc.w1, hw1S⟩ ≠ 0 := by
    intro hwl h0
    have h2 := σ'.hU
    rw [hU1 hwl, show rc.sig1 rc.w1 = 0 from h0, div_zero, zero_sub, Valuation.map_neg, map_one] at h2
    exact lt_irrefl _ h2
  have hxL : rc.sig1 rc.w1 ∈ L :=
    ringHom_apply_coord_mem_of_pow_mem S1p hκFF (isRankOneFunctionFieldValuation_foldBaseField σ σ' rc hrel0) L sigR ⟨rc.w1, hw1S⟩ rc.w1log rc.DD1 hHas hcL hpL
      ⟨rc.a1, ha1S⟩ haL ⟨rc.h1, hh1S⟩ hh1 hsh0 hshp hx0
  cases hwl : rc.w1log
  · rw [hU0 hwl]; exact L.sub_mem hw1L hxL
  · have hU := hU1 hwl
    obtain ⟨i, hi⟩ : ∃ i, rc.w1 = S1p.boundary p w i := by
      rcases hHas.2.2.2.1 with ⟨-, hi⟩ | ⟨h1, -⟩
      · exact hi
      · rw [hwl] at h1; exact absurd h1 (by decide)
    obtain ⟨gl, hgl, hgm⟩ := hmono i
    obtain ⟨m, hm⟩ := exists_pow_boundary_mul_inv_mem_of_isUnitTimesMonomial σ'.ch R' (coe_mem_closure_centerLocalization σ'.ch σ'.U) hgm
    rw [hgl, ← hi] at hm
    have hs0 : rc.sig1 rc.w1 ≠ 0 := by
      intro h0
      have h2 := σ'.hU
      rw [hU, h0, div_zero, zero_sub, Valuation.map_neg, map_one] at h2
      exact lt_irrefl _ h2
    rw [hU, div_eq_mul_inv]
    exact L.sub_mem (L.mul_mem hw1L (hinvL _ hxL hs0 ⟨m, mem_adicCompletion_of_mem w R' hm⟩)) L.one_mem

variable (p) in
theorem foldedNextCoordInInvariantSet : FoldedNextCoordInInvariantSet.{u} p :=
  foldedNextCoordInInvariantSet_of_completionPBasis (completionPBasisOfPBasisOfAdicFiner p) (refinementRingLocalWithPBasis (p := p)) (centerRingIsLocalNoetherianAdicWithPBasis (p := p))

variable (p) in
theorem boundaryPSpanningStableUnderStepKind_isRamifiedStepFull :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRamifiedStepFull p w σ σ' rc) :=
  boundaryPSpanningStableUnderStepKind_isRamifiedStepFull_of_foldedNextCoord (p := p) (foldedNextCoordInInvariantSet p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
