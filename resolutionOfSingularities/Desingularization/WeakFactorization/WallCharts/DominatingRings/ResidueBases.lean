import Desingularization.WeakFactorization.WallCharts.OrbitBoundProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open MvPolynomial IsLocalRing
namespace Desingularization.WeakFactorization.WallCharts.DominatingRings
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem aeval_sub_mem_maximalIdeal (S : Subalgebra k L) [IsLocalRing S] {σ : Type*} (g g' : σ → S)
    (h : ∀ s, g s - g' s ∈ maximalIdeal S) (q : MvPolynomial σ k) :
    aeval g q - aeval g' q ∈ maximalIdeal S := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' =>
    have e : aeval g (p + p') - aeval g' (p + p') =
        (aeval g p - aeval g' p) + (aeval g p' - aeval g' p') := by
      simp only [map_add]; ring
    rw [e]
    exact add_mem hp hp'
  | mul_X p s hp =>
    have e : aeval g (p * X s) - aeval g' (p * X s) =
        (aeval g p - aeval g' p) * g s + aeval g' p * (g s - g' s) := by
      simp only [map_mul, aeval_X]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h s))

theorem isUnit_map (i : K →ₐ[k] L) {R0 : Subalgebra k K} {S : Subalgebra k L} (hc : S.comap i = R0) {x : K}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn R0 x) : _root_.Desingularization.LogRegularModels.IsUnitIn S (i x) := by
  subst hc
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨(Subalgebra.mem_comap _ _ _).1 h1, (map_ne_zero i).2 h2, ?_⟩
  rw [← map_inv₀]
  exact (Subalgebra.mem_comap _ _ _).1 h3

theorem isUnit_of_map (i : K →ₐ[k] L) {R0 : Subalgebra k K} {S : Subalgebra k L} (hc : S.comap i = R0) {x : K}
    (hx : _root_.Desingularization.LogRegularModels.IsUnitIn S (i x)) : _root_.Desingularization.LogRegularModels.IsUnitIn R0 x := by
  subst hc
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨(Subalgebra.mem_comap _ _ _).2 h1, fun h0 => h2 (by rw [h0, map_zero]), ?_⟩
  refine (Subalgebra.mem_comap _ _ _).2 ?_
  rw [map_inv₀]
  exact h3

theorem map_mem_nonunits (i : K →ₐ[k] L) {R0 : Subalgebra k K} {S : Subalgebra k L} (hc : S.comap i = R0) {x : K}
    (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R0) : i x ∈ _root_.Desingularization.LogRegularModels.nonUnits S := by
  obtain ⟨hxR, hxU⟩ := hx
  refine ⟨?_, fun hU => hxU (DominatingRings.isUnit_of_map i hc hU)⟩
  rw [← hc] at hxR
  exact (Subalgebra.mem_comap _ _ _).1 hxR

private lemma isUnitIn_coe_iff_isUnit (S : Subalgebra k L) (x : S) :
    _root_.Desingularization.LogRegularModels.IsUnitIn S (x : L) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(x : L)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    show (x : L) * (x : L)⁻¹ = 1
    exact mul_inv_cancel₀ h0
  · rintro ⟨u, rfl⟩
    have hmul : ((u : S) : L) * ((u⁻¹ : Sˣ) : S) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : S).2, left_ne_zero_of_mul_eq_one hmul, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Sˣ) : S).2

private lemma coe_mem_nonUnits_iff_mem_maximalIdeal (S : Subalgebra k L) [IsLocalRing S] (x : S) :
    (x : L) ∈ _root_.Desingularization.LogRegularModels.nonUnits S ↔ x ∈ maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit]
  exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩

theorem isResidueBasis_map (i : K →ₐ[k] L) {R0 : Subalgebra k K} {S : Subalgebra k L} [IsLocalRing S]
    (hc : S.comap i = R0) (hgen : ∀ f ∈ S, ∃ r ∈ R0, f - i r ∈ _root_.Desingularization.LogRegularModels.nonUnits S) {d : ℕ} {W : Fin d → K}
    (hW : _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis R0 W) : _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis S (fun j => i (W j)) := by
  obtain ⟨hW1, hW2⟩ := hW
  refine ⟨fun p hp => ?_, fun f hf => ?_⟩
  · rw [← MvPolynomial.comp_aeval_apply]
    exact DominatingRings.isUnit_map i hc (hW1 p hp)
  · obtain ⟨r, hr, hfr⟩ := hgen f hf
    obtain ⟨q, hq0, hq⟩ := hW2 r hr
    refine ⟨q, hq0, ?_⟩
    have hWS : ∀ j, i (W j) ∈ S := by
      intro j
      have hj : W j ∈ R0 := by
        have := (hW1 (X j) (MvPolynomial.X_ne_zero j)).1
        rwa [aeval_X] at this
      rw [← hc] at hj
      exact (Subalgebra.mem_comap _ _ _).1 hj
    have hirS : i r ∈ S := by
      rw [← hc] at hr
      exact (Subalgebra.mem_comap _ _ _).1 hr
    let g : Option (Fin d) → S := fun o => ⟨Option.elim o f (fun j => i (W j)), by
      cases o with
      | none => exact hf
      | some j => exact hWS j⟩
    let g' : Option (Fin d) → S := fun o => ⟨Option.elim o (i r) (fun j => i (W j)), by
      cases o with
      | none => exact hirS
      | some j => exact hWS j⟩
    have hgg : ∀ o, g o - g' o ∈ maximalIdeal S := by
      intro o
      cases o with
      | none =>
        rw [← coe_mem_nonUnits_iff_mem_maximalIdeal]
        exact hfr
      | some j =>
        have e : g (some j) - g' (some j) = 0 := by
          apply Subtype.ext
          show i (W j) - i (W j) = 0
          exact sub_self _
        rw [e]
        exact zero_mem _
    have key := DominatingRings.aeval_sub_mem_maximalIdeal S g g' hgg q
    have eg : ((aeval g q : S) : L) = aeval (fun o => Option.elim o f (fun j => i (W j))) q := by
      rw [show ((aeval g q : S) : L) = S.val (aeval g q) from rfl, MvPolynomial.comp_aeval_apply]
      rfl
    have eg' : ((aeval g' q : S) : L) = i (aeval (fun o => Option.elim o r W) q) := by
      rw [show ((aeval g' q : S) : L) = S.val (aeval g' q) from rfl, MvPolynomial.comp_aeval_apply,
        MvPolynomial.comp_aeval_apply]
      have hfun : (fun o => S.val (g' o)) = fun o => i (Option.elim o r W) := by
        funext o
        cases o <;> rfl
      rw [hfun]
    have hg' : aeval g' q ∈ maximalIdeal S := by
      rw [← coe_mem_nonUnits_iff_mem_maximalIdeal, eg']
      exact DominatingRings.map_mem_nonunits i hc hq
    have hgm : aeval g q ∈ maximalIdeal S := by
      have := add_mem key hg'
      rwa [sub_add_cancel] at this
    rw [← eg, coe_mem_nonUnits_iff_mem_maximalIdeal]
    exact hgm

end Desingularization.WeakFactorization.WallCharts.DominatingRings
