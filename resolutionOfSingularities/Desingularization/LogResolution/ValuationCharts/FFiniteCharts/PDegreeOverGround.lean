import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.AdaptedProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.CofinalProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialLogJacobian
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

noncomputable def fieldOverGround {κ : Subfield Ω} {K : IntermediateField k Ω} (h : IsFinGenOverGround κ w K) : IntermediateField κ Ω :=
  overGround κ K fun c hc => h.choose_spec.le_toSubalgebra (h.choose_spec.ground_subset c hc)

theorem mem_fieldOverGround {κ : Subfield Ω} {K : IntermediateField k Ω} (h : IsFinGenOverGround κ w K) {f : Ω} : f ∈ fieldOverGround h ↔ f ∈ K := Iff.rfl

noncomputable def corank (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (L : IntermediateField κ Ω) : ℕ :=
  (Algebra.trdeg κ L).toNat - Desingularization.rationalRank (Desingularization.restrict w L) - Desingularization.residueTrdeg κ (Desingularization.restrict w L)

theorem isFinGenOverGround_sup_adjoin (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {κ : Subfield Ω} {K : IntermediateField k Ω}
    (h : IsFinGenOverGround κ w K) (a : Ω) : IsFinGenOverGround κ w (K ⊔ k⟮a⟯) := by
  obtain ⟨A, hA⟩ := h
  rcases le_total (w a) 1 with h1 | h1
  · have := hA.sup_adjoin hw {a} (by simpa using h1)
    rw [Finset.coe_singleton] at this
    exact ⟨_, this⟩
  · have := hA.sup_adjoin hw {a⁻¹} (by simpa using inv_le_one_of_one_le₀ h1)
    have e : k⟮a⁻¹⟯ = k⟮a⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k a)))
      (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self k a⁻¹)))
    rw [Finset.coe_singleton, e] at this
    exact ⟨_, this⟩

variable [hq : Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]

theorem exists_hasPDegree_of_isAffineModel {κ : Subfield Ω} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) :
    ∃ e, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) κ e := by
  obtain ⟨_, h⟩ := hA.1.2.1
  exact (hasUniquePDegreeOfFrobeniusFinite (ringExpChar Ω) κ h).1

theorem hasPDegree_unique {F : Type u} [Field F] [CharP F (ringExpChar Ω)] {m n : ℕ}
    (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) F m) (h' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) F n) : m = n :=
  (hasUniquePDegreeOfFrobeniusFinite (ringExpChar Ω) F (frobeniusFiniteOfHasPDegree (ringExpChar Ω) F m h)).2 m n h h'

theorem hasPDegree_add_trdeg_overGround (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) {e : ℕ} (he : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) κ e) : ∃ n : ℕ,
    Algebra.trdeg κ (overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc))) = n ∧
      Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) K (e + n) := by
  haveI := essFiniteType_overGround hk hA
  set L := overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc))
  haveI : CharP L (ringExpChar Ω) :=
    (RingHom.charP_iff_charP L.val.toRingHom (ringExpChar Ω)).2 inferInstance
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_trdeg_eq_nat L
  exact ⟨n, hn, Desingularization.LogResolution.PBasisDegree.PDegree.pDegreeAddTrdeg (ringExpChar Ω) κ L e n he hn⟩

theorem isThick_iff_of_isGaussTuple (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K K' : IntermediateField k Ω}
    (h : IsFinGenOverGround κ w K) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple w K a) (hK' : K' = K ⊔ adjoin k (Set.range a)) :
    IsThick w K ↔ IsThick w K' := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨e, he⟩ := exists_hasPDegree_of_isAffineModel hA
  obtain ⟨n, -, t, ht⟩ := hasPDegree_add_trdeg_overGround hk hA he
  exact (isPBasis_append_and_isThick_iff_of_isGaussTuple (ringExpChar Ω) hG hK' (hK' ▸ le_sup_left)
    (fun i => hK' ▸ (le_sup_right : adjoin k (Set.range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)) t ht).2

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
