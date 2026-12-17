import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.GenericPoint

variable (Y : Scheme.{u})

noncomputable def fromSpecStalkGenericPoint (x : Y) [IsDomain (Y.presheaf.stalk x)] : Y :=
  Y.fromSpecStalk x (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Y.presheaf.stalk x))

theorem irreducibleComponent_eq_closure_of_isDomain_stalk (x : Y) [IsDomain (Y.presheaf.stalk x)] {Z : Set Y} (hZ : Z ∈ irreducibleComponents Y) (hx : x ∈ Z) :
    Z = closure {fromSpecStalkGenericPoint Y x} := by
  have hZc := isClosed_of_mem_irreducibleComponents Z hZ
  have hη : IsGenericPoint hZ.1.genericPoint Z := hZ.1.isGenericPoint_genericPoint hZc
  have h1 : hZ.1.genericPoint ∈ Set.range (Y.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact hη.specializes hx
  obtain ⟨p, hp⟩ := h1
  have h2 : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Y.presheaf.stalk x)) ⤳ (p : PrimeSpectrum (Y.presheaf.stalk x)) :=
    (PrimeSpectrum.le_iff_specializes _ _).1 (show (⊥ : Ideal _) ≤ _ from bot_le)
  have h3 : fromSpecStalkGenericPoint Y x ⤳ hZ.1.genericPoint := by
    rw [← hp]; exact h2.map (Y.fromSpecStalk x).continuous
  have h4 : Z ⊆ closure {fromSpecStalkGenericPoint Y x} := by
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.2 h3.mem_closure) isClosed_closure
  exact Set.Subset.antisymm h4 (hZ.2 isIrreducible_singleton.closure h4)

theorem exists_isIso_sigmaDesc_integral_opens [IsNoetherian Y] [∀ x : Y, IsDomain (Y.presheaf.stalk x)] :
    ∃ (h : ℕ) (U : Fin h → Y.Opens), (∀ i, IsIntegral (U i : Scheme.{u})) ∧
      IsIso (Limits.Sigma.desc fun i => (U i).ι) := by
  have hfin : (irreducibleComponents Y).Finite := finite_irreducibleComponents_of_isNoetherian
  have heq : ∀ Z ∈ irreducibleComponents Y, ∀ Z' ∈ irreducibleComponents Y, ∀ x, x ∈ Z → x ∈ Z' → Z = Z' :=
    fun Z hZ Z' hZ' x hx hx' => (irreducibleComponent_eq_closure_of_isDomain_stalk Y x hZ hx).trans (irreducibleComponent_eq_closure_of_isDomain_stalk Y x hZ' hx').symm
  have hopen : ∀ Z ∈ irreducibleComponents Y, IsOpen Z := by
    intro Z hZ
    have hc : IsClosed (⋃ Z' ∈ irreducibleComponents Y \ {Z}, Z') :=
      (hfin.subset Set.sdiff_subset).isClosed_biUnion fun Z' h => isClosed_of_mem_irreducibleComponents Z' h.1
    have : Z = (⋃ Z' ∈ irreducibleComponents Y \ {Z}, Z')ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      constructor
      · intro hx Z' hZ' hx'
        exact hZ'.2 (heq Z' hZ'.1 Z hZ x hx' hx)
      · intro hx
        by_contra hxZ
        refine hx (irreducibleComponent x) ⟨irreducibleComponent_mem_irreducibleComponents x, fun h => hxZ ?_⟩ mem_irreducibleComponent
        rw [← (show irreducibleComponent x = Z from h)]
        exact mem_irreducibleComponent
    rw [this]
    exact hc.isOpen_compl
  have : Finite ↥(irreducibleComponents Y) := hfin.to_subtype
  obtain ⟨h, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥(irreducibleComponents Y)
  let U : Fin h → Y.Opens := fun i => ⟨(e.symm i).1, hopen _ (e.symm i).2⟩
  have hred : IsReduced Y := isReduced_of_isReduced_stalk Y
  refine ⟨h, U, fun i => ?_, ?_⟩
  · have : IrreducibleSpace ↥(U i : Scheme.{u}) := Subtype.irreducibleSpace (e.symm i).2.1
    exact isIntegral_of_irreducibleSpace_of_isReduced (U i : Scheme.{u})
  · rw [isIso_iff_isOpenImmersion_and_surjective]
    constructor
    · refine isOpenImmersion_sigmaDesc _ _ fun i j hij => ?_
      show Disjoint (Set.range (U i).ι) (Set.range (U j).ι)
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, Set.disjoint_left]
      intro x hx hx'
      exact hij (e.symm.injective (Subtype.ext (heq _ (e.symm i).2 _ (e.symm j).2 x hx hx')))
    · refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
      rw [Set.eq_univ_iff_forall]
      intro x
      rw [Set.mem_iUnion]
      refine ⟨e ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩, ?_⟩
      rw [Scheme.Opens.range_ι]
      show x ∈ (e.symm (e _)).1
      rw [e.symm_apply_apply]
      exact mem_irreducibleComponent

end Desingularization.SemistableReduction.SemistableCharts.GenericPoint
