import Desingularization.SemistableReduction.OrthonormalFrames.TaylorSupNormBounds
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

def algebraicSubfield {F : Subfield P} (R0 : Subalgebra F P) : Subfield P where
  carrier := {x | IsAlgebraic R0 x}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isAlgebraic_one
  add_mem' ha hb := ha.add hb
  zero_mem' := isAlgebraic_zero
  neg_mem' {x} ha := by
    have := (isAlgebraic_zero (R := R0) (A := P)).sub ha
    simpa using this
  inv_mem' x ha := IsAlgebraic.inv_iff.2 ha

theorem not_algebraicIndependent_of_card_eq_succ (T : HullSetting p η n n' j m) {ι : Type} [Fintype ι] (hι : Fintype.card ι = m + 1)
    (z : ι → P)
    (hz : ∀ i, z i ∈ T.K' ⊔ η.fieldRange.toSubfield) : ¬ AlgebraicIndependent T.K' z := by
  classical
  intro hind
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis T.B₀ K
  have hcard : Cardinal.mk s ≤ m := by rw [hs.cardinalMk_eq_trdeg]; exact T.trd
  set S0 : Set P := η '' s with hS0
  set R0 : Subalgebra T.K' P := Algebra.adjoin T.K' S0 with hR0
  have hK' : ∀ x ∈ T.K', IsAlgebraic R0 x := fun x hx => by
    have : x = algebraMap R0 P (algebraMap T.K' R0 ⟨x, hx⟩) := rfl
    rw [this]; exact isAlgebraic_algebraMap _
  have hmem : ∀ x : Algebra.adjoin T.B₀ (Set.range ((↑) : s → K)), η x ∈ R0 := by
    intro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨t, t.2, rfl⟩
    | algebraMap b =>
      have hb : η (algebraMap T.B₀ K b) ∈ T.K' := T.B₀_le _ b.2
      have : η (algebraMap T.B₀ K b) = algebraMap T.K' P ⟨_, hb⟩ := rfl
      rw [this]; exact R0.algebraMap_mem _
    | add x y _ _ hx hy => rw [map_add]; exact R0.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact R0.mul_mem hx hy
  set θ : Algebra.adjoin T.B₀ (Set.range ((↑) : s → K)) →+* R0 :=
    RingHom.codRestrict ((η : K →+* P).comp (Algebra.adjoin T.B₀ (Set.range ((↑) : s → K))).val.toRingHom)
      R0 hmem
  have hθ : Function.Injective θ := fun a b hab => by
    have := congrArg (fun x : R0 => (x : P)) hab
    exact Subtype.ext (η.toRingHom.injective this)
  have hη : ∀ h : K, IsAlgebraic R0 (η h) := fun h => by
    have halg := (hs.isAlgebraic).isAlgebraic h
    exact halg.ringHom_of_comp_eq θ η hθ (by ext x; rfl)
  have hF : T.K' ⊔ η.fieldRange.toSubfield ≤ algebraicSubfield R0 := by
    refine sup_le (fun x hx => hK' x hx) ?_
    rintro x ⟨h, rfl⟩
    exact hη h
  haveI : FaithfulSMul T.K' P := (faithfulSMul_iff_algebraMap_injective _ _).2
    (algebraMap T.K' P).injective
  have hI : (AlgebraicIndependent.matroid T.K' P).Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.2 hind.to_subtype_range
  have hsub : Set.range z ⊆ (AlgebraicIndependent.matroid T.K' P).closure S0 := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact hF (hz i)
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := (AlgebraicIndependent.matroid T.K' P).eRk_le_encard S0
  have h3 : S0.encard ≤ s.encard := Set.encard_image_le _ _
  have h4 : s.encard ≤ m := by
    have hfin : s.Finite := Set.finite_coe_iff.1
      (Cardinal.lt_aleph0_iff_finite.1 (lt_of_le_of_lt hcard (Cardinal.natCast_lt_aleph0 (n := m))))
    rw [← hfin.cast_ncard_eq]
    norm_cast
    rw [← Nat.card_coe_set_eq]
    have h := Cardinal.toNat_le_toNat hcard (Cardinal.natCast_lt_aleph0 (n := m))
    simp only [Cardinal.toNat_natCast] at h
    exact h
  have h5 : (Set.range z).encard = m + 1 := by
    rw [← Set.image_univ, hind.injective.injOn.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, hι]; simp
  have := h1.trans (h2.trans (h3.trans h4))
  rw [h5] at this
  norm_cast at this
  omega

end

end Desingularization.SemistableReduction.AffinoidFrames.ShiftedMonomials
