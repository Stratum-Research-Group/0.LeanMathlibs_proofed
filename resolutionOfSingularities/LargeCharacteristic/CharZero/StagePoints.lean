import LargeCharacteristic.Stage.Chain

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENNReal

namespace LargeCharacteristic.CharZero

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData}

theorem eftLocal_of_isPoint (hX : ResolutionHypotheses d f) (st : Stage X)
    (hst : st.IsPhaseOne U₀ II ∨ st.IsPhaseTwo U₀ II) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : (st.affine U).IsPoint q) :
    letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    haveI := hq.1
    EFTLocal k d (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞) := by
  have hS : (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 := by
    rcases hst with h | h
    · exact ⟨(h U).1, (h U).2.1, (h U).2.2.1⟩
    · exact ⟨(h U).1, (h U).2.1, (h U).2.2.1⟩
  obtain ⟨h1, h2, h3⟩ := hS
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  have _ := hq.1
  have _ : Algebra.FiniteType k Γ(X, U) := finiteType_affineOpen f hX.2.2.1 U
  have hdimR : ringKrullDim Γ(X, U) ≤ (d : WithBot ℕ∞) :=
    (ringKrullDim_affineOpen_le U).trans hX.2.2.2.2
  have hdim := ((st.affine U).ringKrullDim_localization_le (k := k) h1 h2 h3 q hq).trans hdimR
  refine ⟨⟨inferInstance, (st.affine U).isDomain_localization h3 q hq.2.2,
    (st.affine U).essFiniteType_localization (k := k) h1 q, ?_,
    (st.affine U).exists_isUnit_aeval (k := k) h2 q hq⟩, hdim⟩
  exact hdim.trans (by exact_mod_cast Nat.le_succ d)

theorem indexSet_finite (hX : ResolutionHypotheses d f) (st : Stage X)
    (hst : st.IsPhaseTwo U₀ II) :
    st.indexSet.Finite ∧ 0 ∉ st.indexSet ∧ ∀ n, (st.groupsOfIndex n).Finite := by
  have _ : QuasiCompact f := hX.2.2.2.1
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have hfin := st.finite_degreeSets fun U => (hst U).1
  have hgroups : {M : AddSubgroup (Fin st.r → ℤ) | ∃ (U : X.affineOpens)
      (q : Ideal (st.affine U).algebra), (st.affine U).IsPoint q ∧ degreeGroup q = M}.Finite := by
    refine (hfin.image AddSubgroup.closure).subset ?_
    rintro M ⟨U, q, hq, rfl⟩
    exact ⟨degreeSet q, ⟨U, q, hq, rfl⟩, rfl⟩
  refine ⟨(hgroups.image AddSubgroup.index).subset ?_, ?_, fun n => hgroups.subset ?_⟩
  · rintro n ⟨U, q, hq, rfl⟩
    exact ⟨degreeGroup q, ⟨U, q, hq, rfl⟩, rfl⟩
  · rintro ⟨U, q, hq, h0⟩
    exact (st.affine U).degreeGroup_index_ne_zero (hst U).2.1 q hq h0
  · rintro M ⟨U, q, hq, hM, -⟩
    exact ⟨U, q, hq, hM⟩

theorem firstStageOn_S4 (hX : ResolutionHypotheses d f)
    {U₀ : Set X} {II : X.IdealSheafData} (h : StageHypotheses U₀ II) (U : X.affineOpens) :
    ((firstStageOn f hX II).affine U).S4 (primesIn U₀ U) := by
  obtain ⟨hN, hR⟩ := isNoetherianRing_isReduced_of_resolutionHypotheses f hX U
  rw [firstStageOn_affine]
  refine FirstStage.S4 (II.ideal U) (primesIn U₀ U) ?_
  rintro _ ⟨x, hxU₀, rfl⟩
  have := U.2.isLocalization_stalk x
  refine ⟨inferInstance, ?_, ?_⟩
  · have : IsRegularLocalRing (X.presheaf.stalk (x : X)) := h.regular _ hxU₀
    have := IsRegularLocalRing.isDomain (X.presheaf.stalk (x : X))
    let e := IsLocalization.algEquiv (U.2.primeIdealOf x).asIdeal.primeCompl
      (Localization.AtPrime (U.2.primeIdealOf x).asIdeal) (X.presheaf.stalk (x : X))
    exact Function.Injective.isDomain e.toRingEquiv.toRingHom e.toRingEquiv.injective
  · intro hle
    apply h.not_mem_support _ hxU₀
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem x.2, Scheme.mem_zeroLocus_iff]
    intro g hg hxg
    have h1 : algebraMap Γ(X, U) (X.presheaf.stalk (x : X)) g ∈
        IsLocalRing.maximalIdeal (X.presheaf.stalk (x : X)) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _).2 (hle hg)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    exact h1 ((Scheme.mem_basicOpen' X g x).1 hxg)

end LargeCharacteristic.CharZero

end
