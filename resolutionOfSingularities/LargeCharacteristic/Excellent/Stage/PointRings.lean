import LargeCharacteristic.Excellent.Stage.Localisation
import LargeCharacteristic.Excellent.FiniteTypeStable
import LargeCharacteristic.Excellent.LocalOnSpec
import LargeCharacteristic.Stage.PointRings

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {d : ℕ} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {U₀ : Set X} {II : X.IdealSheafData}

theorem eftLocal_of_isPoint [Fact (ExcellentFiniteTypeStable k)] (hX : ExcellentHypotheses d X)
    (st : Stage X) (hst : st.IsPhaseOne U₀ II ∨ st.IsPhaseTwo U₀ II) (U : X.affineOpens)
    (q : Ideal (st.affine U).algebra) (hq : (st.affine U).IsPoint q) :
    letI : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
    haveI := hq.1
    ExcLocal k d (Localization.AtPrime q) ∧
      ringKrullDim (Localization.AtPrime q) ≤ (d : WithBot ℕ∞) := by
  have hS : (st.affine U).S1 ∧ (st.affine U).S2 ∧ (st.affine U).S3 := by
    rcases hst with h | h
    · exact ⟨(h U).1, (h U).2.1, (h U).2.2.1⟩
    · exact ⟨(h U).1, (h U).2.1, (h U).2.2.1⟩
  obtain ⟨h1, h2, h3⟩ := hS
  let _ : Algebra k Γ(X, U) := (baseRingHom f U).toAlgebra
  have _ := hq.1
  have hR : IsExcellentRing Γ(X, U) := isExcellentRing_affineOpen hX.2.2.1 U
  have _ : IsNoetherianRing Γ(X, U) := hR.1
  have hdimR : ringKrullDim Γ(X, U) ≤ (d : WithBot ℕ∞) :=
    (ringKrullDim_affineOpen_le U).trans hX.2.2.2
  have hdim := (AffineStage.ringKrullDim_localization_le (st.affine U) h1 h2 h3 q hq).trans hdimR
  have _ : Algebra.FiniteType Γ(X, U) (st.affine U).algebra := ⟨(Subalgebra.fg_top _).2 h1⟩
  have hSexc : IsExcellentRing (st.affine U).algebra :=
    (Fact.out : ExcellentFiniteTypeStable k) Γ(X, U) (st.affine U).algebra hR
  refine ⟨⟨inferInstance, (st.affine U).isDomain_localization h3 q hq.2.2,
    isExcellentRing_localization q.primeCompl _ hSexc, ?_,
    (st.affine U).exists_isUnit_aeval (k := k) h2 q hq⟩, hdim⟩
  exact hdim.trans (by exact_mod_cast Nat.le_succ d)

theorem indexSet_finite (hX : ExcellentHypotheses d X) (st : Stage X) (hst : st.IsPhaseTwo U₀ II) :
    st.indexSet.Finite ∧ 0 ∉ st.indexSet ∧ ∀ n, (st.groupsOfIndex n).Finite := by
  have _ : CompactSpace X := hX.1
  have hfin := st.finite_degreeSets fun U => (hst U).1
  set D := {N : Set (Fin st.r → ℤ) | ∃ (U : X.affineOpens) (q : Ideal (st.affine U).algebra),
    (st.affine U).IsPoint q ∧ degreeSet q = N} with hD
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

end LargeCharacteristic.Excellent

end
