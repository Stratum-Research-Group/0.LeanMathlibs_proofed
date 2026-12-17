import Desingularization.SemistableReduction.SncBlowups.StrictlyStableIdeals
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableIdealPresentations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.integralClosureIdeal_eq_of_isPrincipalAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hIc : IntegralClosureProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} {R : Subalgebra k A.K}
    (hR : R ∈ A.space) (hp : IsPrincipalAt J R) : Desingularization.LogRegularModels.integralClosureIdeal R (J R) = J R := by
  obtain ⟨g, hg⟩ := hp
  rw [hg, hIc.span.2.1, hIc.princ (hB.pt (isPoint_of_mem hV A.F.var hR)).2.1]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_boundaryIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c A.F.π := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact (hT.invIdl_iff A.c.isTor A.F.inv A.F.idl).1 A.F.πinv R hR
  · intro f hf d
    have e := hI.pull_self A.F.var A.F.idl hR
    have h := A.c.πst m hm R hR p hp f (by rw [e]; exact hf) d
    rw [e, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (A.pp R hR)] at h
    exact h

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_integralClosureIdeal_radicalIdeal (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hM : NormalizedBlowupModelProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k)
    (hStableIdealClosure : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) (h : A.IsStable J) :
    A.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (radicalIdeal J) := by
  have hst : A.IsStable (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J) :=
    ((hStableIdealClosure A.K A.j A.F A.F.X A.F.X A.c (hM.self A.F).1 (isOpenSubspace_self hV A.F.var) A.F.inv).1 J h).1
  refine ⟨hst, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_of_isStable_of_integrallyClosed hT A hst fun R _ => (hIc.span.2.2.2).subset, ?_⟩
  intro R hR p hp
  have hJR : J R ⊆ R := (hI.at_pt (isOpenSubspace_self hV A.F.var) h.1.1 hR).1
  have hkR := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp
  show PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical R (J R))
  apply hK.krad p.τ hkR hJR
  intro f hf d
  rcases hp with rfl | ⟨m, hm, hp⟩
  · have h1 := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_of_isStable hT A h R hR f hf d
    exact mem_radical_of_mem (hJR h1) h1
  · exact hIc.sub (hB.pt (isPoint_of_mem hV A.F.var hR)).2.1 hJR (h.2 m hm R hR p hp f hf d)

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_mul_add_pow (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (I J : Desingularization.LogRegularModels.IdealSheaf k A.K)
    (hI' : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c I) (hJ' : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (mulIdeal I J) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (addIdeal I J) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (powIdeal I n) := by
  refine ⟨fun R hR p hp => ?_, fun R hR p hp => ?_, fun n R hR p hp => ?_⟩
  · exact preservesCoeffs_spanIn_mul hK p.τ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp) (hI' R hR p hp) (hJ' R hR p hp)
  · exact preservesCoeffs_spanIn hK p.τ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp) (preservesCoeffs_union (hI' R hR p hp) (hJ' R hR p hp))
  · exact preservesCoeffs_span_pow hK p.τ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp) (hI' R hR p hp) n

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_closureIdeal_of_preservesCoeffs (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (hξ : ξ ∈ A.space)
    (hN : ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ) → PreservesCoeffs p.τ (Desingularization.LogRegularModels.nonUnits ξ)) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ) := by
  intro R hR p hp f hf d
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp f hf.1 d, fun hle => ?_⟩
  have hp' : p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt ξ := by
    rcases hp with h | ⟨m, hm, hp⟩
    · exact Or.inl h
    · exact Or.inr ⟨m, hm, mem_presentationsAt_of_le hB hV A.F.var m hR hξ hle hp⟩
  exact hN p hp' f (hf.2 hle) d

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.one_mem_boundaryIdeal_top (hV : NormalVarietyProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : (1 : A.K) ∈ A.F.π ⊤ := by
  obtain ⟨C, hC, hTC, hCX⟩ := hV.pt A.F.var (hV.top A.F.var)
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgen⟩ := A.F.idl C hC hCX
  rw [hgen ⊤ hTC]
  exact one_mem_spanIn_of_inv_mem hfS hf0 trivial

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStable_closureIdeal_of_isStrictlyStable (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K)
    (hξ : ξ ∈ A.space) (hs : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)) (hπ : (1 : A.K) ∉ A.F.π ξ) : A.IsStable (closureIdeal ξ) := by
  have hne : ξ ≠ ⊤ := by
    rintro rfl
    exact hπ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.one_mem_boundaryIdeal_top hV A)
  refine _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStable_of_isStrictlyStable hI hIc hT A (hI.closure A.F.var hξ hne).1 ?_ hs
  intro R hR f hf
  have hfR : f ∈ R := (hI.at_pt (isOpenSubspace_self hV A.F.var) A.F.idl hR).1 hf
  refine mem_radical_of_mem hfR ⟨hfR, fun hle => ⟨hle hfR, fun hU => hπ ?_⟩⟩
  rw [hI.gen A.F.var A.F.idl hR hξ hle]
  exact one_mem_spanIn_of_inv_mem hf hU.2.1 hU.2.2

end Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
