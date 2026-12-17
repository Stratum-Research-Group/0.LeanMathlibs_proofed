import Desingularization.SemistableReduction.SncBlowups.StableIdealPresentations
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StableSncModelDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable {k : Type u} [Field k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) :
    ∀ R ∈ A.space, ∀ p, (p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt R) → PreservesCoeffs p.τ (R : Set A.K) := by
  rintro R hR p (rfl | ⟨m, -, hp⟩)
  · exact hT.keeps_sp A.c.isTor A.F.inv R hR
  · exact preservesCoeffs_of_mem_presentationsAt hB hV hK A.F.var m hR hp

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isInvariantIdeal_of_isStrictlyStable (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J) (h : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J) :
    A.F.G.IsInvariantIdeal A.space J :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ).2 fun R hR => h R hR _ (Or.inl rfl)

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_of_isStable (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.IsStable J) :
    ∀ R ∈ A.space, PreservesCoeffs A.c.tor.τ (J R) :=
  (hT.invIdl_iff A.c.isTor A.F.inv hJ.1.1).1 hJ.1.2.1

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStable_of_isStrictlyStable (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : Desingularization.LogRegularModels.IsCoherentIdeal A.space J)
    (hc : Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π) (hs : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J) : A.IsStable J := by
  refine ⟨⟨hJ, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isInvariantIdeal_of_isStrictlyStable hT A hJ hs, fun R hR => ?_⟩, fun m hm R hR p hp f hf d => ?_⟩
  · rw [hI.pull_self A.F.var A.F.idl hR]; exact hc R hR
  · exact mem_integralClosureIdeal_of_mem hIc (hs R hR p (Or.inr ⟨m, hm, hp⟩) f hf d)

lemma _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_of_isStable_of_integrallyClosed (hT : HasTorusPresentations k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (h : A.IsStable J)
    (hcl : ∀ R ∈ A.space, Desingularization.LogRegularModels.integralClosureIdeal R (J R) ⊆ J R) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c J := by
  rintro R hR p (rfl | ⟨m, hm, hp⟩)
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_of_isStable hT A h R hR
  · exact fun f hf d => hcl R hR (h.2 m hm R hR p hp f hf d)

end Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
