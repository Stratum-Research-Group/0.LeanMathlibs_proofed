import Desingularization.SemistableReduction.SncBlowups.BadLocusIdeal
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.JacobianCriterionTrdeg
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Desingularization.LogRegularModels.Model k A.K := {R | R ∈ A.space ∧ (1 : A.K) ∈ A.F.π R}

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (c : ℕ) : Desingularization.LogRegularModels.Model k A.K := {R | R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A ∧ (R ≤ ξ → SatisfiesJacobianCriterion R (closureIdeal ξ R) c)}

def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.badLocusIdeal (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ξ : Subalgebra k A.K) (c : ℕ) : Desingularization.LogRegularModels.IdealSheaf k A.K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A, R ≤ R' → R' ∉ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus A ξ c → f ∈ Desingularization.LogRegularModels.nonUnits R'}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.mem_badLocusIdeal {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ξ : Subalgebra k A.K} {c : ℕ} {R : Subalgebra k A.K} {f : A.K} :
    f ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.badLocusIdeal A ξ c R ↔ f ∈ R ∧ ∀ R' ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A, R ≤ R' → R' ∉ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus A ξ c → f ∈ Desingularization.LogRegularModels.nonUnits R' := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isOpenSubspace_boundaryFreeLocus (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) A.space :=
  (hI.unit_open (isOpenSubspace_self hV A.F.var) A.F.idl).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isOpenSubspace_jacobianGoodLocus (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space) (hξt : ξ ≠ ⊤) (c : ℕ) :
    Desingularization.LogRegularModels.IsOpenSubspace (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus A ξ c) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) := by
  have hB := subalgebraSpectrumProperties k
  have hU := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isOpenSubspace_boundaryFreeLocus hV hI A
  refine ⟨fun R hR => hR.1, fun R hR => ?_⟩
  by_cases hRξ : R ≤ ξ
  · obtain ⟨affineChart, hA0, hRA0, hA0U⟩ := hU.2 R hR.1
    obtain ⟨h, hhA, hhU, f, D, hf, hall⟩ := exists_away_jacobian_isUnitIn hA0 hRA0 (by intro f hf; exact hf.1) (hR.2 hRξ)
    obtain ⟨hch, hsp⟩ := hB.away_chart hA0 hhA hhU.2.1
    refine ⟨away affineChart h, hch, by rw [hsp]; exact ⟨hRA0, hhU⟩, fun R' hR' => ?_⟩
    have hmem : R' ∈ Desingularization.LogRegularModels.spec affineChart ∧ Desingularization.LogRegularModels.IsUnitIn R' h := by rw [hsp] at hR'; exact hR'
    obtain ⟨hfR, hDR, hdet⟩ := hall R' hR'
    exact ⟨hA0U hmem.1, fun _ => ⟨f, D, fun i => ⟨hfR i, fun _ => (hf i).2 hRξ⟩, hDR, hdet⟩⟩
  · have hO := (hI.closure A.F.var hξX hξt).2
    have hUO := hV.inter hU hO
    obtain ⟨affineChart, hA0, hRA0, hsub⟩ := hUO.2 R ⟨hR.1, hR.1.1, hRξ⟩
    exact ⟨affineChart, hA0, hRA0, fun R' hR' => ⟨(hsub hR').1, fun h => absurd h (hsub hR').2.2⟩⟩

variable [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.isStrictlyStable_extendByClosure_badLocusIdeal (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hJS : JacobianFailureLocusIsStable k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hM : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k)
    (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {ξ : Subalgebra k A.K} (hξX : ξ ∈ A.space) (hξt : ξ ≠ ⊤) (hcl : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (closureIdeal ξ)) (c : ℕ) :
    _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A) (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.badLocusIdeal A ξ c)) := by
  have hB := subalgebraSpectrumProperties k
  have hX := A.F.var
  have hone : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable A.c oneIdeal := (hSt A).2.2.2.1
  have hclI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (closureIdeal ξ) := (hI.closure hX hξX hξt).1
  have hOX := isOpenSubspace_self hV hX
  intro R hRX p hp f hf d
  have hfR : f ∈ R := hf.1
  have hgR : MvPowerSeries.coeff d (p.τ f) ∈ R := hone R hRX p hp f hfR d
  refine mem_extendByClosure.2 ⟨hgR, fun R' hR'U hRR' => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.mem_badLocusIdeal.2 ⟨hRR' hgR, fun R'' hR''U hR'R'' hR''V => ?_⟩⟩
  have hR''ξ : R'' ≤ ξ := by
    by_contra hn; exact hR''V ⟨hR''U, fun h => absurd h hn⟩
  have hnJ : ¬ SatisfiesJacobianCriterion R'' (closureIdeal ξ R'') c := fun hJ => hR''V ⟨hR''U, fun _ => hJ⟩
  have hRR'' : R ≤ R'' := hRR'.trans hR'R''
  have hR''X := hR''U.1
  have hloc := NormalizedClosureProperties.isLocalSubalgebra_of_mem hV hX hR''X
  have hp'' : p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt R'' := by
    rcases hp with hp | ⟨m, hm, i, rfl, R0, hR0, hdom⟩
    · exact Or.inl hp
    · right
      refine ⟨m, hm, i, rfl, ?_⟩
      have hAi : m.A i ≤ R'' := ((hB.spec_iff.1 hR0).2.1).trans (hdom.1.trans hRR'')
      obtain ⟨R0', ⟨hR0', hdom'⟩, -⟩ := hB.centre hloc hAi
      exact ⟨R0', hR0', hdom'⟩
  obtain ⟨C, hC⟩ := (hM A).2.2.2.2.2 R'' hR''X hR''U.2
  obtain ⟨affineChart, hA0, hR''A0, -⟩ := hV.pt hX hR''X
  have hess : IsEssentiallyFiniteType R'' := ⟨affineChart, hA0.1, hA0.2.1, hR''A0⟩
  obtain ⟨D, hD⟩ := hS.coord C hess hC
  have hnoeth : IsNoetherianRing R'' := (hB.pt ⟨affineChart, hA0, hR''A0⟩).2.2.2.1
  suffices key : HasCoeffsIn (Desingularization.LogRegularModels.nonUnits R'') (p.τ f) from key d
  refine hJS R'' (closureIdeal ξ R'') c _ _ D p f hloc hnoeth hD ?_ ?_ ?_ ?_ hnJ (hRR'' hfR) ?_
  · intro g hg; exact ⟨hg.1, fun hu => (hg.2 hR''ξ).2 (NormalizedClosureProperties.isUnitIn_of_le hR''ξ hu)⟩
  · exact (hI.at_pt hOX hclI hR''X).2.1
  · exact hone R'' hR''X p hp''
  · exact hcl R'' hR''X p hp''
  · intro R₂ hR₂ hsub hnJ₂
    obtain ⟨hR₂X, hR''R₂⟩ := (hV.gen hX hR''X).1 hR₂
    have h1 : (1 : A.K) ∈ A.F.π R₂ := by
      rw [hI.gen hX A.F.idl hR''X hR₂X hR''R₂]; exact Submodule.subset_span hR''U.2
    have hR₂ξ : R₂ ≤ ξ := le_of_closureIdeal_subset_nonUnits hR₂ hR''ξ hsub
    have hcl₂ : closureIdeal ξ R₂ = Desingularization.LogRegularModels.spanIn R₂ (closureIdeal ξ R'') := hI.gen hX hclI hR''X hR₂X hR''R₂
    have hR₂U : R₂ ∈ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.boundaryFreeLocus A := ⟨hR₂X, h1⟩
    have hR₂V : R₂ ∉ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.jacobianGoodLocus A ξ c := fun h => hnJ₂ (hcl₂ ▸ h.2 hR₂ξ)
    exact (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal.mem_badLocusIdeal.1 ((mem_extendByClosure.1 hf).2 R₂ hR₂U (hRR''.trans hR''R₂))).2 R₂ hR₂U le_rfl hR₂V

end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSingularLocusIdeal
