import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.KaehlerRank.KaehlerFinrank
namespace Desingularization.FunctorialResolution.KaehlerRank.FibreDimension
open Polynomial

universe u

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable abbrev _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraFieldToReesAlgebra (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) : Algebra k Q.bigradedAlgebra :=
  ((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A)).toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.KaehlerRank.algebraFieldToReesAlgebra

noncomputable def _root_.Desingularization.FunctorialResolution.KaehlerRank.relativeDimension (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) : ℕ :=
  Module.finrank (FractionRing Q.bigradedAlgebra) Ω[FractionRing Q.bigradedAlgebra⁄k] - 1

private lemma relDimIs_relativeDimension (k : Type u) [Field k] [Algebra k A] [IsDomain K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (hS : _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Q (_root_.Desingularization.FunctorialResolution.KaehlerRank.relativeDimension k Q) := by
  intro n n' m₁ m₂ h₁ h₂
  letI instC : Algebra k (Q.Chart h₁ h₂) :=
    ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  haveI hSm : Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) := hS n n' m₁ m₂ h₁ h₂
  refine ⟨hSm, fun P => ?_⟩
  haveI : @IsScalarTower k k[X] (Localization.Away (Q.chartParameter h₁ h₂))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)),
        IsScalarTower.algebraMap_apply k (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))]
      congr 1
      show _ = Polynomial.aeval (Q.chartParameter h₁ h₂) (Polynomial.C c)
      rw [Polynomial.aeval_C])
  haveI : @IsScalarTower k Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂))
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun c => by
      rw [IsScalarTower.algebraMap_apply k (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂))]
      exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.chartScalars_apply k Q h₁ h₂ c)
  haveI := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.isLocalization_away_chartElement Q h₁ h₂
  have h := _root_.Desingularization.FunctorialResolution.KaehlerRank.finrank_fiber_kaehler_add_one (k := k) (R := Q.bigradedAlgebra)
    (S := Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.chartElement Q h₁ h₂) P
  unfold _root_.Desingularization.FunctorialResolution.KaehlerRank.relativeDimension
  omega

private lemma pieces_relativeDimension (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {D : ℕ}
    (hD : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Q D) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q {D} (fun _ => 1) := by
  refine ⟨fun _ _ => ⟨Q.one_mem_piece, IsIdempotentElem.one⟩, fun a ha b hb hne => ?_, by simp,
    fun a ha Qe hR => ?_⟩
  · rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne
  · rw [Finset.mem_singleton] at ha
    subst ha
    refine (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.hasRelativeDimension_iff k Qe a).mpr fun n n' y₁ y₂ hy₁ hy₂ => ?_
    have e₁ : y₁ ∈ algebraMap K (Localization.Away (1 : K)) '' (Q.piece (n + 1, 0) : Set K) := by
      rw [← hR.2]; exact hy₁
    have e₂ : y₂ ∈ algebraMap K (Localization.Away (1 : K)) '' (Q.piece (0, n' + 1) : Set K) := by
      rw [← hR.2]; exact hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := e₁
    obtain ⟨x₂, hx₂, rfl⟩ := e₂
    exact (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.smoothOfDimension_restriction_iff k Q Q.one_mem_piece IsIdempotentElem.one Qe hR hx₁ hx₂ hy₁ hy₂).mp
      ((_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.hasRelativeDimension_iff k Q a).mp hD _ _ _ _ _ _)

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_relative_dimension : _root_.Desingularization.FunctorialResolution.GoodSetups.DomainHasSinglePiece.{u} := by
  intro k _ A K _ _ _ _ _ Q hS
  have h := relDimIs_relativeDimension k Q hS
  exact ⟨_, h, pieces_relativeDimension k Q h⟩

end

end Desingularization.FunctorialResolution.KaehlerRank.FibreDimension
