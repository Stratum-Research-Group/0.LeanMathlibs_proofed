import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.Patching Desingularization.Patching.UniformizationData Desingularization.LogResolution.ExistenceOfResolution.FamilyPrincipalization Set
universe u

def GermTransfersToBase (GX : Desingularization.Patching.UniformizationData.{u}) (P : Desingularization.Patching.UniformizationData.{u} → Prop) : Prop :=
  ∀ (K : Set (GX.L 0)), Desingularization.Patching.UniformizationData.IsSaturated K → ∀ (ψ : GX.QFunction 0) (x y₀ y : ℝ) (J : GX.LogFunctionIndex 0) (s t : GX.Str 0), x < y₀ → y₀ < y →
    Desingularization.Patching.UniformizationData.sublevel K ψ y ⊆ GX.See s (GX.mul J (GX.mul ψ.num ψ.den)) →
    Desingularization.Patching.UniformizationData.superlevel K ψ x ⊆ GX.See t (GX.mul J (GX.mul ψ.num ψ.den)) ∩ GX.See t (GX.idl s) →
    ∃ GB : Desingularization.Patching.UniformizationData.{u}, P GB ∧ ∃ (ι : GB.L 0 → GX.L 0) (K' : Set (GB.L 0)) (ψB : GB.QFunction 0) (JB : GB.LogFunctionIndex 0)
      (sB tB : GB.Str 0), Desingularization.Patching.UniformizationData.IsSaturated K' ∧ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel K ψ y₀) ψ x ⊆ ι '' K' ∧ (∀ u ∈ K', ψB.logAbs u = ψ.logAbs (ι u)) ∧
      Desingularization.Patching.UniformizationData.sublevel K' ψB y₀ ⊆ GB.See sB (GB.mul JB (GB.mul ψB.num ψB.den)) ∧
      Desingularization.Patching.UniformizationData.superlevel K' ψB x ⊆ GB.See tB (GB.mul JB (GB.mul ψB.num ψB.den)) ∧
      ∀ rB : GB.Str 0, ∃ r : GX.Str 0, ∀ u ∈ K', ι u ∈ Desingularization.Patching.UniformizationData.superlevel (Desingularization.Patching.UniformizationData.sublevel K ψ y₀) ψ x →
        (u ∈ GB.See rB (GB.mul JB (GB.mul ψB.num ψB.den)) → ι u ∈ GX.See r (GX.mul J (GX.mul ψ.num ψ.den))) ∧
        (u ∈ Desingularization.Patching.UniformizationData.equivLocus rB sB → ι u ∈ Desingularization.Patching.UniformizationData.equivLocus r s) ∧ (u ∈ Desingularization.Patching.UniformizationData.equivLocus rB tB → ι u ∈ Desingularization.Patching.UniformizationData.equivLocus r t)

section
variable (k : Type u) [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k] (p : ℕ) [Fact p.Prime]

structure TowerBaseDatum (K : Type u) [Field K] [Algebra k K] where
  O : Type u
  [instCommRing : CommRing O]
  [charP : CharP O p]
  [perf : PerfectRing O p]
  [instAlgebraWittVector : Algebra k (WittVector p O)]
  V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O
  B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K
  T : CubeTower B.F
  ax : GermBaseAxioms V B T
  good : IsAdaptedPerfectValuation k p V B
  ok : IsQuasiProjectiveBaseWithChar k p B

attribute [instance] TowerBaseDatum.instCommRing TowerBaseDatum.charP TowerBaseDatum.perf TowerBaseDatum.instAlgebraWittVector

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
