import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

abbrev ULiftZMod (p : ℕ) : Type u := ULift.{u} (ZMod p)

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

structure PrimeFieldWindowDictionaryData {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : MoveRelation Vp k K) (V : PointSpace k K) (T : IdealSheaf k K) where
  ι : Type
  A : ι → Desingularization.LogResolution.FrameTowers.LocalizedFrame (ULiftZMod.{u} p)
  lies : ∀ i, (A i).Point → UntiltPoint Vp k K → Prop
  dict : PowerMatchedWindowDictionary (kb := fun _ => ULiftZMod.{u} p) F om V T A lies

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries
