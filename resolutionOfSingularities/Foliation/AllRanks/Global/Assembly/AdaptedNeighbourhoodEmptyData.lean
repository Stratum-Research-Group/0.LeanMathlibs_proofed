import Mathlib
import Foliation.AllRanks.Global.Assembly.TopLevelFrame
import Foliation.AllRanks.Global.EtaleSpreading.EmptyDataAdapted

universe u

namespace Foliation.AllRanks.Global.Assembly

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

theorem unitLocusIsAdapted_holds : UnitLocusIsAdapted.{u} := by
  intro k E _ _ _ K F X π hS W hMod hWv
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hreg : ∀ R ∈ X, IsRegularLocalRing R := hS.2.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hGG : ∀ R ∈ X, (1 : K) ∈ π R → IsFreeStronglyGoodAt K F (Statement.mapToExtension K R) (fun i : Fin 0 => i.elim0) :=
    hS.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun R _ i => i.elim0, ?_, ?_, fun i => i.elim0⟩
  · intro R hR M hM
    have hpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hWv hR.1
    obtain ⟨hRX, h1π⟩ := EtaleSpreading.mem_base_of_offCentre hX hπ hMod hR.1 hR.2
    have hG := hGG R hRX h1π
    have hO := EtaleSpreading.locAt_onor_eq_toE_of_isEmpty hpt (Fin.elim0 : Fin 0 → E) Nat.one_pos M hM
    haveI := hreg R hRX
    have hregT : IsRegularLocalRing (Statement.mapToExtension K R) :=
      IsRegularLocalRing.of_ringEquiv (Subalgebra.equivMapOfInjective R K.val Subtype.val_injective).toRingEquiv
    exact EtaleSpreading.normalisationGood_of_isEmpty _ (Fin.elim0 : Fin 0 → E) (hO.symm ▸ hregT) (hO.symm ▸ hG)
  · intro R hR M hM
    exact ⟨fun ⟨i, _⟩ => i.elim0, fun h => absurd hR.2 h⟩

end Foliation.AllRanks.Global.Assembly
