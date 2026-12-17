import Foliation.AllRanks.Global.EtaleSpreading.CentreIsUnionOfDataZeros
import Foliation.AllRanks.Global.EtaleSpreading.DataUnitOffCentre
import Foliation.AllRanks.Global.EtaleSpreading.KummerCoverEtaleOffCentre
import Foliation.AllRanks.Global.KummerCharts.KummerExtensionGalois
import Foliation.Statement.RestatedComparisonBasic
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem mem_of_mem_kprime_of_isEmpty [IsAlgClosed k] {n : Fin 0 → E} {m : ℕ} (hm : 0 < m) {x : E}
    (hx : x ∈ kummerExtension K n m) : x ∈ K := by
  have hle : IntermediateField.adjoin K (Set.range n ∪ {z : E | z ^ m = 1}) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z (⟨i, -⟩ | hz)
    · exact i.elim0
    · have hzK : z ∈ K := KummerCharts.mem_intermediateField_of_pow_eq_one K hm hz
      exact IntermediateField.mem_bot.mpr ⟨⟨z, hzK⟩, rfl⟩
  have hx' : x ∈ IntermediateField.adjoin K (Set.range n ∪ {z : E | z ^ m = 1}) := hx
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hle hx')
  rw [← hc]; exact c.2

theorem onor_eq_toE_of_isEmpty [Desingularization.PerfectBaseField k] [IsAlgClosed k] {R : Subalgebra k K} (hR : IsPoint R) (n : Fin 0 → E) {m : ℕ}
    (hm : 0 < m) : kummerNormalization K (Statement.mapToExtension K R) n m = Statement.mapToExtension K R := by
  apply le_antisymm
  · intro x hx
    have hxK : x ∈ K := mem_of_mem_kprime_of_isEmpty hm hx.2
    have hint : IsIntegral (Statement.mapToExtension K R) ((⟨x, hxK⟩ : K) : E) := hx.1
    exact Subalgebra.mem_map.mpr ⟨⟨x, hxK⟩, mem_of_isIntegral_toE hR hint, rfl⟩
  · exact Local.Uniformization.le_onor K _ (mem_of_mem_toE K R) n m

theorem isLocalRing_toE [Desingularization.PerfectBaseField k] {R : Subalgebra k K} (hR : IsPoint R) : IsLocalRing (Statement.mapToExtension K R) := by
  obtain ⟨hloc, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).pt hR
  haveI : IsLocalRing R := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.mp hloc
  exact (Subalgebra.equivMapOfInjective R K.val Subtype.val_injective).toRingEquiv.isLocalRing

theorem inv_mem_of_isUnit (S : Subalgebra k E) (b : S) (hu : IsUnit b) : (b : E)⁻¹ ∈ S := by
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hu
  have hc' : (b : E) * (c : E) = 1 := by
    have := congrArg (fun t : S => (t : E)) hc; simpa using this
  rw [inv_eq_of_mul_eq_one_right hc']; exact c.2

theorem locAt_onor_eq_toE_of_isEmpty [Desingularization.PerfectBaseField k] [IsAlgClosed k] {R : Subalgebra k K} (hR : IsPoint R) (n : Fin 0 → E) {m : ℕ}
    (hm : 0 < m) (M : Ideal (kummerNormalization K (Statement.mapToExtension K R) n m)) (hM : M.IsMaximal) :
    Statement.RationalCharts.localizationAt (kummerNormalization K (Statement.mapToExtension K R) n m) M = Statement.mapToExtension K R := by
  have he := onor_eq_toE_of_isEmpty (K := K) hR n hm
  have : IsLocalRing (Statement.mapToExtension K R) := isLocalRing_toE hR
  have : IsLocalRing (kummerNormalization K (Statement.mapToExtension K R) n m) :=
    ((Subalgebra.equivOfEq _ _ he).toRingEquiv.symm).isLocalRing
  have hMe : M = IsLocalRing.maximalIdeal _ := IsLocalRing.eq_maximalIdeal hM
  apply le_antisymm
  · intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (Local.Slicing.mem_localizationAt_iff (kummerNormalization K (Statement.mapToExtension K R) n m) M hM.isPrime x).1 hx
    have hu : IsUnit b := by
      by_contra h; exact hb (hMe ▸ (IsLocalRing.mem_maximalIdeal _).mpr h)
    have hab : (a : E) / (b : E) ∈ kummerNormalization K (Statement.mapToExtension K R) n m := by
      rw [div_eq_mul_inv]; exact Subalgebra.mul_mem _ a.2 (inv_mem_of_isUnit _ b hu)
    exact (SetLike.ext_iff.mp he _).mp hab
  · intro x hx
    have hx' : x ∈ kummerNormalization K (Statement.mapToExtension K R) n m := (SetLike.ext_iff.mp he _).mpr hx
    exact le_locAt_maximal _ hM hx'

end Foliation.AllRanks.Global.EtaleSpreading
