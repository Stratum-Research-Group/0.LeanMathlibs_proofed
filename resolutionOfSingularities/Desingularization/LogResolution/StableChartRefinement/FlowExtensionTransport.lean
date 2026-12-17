import Desingularization.LogResolution.StableChartRefinement.StabilityOfTransportedChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem append_append_single_cast {j s : ℕ} (T : Fin j → Ω) (u₀ : Ω) (u : Fin s → Ω) (x : Fin (j + 1 + s)) :
    Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x) = Fin.append (Fin.append T ![u₀]) u x :=
  (congrFun (Fin.append_assoc T ![u₀] u) x).symm

theorem isExtensionTo_axisOfEq_of_isExtensionTo (hCo : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {u₀ : Ω} {s : ℕ} {u : Fin s → Ω}
    (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (A : FormalFlow (adjoinTuple K₀ T)) (A₁ : FormalFlow (adjoinTuple K₀ (Fin.append T ![u₀])))
    (hA₁ : A.IsExtensionTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) A₁)
    (A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)))
    (hA' : A.IsExtensionTo le_sup_left (Set.range (Fin.append ![u₀] u)) A') :
    A₁.IsExtensionTo le_sup_left (Set.range u) (axisOfEq hF.symm A') := by
  have hG : adjoinTuple K₀ (Fin.append T ![u₀]) = adjoinTuple (adjoinTuple K₀ T) ![u₀] := (adjoinTuple_adjoinTuple_eq_append K₀ T ![u₀]).symm
  have hmemF : ∀ x : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u, (x : Ω) ∈ adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u) :=
    fun x => by rw [← hF]; exact x.2
  have hmemG : ∀ x : adjoinTuple K₀ (Fin.append T ![u₀]), (x : Ω) ∈ adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u) :=
    fun x => by rw [← hF]; exact (le_sup_left : _ ≤ adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u) x.2
  refine ⟨?_, fun f e => ?_, fun f hf => ?_⟩
  · rw [axisOfEq_radiusCap, hA'.1, hA₁.1]
  · have key := hCo (adjoinTuple K₀ T) (adjoinTuple K₀ (Fin.append T ![u₀])) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u)
      (adjoinTuple K₀ (Fin.append T ![u₀])) 1 ![u₀] hG le_sup_left le_rfl (axisOfEq hF.symm A') A₁ ?_ ?_ f e
    · rw [key, show inclusion le_rfl f = f from Subtype.ext (IntermediateField.coe_inclusion _ _)]
    · intro f e hfL
      rw [axisOfEq_coeff hF.symm A' e ⟨f, hmemG f⟩ (inclusion le_sup_left f) (IntermediateField.coe_inclusion le_sup_left f).symm]
      have e1 : (⟨(f : Ω), hmemG f⟩ : adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)) =
          inclusion le_sup_left (⟨(f : Ω), hfL⟩ : adjoinTuple K₀ T) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion])
      have e2 : inclusion le_rfl f = inclusion (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (⟨(f : Ω), hfL⟩ : adjoinTuple K₀ T) :=
        Subtype.ext (by rw [IntermediateField.coe_inclusion, IntermediateField.coe_inclusion])
      rw [e1, e2, hA'.2.1 ⟨f, hfL⟩ e, hA₁.2.1 ⟨f, hfL⟩ e]
    · intro f hf
      refine ⟨?_, ?_⟩
      · rw [expansion_axisOfEq_eq_C_iff hF.symm A' ⟨f, hmemG f⟩ (inclusion le_sup_left f) (IntermediateField.coe_inclusion le_sup_left f).symm]
        refine hA'.2.2 _ ?_
        obtain ⟨i, hi⟩ := hf
        refine ⟨Fin.castAdd s i, ?_⟩
        rw [Fin.append_left, hi]
      · refine hA₁.2.2 _ ?_
        rw [IntermediateField.coe_inclusion]; exact hf
  · rw [expansion_axisOfEq_eq_C_iff hF.symm A' ⟨f, hmemF f⟩ f rfl]
    refine hA'.2.2 _ ?_
    obtain ⟨i, hi⟩ := hf
    refine ⟨Fin.natAdd 1 i, ?_⟩
    rw [Fin.append_right]; exact hi

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
