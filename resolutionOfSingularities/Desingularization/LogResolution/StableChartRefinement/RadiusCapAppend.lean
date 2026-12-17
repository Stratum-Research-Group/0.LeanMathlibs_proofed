import Desingularization.LogResolution.StableChartRefinement.FlowExtensionTransport
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem norm_le_radiusCap_and_coeffs_of_append (hCo : TranslationCoeffsUniqueOnAdjoin (k := k) (Ω := Ω)) {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω}
    {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n) {u₀ : Ω}
    (St' : FlowConfiguration κg K₀ (j + 1) (Fin.append T ![u₀]) N a (n + 2)) (ι : Fin St.m → Fin St'.m) (l : Fin St.m)
    (hvar : St'.var (ι l) = Fin.castAdd 1 (St.var l)) (hfr : St'.rigid (ι l) ↔ St.rigid l)
    (hext : (St.Ax l).IsExtensionTo (adjoinTuple_le_adjoinTuple_append K₀ T ![u₀]) (Set.range ![u₀]) (St'.Ax (ι l)))
    (hth : (St'.Ax (ι l)).radius = (St.Ax l).radius)
    (hV : ∀ i ∈ St'.V, (∃ i₀ ∈ St.V, i = Fin.castAdd 1 i₀) ∨ i = Fin.natAdd j 0)
    {s : ℕ} {u : Fin s → Ω} (hF : adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u))
    (C : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u)) (g : ℝ≥0) (x : Fin (j + 1 + s))
    (hz : ‖Fin.append (Fin.append T ![u₀]) u x‖₊ ≤ (St'.Ax (ι l)).cap ∧
      ‖Fin.append (Fin.append T ![u₀]) u x‖₊ < (St'.Ax (ι l)).radius * g ∧
      (St'.rigid (ι l) → x = Fin.castAdd s (St'.var (ι l))) ∧
      ((∃ i ∈ St'.V, x = Fin.castAdd s i) ∨ ∃ i, x = Fin.natAdd (j + 1) i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ (Fin.append T ![u₀])) u), (St'.Ax (ι l)).IsExtensionTo le_sup_left (Set.range u) A' →
        ScaledCoeffsIntegral A' C (Fin.append (Fin.append T ![u₀]) u x) ∧
        (‖Fin.append (Fin.append T ![u₀]) u x‖₊ < (St'.Ax (ι l)).cap →
          ExistsScaledCoeffUnit A' C (Fin.append (Fin.append T ![u₀]) u x))) :
    ‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ ≤ (St.Ax l).cap ∧
      ‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ < (St.Ax l).radius * g ∧
      (St.rigid l → Fin.cast (Nat.add_assoc j 1 s) x = Fin.castAdd (1 + s) (St.var l)) ∧
      ((∃ i ∈ St.V, Fin.cast (Nat.add_assoc j 1 s) x = Fin.castAdd (1 + s) i) ∨
        ∃ i, Fin.cast (Nat.add_assoc j 1 s) x = Fin.natAdd j i) ∧
      ∀ A' : FormalFlow (adjoinTuple (adjoinTuple K₀ T) (Fin.append ![u₀] u)),
        (St.Ax l).IsExtensionTo le_sup_left (Set.range (Fin.append ![u₀] u)) A' →
        ScaledCoeffsIntegral A' (chartOfEq hF C) (Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)) ∧
        (‖Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x)‖₊ < (St.Ax l).cap →
          ExistsScaledCoeffUnit A' (chartOfEq hF C) (Fin.append T (Fin.append ![u₀] u) (Fin.cast (Nat.add_assoc j 1 s) x))) := by
  obtain ⟨hcap, hlt, hfrz, hVc, hring⟩ := hz
  rw [append_append_single_cast]
  have hcapEq : (St'.Ax (ι l)).cap = (St.Ax l).cap := hext.1
  refine ⟨hcapEq ▸ hcap, hth ▸ hlt, fun hf => ?_, ?_, fun A' hA' => ?_⟩
  · have h := hfrz (hfr.2 hf)
    rw [hvar] at h
    rw [h]; ext; simp
  · rcases hVc with ⟨i, hi, hx⟩ | ⟨i, hx⟩
    · rcases hV i hi with ⟨i₀, hi₀, rfl⟩ | rfl
      · exact Or.inl ⟨i₀, hi₀, by rw [hx]; ext; simp⟩
      · exact Or.inr ⟨Fin.castAdd s 0, by rw [hx]; ext; simp⟩
    · exact Or.inr ⟨Fin.natAdd 1 i, by rw [hx]; ext; simp; omega⟩
  · obtain ⟨hα, hβ⟩ := hring _ (isExtensionTo_axisOfEq_of_isExtensionTo hCo hF (St.Ax l) (St'.Ax (ι l)) hext A' hA')
    rw [← axisOfEq_axisOfEq_symm hF A', scaledCoeffsIntegral_axisOfEq_chartOfEq_iff, existsScaledCoeffUnit_axisOfEq_chartOfEq_iff]
    exact ⟨hα, fun h => hβ (hcapEq ▸ h)⟩

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
