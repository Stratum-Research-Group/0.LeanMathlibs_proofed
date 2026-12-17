import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HahnSeriesTranslationFamily
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization

namespace StartingFamily
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isCardinalSaturated_residueField_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : TranslationFamilies.IsCardinalSaturated k Ω (Cardinal.mk (IsLocalRing.ResidueField (normValuation Ω).valuationSubring)) :=
  ⟨hB.uncountable_residueField, fun L hL => hB.ext L (hB.isSmall_iff_card_lt_card_residueField.2 hL), fun L hL => hB.gauss L (hB.isSmall_iff_card_lt_card_residueField.2 hL)⟩

variable {g : Subfield Ω} {K : IntermediateField k Ω}

noncomputable def pointMap [Desingularization.LogResolution.IsPerfectPrimeField k] (hK : IsSmallFiniteTypeOverGround g K) (act : (K →ₐ[k] Ω) → (Fin 1 → Ω) → (K →ₐ[k] Ω)) (h : TranslationFamilies.IsActionByPresentedFunction g K act)
    (lk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : K, (f : Ω) ∈ g → ‖act P s f - P f‖ ≤ ρ) :
    ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1 where
  act := act
  gr := groundComapSubfield g K
  gr_ok := ⟨isFFiniteSubfield_groundComapSubfield hK.isFFiniteSubfield hK.mem_of_mem_ground, fun c hc => (hK.norm_le_one _ hc : ‖(c : Ω)‖₊ ≤ 1)⟩
  lnk P s hP hs := lk.imp fun _ hρ => ⟨hρ.1, fun c hc => hρ.2 P s hP hs c hc⟩
  hf f hf := by
    let φK : g →+* K := g.subtype.codRestrict K.toSubfield.toSubring fun c => hK.mem_of_mem_ground c c.2
    let φV : g →+* (Desingularization.restrict (normValuation Ω) K).integer := φK.codRestrict _ fun c => (hK.norm_le_one _ c.2 : ‖(c : Ω)‖₊ ≤ 1)
    letI : Algebra g K := φK.toAlgebra
    letI : Algebra g (Desingularization.restrict (normValuation Ω) K).integer := φV.toAlgebra
    obtain ⟨c, hc, G, hG, hv⟩ := h (fun _ => rfl) f hf
    exact ⟨c, hc, G, IsPresentedFunction.groundPolynomial_of_overField (κ := g) (v := Desingularization.restrict (normValuation Ω) K) (fun _ => rfl) (isFFiniteSubfield_groundComapSubfield hK.isFFiniteSubfield hK.mem_of_mem_ground)
      (fun c hc => show ‖(c : Ω)‖₊ ≤ 1 from hK.norm_le_one _ hc) (fun c => c.2) hG, hv⟩

variable {N : ℕ} {a : Fin N → Ω} {j₀ : Fin N}

def family (S : TranslationFamilies.TranslationFamily g K a j₀) : AutomorphismFamily g K a := ⟨S.γ, S.iso, S.map_tuple, S.hens_eq, S.linked⟩

theorem family_hasGroupLaw (S : TranslationFamilies.TranslationFamily g K a j₀) : (family S).HasGroupLaw :=
  ⟨fun _ => 0, fun _ => by simp, fun a' a'' _ Q₁ Q₂ Q₃ h1 h2 h3 => S.grp a' a'' Q₁ Q₂ Q₃ h1 h2 h3⟩

end StartingFamily

noncomputable def StartingFamily.startData {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] {g : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
    {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {j₀ : Fin N} (hK : IsSmallFiniteTypeOverGround g K) (S : TranslationFamilies.TranslationFamily g K a j₀) :
    EntireAdditiveFamilyData (StartingFamily.family S) j₀ where
  ℓ := StartingFamily.pointMap hK S.act S.hf (S.lk.imp fun _ h => ⟨h.1, fun P s hP hs f hf => (h.2 P s hP hs f hf).1⟩)
  ℓi := StartingFamily.pointMap hK S.acti S.hfi (S.lk.imp fun _ h => ⟨h.1, fun P s hP hs f hf => (h.2 P s hP hs f hf).2⟩)
  act_eq b a' Q Q' hQ h := by
    have := S.act_eq b a' Q Q' hQ h
    cases b <;> exact this
  gr := S.gr
  inv := S.inv
  add P s t hP hs ht := ⟨0, one_pos, fun f => by
    show ‖S.act P ![s + t] f - S.act (S.act P ![t]) ![s] f‖ ≤ _
    rw [S.add P s t hP hs ht]; simp⟩
  ne := S.ne
  grℓ := ⟨rfl, rfl⟩

end Desingularization.LogResolution.AdditiveWords
