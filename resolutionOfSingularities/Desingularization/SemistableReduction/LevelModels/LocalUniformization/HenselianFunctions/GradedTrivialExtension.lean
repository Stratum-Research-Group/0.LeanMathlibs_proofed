import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussPointsOfLargeExtensions
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsGradedTrivialExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsGradedTrivialExtension [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] : ExistsGradedTrivialExtension k Ω := by
  intro hB K hV hE e ℓ hgr C
  classical
  obtain ⟨𝒜₀, eq, hR, hX, hle⟩ := existsAtlasOfAllCharts K hV hE
  let 𝒜 := atlasOfCharts 𝒜₀ eq hR hle
  have hL := containsGaussPoints_of_isLargeExtension hB K C
  have hr : ∃ r : K, r ≠ 0 ∧ restrictValuation (normValuation Ω) K r < 1 := by
    obtain ⟨x, hx0, hx1⟩ := hV.2.2
    have hx : x ≠ 0 := fun h => hx0 (by rw [h, map_zero])
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact ⟨x, hx, h⟩
    · refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  have hgr' : IsGradedTrivial ℓ := hgr
  let xK : Fin C.r → K := fun i => ⟨C.x i, C.mem_field_of_mem_ring (C.x_mem i).1⟩
  have hxK0 : ∀ i, xK i ≠ 0 := fun i h => C.boundaryCoord_ne_zero i (congrArg Subtype.val h)
  choose c hc ρg hρg hov using fun i : Fin C.r => exists_act_eq_mul_unit_add_remainder (e := e) hL ℓ hr (xK i)
  obtain ⟨ρ₀, hρ₀, hext⟩ := existsLetterExtension k K (restrictValuation (normValuation Ω) K) Ω 𝒜 e ℓ hL hr C
  refine ⟨max ρ₀ (Finset.univ.sup ρg),
    max_lt hρ₀ ((Finset.sup_lt_iff (by simp)).2 fun i _ => hρg i), fun ν hνρ hν1 => ?_⟩
  have hvν : restrictValuation (normValuation Ω) K ν = ‖(ν : Ω)‖₊ := restrictValuation_normValuation_apply K ν
  have hρ₀ν : ρ₀ < restrictValuation (normValuation Ω) K ν := by rw [hvν]; exact lt_of_le_of_lt (le_max_left _ _) hνρ
  have hgν : ∀ i, ρg i < restrictValuation (normValuation Ω) K ν := fun i => by
    rw [hvν]; exact lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) hνρ
  have hν1' : restrictValuation (normValuation Ω) K ν ≤ 1 := by rw [hvν]; exact hν1.le
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hνρ
  obtain ⟨j₀, hCj₀, hj⟩ := hext ν hρ₀ν hν1'
  let ν' : (restrictValuation (normValuation Ω) K).integer := ⟨ν, hν1'⟩
  choose S hS hSR using fun i => hov i ν' (hgν i)
  obtain ⟨C₀, hj₀C₀, hΨ⟩ := 𝒜.elu j₀ ((Finset.univ.biUnion S ∪
    Finset.univ.image fun i => ((c i : (restrictValuation (normValuation Ω) K).integer) : K)).erase 0) (Finset.notMem_erase 0 _)
  refine ⟨C₀, 𝒜.le_trans C j₀ C₀ hCj₀ hj₀C₀, fun C' hC₀C' hsees => ?_⟩
  have hj₀C' : 𝒜.le j₀ C' := 𝒜.le_trans j₀ C₀ C' hj₀C₀ hC₀C'
  have hCC' : 𝒜.le C C' := 𝒜.le_trans C j₀ C' hCj₀ hj₀C'
  obtain ⟨hνC', -, T, hT⟩ := hj C' hj₀C'
  have hin : ∀ x ∈ (Finset.univ.biUnion S ∪
      Finset.univ.image fun i => ((c i : (restrictValuation (normValuation Ω) K).integer) : K)).erase 0,
      restrictValuation (normValuation Ω) K x ≤ 1 → x ∈ 𝒜.R C' := fun x hx hv => 𝒜.le_R C₀ C' hC₀C' ((hΨ x hx).1 hv)
  have hSsub : ∀ i, (↑(S i) : Set K) ⊆ 𝒜.R C' := by
    intro i r hr
    by_cases hr0 : r = 0
    · rw [hr0]; exact (𝒜.R C').zero_mem
    · exact hin r (Finset.mem_erase.2 ⟨hr0, Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hr⟩)⟩) (hS i r hr)
  have hcC' : ∀ i, ((c i : (restrictValuation (normValuation Ω) K).integer) : K) ∈ 𝒜.R C' := by
    intro i
    have h0 : ((c i : (restrictValuation (normValuation Ω) K).integer) : K) ≠ 0 := by
      intro h; have := hc i; rw [h] at this; simp at this
    exact hin _ (Finset.mem_erase.2 ⟨h0, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩) (hc i).le
  choose f' hf' hfe using fun i => hSR i (𝒜.R C') (𝒜.R_le C') (hSsub i)
  have hgood : ∀ i, IsActionUnit 𝒜 ℓ C' ⟨ν, hνC'⟩ (xK i) (fun π => π (MvPolynomial.C ⟨_, hcC' i⟩) + f' i π) := fun i =>
    isActionUnit_of_act_eq_mul 𝒜 hL hgr' C' ⟨ν, hνC'⟩ (xK i) (hxK0 i) _ (hcC' i) (f' i) (hf' i) (hfe i)
  refine ⟨hνC', T, ⟨hCC', hsees.1, ?_, ?_, ?_, hT.2.2⟩⟩
  · intro b b' hbb'
    obtain rfl : b' = ⟨b, 𝒜.le_R C C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    exact isHenselianFunctionWithResidue_apply_of_isLetterExtension 𝒜 hL hgr' hCC' hT b
  · intro π hπ c₀ b b' hbc hbb'
    obtain rfl : b' = ⟨b, 𝒜.le_R C C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    exact isLetterExtension_apply_algebraMap 𝒜 hL hgr' hCC' (ν := ⟨ν, hνC'⟩) hν0 hT π hπ c₀ b hbc
  · intro b b' hbb' hmono
    obtain rfl : b' = ⟨b, 𝒜.le_R C C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    obtain ⟨γ, -, u, huR, hwu, a, hba⟩ := hmono
    let uK : K := ⟨u, C.mem_field_of_mem_ring huR⟩
    have huRK : uK ∈ 𝒜.R C := huR
    have hvu : restrictValuation (normValuation Ω) K uK = 1 := by rw [restrictValuation_normValuation_apply, ← NormedField.valuation_apply]; exact hwu
    obtain ⟨yu, hyu, -⟩ := exists_isActionUnit_of_valuation_eq_one 𝒜 hL hgr' hCC' hT ⟨uK, huRK⟩ hvu
    have hyu' : IsActionUnit 𝒜 ℓ C' ⟨ν, hνC'⟩ (algebraMap k K γ * uK) yu := ⟨hyu.1, fun P hP s hs => by
      rw [map_mul, AlgHom.commutes, hyu.2 P hP s hs, map_mul, AlgHom.commutes, mul_assoc]⟩
    have hb : (b : K) = (algebraMap k K γ * uK) * ∏ i, xK i ^ a i := by
      apply Subtype.ext
      rw [hba]
      push_cast
      rfl
    exact exists_apply_eq_mul_of_eq_mul_prod_zpow 𝒜 hL hgr' hCC' (ν := ⟨ν, hνC'⟩) hν0 hT b _ xK a hb yu hyu' _ hgood

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
