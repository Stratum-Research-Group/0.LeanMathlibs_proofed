import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.IsometricGaussPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.PushedBall.LeadingTermTrivialLetterExtends

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem leadingTermTrivialLetterExtends [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] : LeadingTermTrivialLetterExtends k Ω := by
  intro κg hB K hV hE e ℓ hgr hℓ hF C hC
  classical
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    rw [NormedField.valuation_apply]; exact nnnorm_eq_one_of_norm_eq_one (hB.triv c hc)
  obtain ⟨𝒜₀, eq, hgr0, hR, hX, hle⟩ := existsAtlasOfAllCharts_of_normValuation_algebraMap_eq_one hw κg K hV hE hF
  let 𝒜 := atlasOfCharts 𝒜₀ eq hR hle
  have hℓ𝒜 : ℓ.gr = 𝒜.gr := hℓ.trans hgr0.symm
  have hL := hasIsometricGaussPoints_of_isLargeHahnField hB K hV.1.2
  have hr : ∃ r : K, r ≠ 0 ∧ Desingularization.restrict (normValuation Ω) K r < 1 := by
    obtain ⟨x, hx, hx0, hx1⟩ := hV.2
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h), by rw [restrict_normValuation_apply]; exact_mod_cast hx1⟩
  have hgr' : LeadingTermTrivialLetterExtends.IsGradedTrivial ℓ := hgr
  let iC : 𝒜.ι := ⟨C, hC⟩
  let xK : Fin C.r → K := fun i => ⟨C.x i, C.mem_of_mem_centerRing (C.x_mem i).1⟩
  have hxK0 : ∀ i, xK i ≠ 0 := fun i h => C.monomialCoords_ne_zero i (congrArg Subtype.val h)
  choose c hc ρg hρg hov using fun i : Fin C.r => exists_unit_presentedFunction_act (e := e) hL ℓ hr (xK i)
  obtain ⟨ρ₀, hρ₀, hext⟩ := letterExtendsUpTower k K (Desingularization.restrict (normValuation Ω) K) Ω 𝒜 e ℓ hℓ𝒜 hL hr iC
  refine ⟨max ρ₀ (Finset.univ.sup ρg),
    max_lt hρ₀ ((Finset.sup_lt_iff (by simp)).2 fun i _ => hρg i), fun ν hνρ hν1 => ?_⟩
  have hvν : Desingularization.restrict (normValuation Ω) K ν = ‖(ν : Ω)‖₊ := restrict_normValuation_apply K ν
  have hρ₀ν : ρ₀ < Desingularization.restrict (normValuation Ω) K ν := by rw [hvν]; exact lt_of_le_of_lt (le_max_left _ _) hνρ
  have hgν : ∀ i, ρg i < Desingularization.restrict (normValuation Ω) K ν := fun i => by
    rw [hvν]; exact lt_of_le_of_lt ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) hνρ
  have hν1' : Desingularization.restrict (normValuation Ω) K ν ≤ 1 := by rw [hvν]; exact hν1.le
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hνρ
  obtain ⟨j₀, hCj₀, hj⟩ := hext ν hρ₀ν hν1'
  let ν' : (Desingularization.restrict (normValuation Ω) K).integer := ⟨ν, hν1'⟩
  choose S hS hSR using fun i => hov i ν' (hgν i)
  obtain ⟨C₀, hj₀C₀, hΨ⟩ := 𝒜.elu j₀ ((Finset.univ.biUnion S ∪
    Finset.univ.image fun i => ((c i : (Desingularization.restrict (normValuation Ω) K).integer) : K)).erase 0) (Finset.notMem_erase 0 _)
  refine ⟨C₀.1, 𝒜.le_trans iC j₀ C₀ hCj₀ hj₀C₀, fun C'' hC₀C'' hsees => ?_⟩
  let C' : 𝒜.ι := ⟨C'', (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartGOfDenOver_of_isTrivialOn hw κg K C'').2 C₀.1 C₀.2 hC₀C''⟩
  have hC₀C' : 𝒜.le C₀ C' := hC₀C''
  have hj₀C' : 𝒜.le j₀ C' := 𝒜.le_trans j₀ C₀ C' hj₀C₀ hC₀C'
  have hCC' : 𝒜.le iC C' := 𝒜.le_trans iC j₀ C' hCj₀ hj₀C'
  obtain ⟨hνC', -, T, hT⟩ := hj C' hj₀C'
  have hin : ∀ x ∈ (Finset.univ.biUnion S ∪
      Finset.univ.image fun i => ((c i : (Desingularization.restrict (normValuation Ω) K).integer) : K)).erase 0,
      Desingularization.restrict (normValuation Ω) K x ≤ 1 → x ∈ 𝒜.R C' := fun x hx hv => 𝒜.le_R C₀ C' hC₀C' ((hΨ x hx).1 hv)
  have hSsub : ∀ i, (↑(S i) : Set K) ⊆ 𝒜.R C' := by
    intro i r hr
    by_cases hr0 : r = 0
    · rw [hr0]; exact (𝒜.R C').zero_mem
    · exact hin r (Finset.mem_erase.2 ⟨hr0, Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hr⟩)⟩) (hS i r hr)
  have hcC' : ∀ i, ((c i : (Desingularization.restrict (normValuation Ω) K).integer) : K) ∈ 𝒜.R C' := by
    intro i
    have h0 : ((c i : (Desingularization.restrict (normValuation Ω) K).integer) : K) ≠ 0 := by
      intro h; have := hc i; rw [h] at this; simp at this
    exact hin _ (Finset.mem_erase.2 ⟨h0, Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩) (hc i).le
  choose f' hf' hfe using fun i => hSR i (𝒜.R C') (𝒜.R_le C') (hℓ𝒜 ▸ groundField_le_chartRing 𝒜 C') (hSsub i)
  rw [hℓ𝒜] at hf'
  have hgood : ∀ i, IsResidueOneScaling 𝒜 ℓ C' ⟨ν, hνC'⟩ (xK i) (fun π => π (MvPolynomial.C ⟨_, hcC' i⟩) + f' i π) := fun i =>
    isResidueOneScaling_of_act_eq 𝒜 hL hgr' C' ⟨ν, hνC'⟩ (xK i) (hxK0 i) _ (hcC' i) (f' i) (hf' i) (hfe i)
  refine ⟨hνC', T, ⟨hCC', hsees.1, ?_, ?_, ?_, hT.2.2, ?_, ?_⟩⟩
  · intro b b' hbb'
    obtain rfl : b' = ⟨b, 𝒜.le_R iC C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    rw [hℓ𝒜]
    exact isPresentedFunctionWithResidue_isLetterExtension_apply 𝒜 hL hgr' hCC' hT b
  · intro π hπ c₀ b b' hbc hbb'
    obtain rfl : b' = ⟨b, 𝒜.le_R iC C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    exact isLetterExtension_apply_const 𝒜 hL hgr' hCC' (ν := ⟨ν, hνC'⟩) hν0 hT π hπ c₀ b hbc
  · intro b b' hbb' hmono
    obtain rfl : b' = ⟨b, 𝒜.le_R iC C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    obtain ⟨u, huR, hwu, a, hba⟩ := hmono
    let uK : K := ⟨u, C.mem_of_mem_centerRing huR⟩
    have huRK : uK ∈ 𝒜.R iC := huR
    have hvu : Desingularization.restrict (normValuation Ω) K uK = 1 := by rw [restrict_normValuation_apply, ← NormedField.valuation_apply]; exact hwu
    obtain ⟨yu, hyu, -⟩ := exists_isResidueOneScaling_of_valuation_eq_one 𝒜 hL hgr' hCC' hT ⟨uK, huRK⟩ hvu
    have hb : (b : K) = uK * ∏ i, xK i ^ a i := by
      apply Subtype.ext
      rw [hba]
      push_cast
      rfl
    rw [hℓ𝒜]
    exact exists_isLetterExtension_apply_eq_mul_of_monomial 𝒜 hL hgr' hCC' (ν := ⟨ν, hνC'⟩) hν0 hT b uK xK a hb yu hyu _ hgood
  · intro x hx
    exact 𝒜.gr_mem iC x (by rw [← hℓ𝒜]; exact hx)
  · intro π hπ
    obtain ⟨⟨τ, -, -, -, -, hl⟩, -⟩ := hT
    obtain ⟨θ, hθ, h⟩ := hl π hπ
    refine ⟨θ, hθ, fun b b' hb hbb' => ?_⟩
    obtain rfl : b' = ⟨b, 𝒜.le_R iC C' hCC' b.2⟩ := Subtype.ext hbb'.symm
    exact h b (by rw [← hℓ𝒜]; exact hb)

end Desingularization.LogResolution.PushedBall
