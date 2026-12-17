import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationWordMembership
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K}

theorem gaussNorm_expansionOfList_congr (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (c : PresentationChain F V) (hV : IsSeparatedVariety V)
    (hI : F.G.IsCoveredByHomogeneousCharts V) {R : Subalgebra vk.integer K} (hR : R ∈ V) {ν : K → ℝ} (hν : IsBoundedMulSeminorm R ν) {l l' : List (LocalPresentation vk K)}
    (hl : c.IsPresentationWordAt R l) (hl' : c.IsPresentationWordAt R l') : ∀ f ∈ R, gaussNorm ν ((expansionOfList l).τ f) = gaussNorm ν ((expansionOfList l').τ f) := by
  intro f hf
  have hk : ∀ p ∈ l, MapsCoeffsInto p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl p hp)).1
  have hk' : ∀ p ∈ l', MapsCoeffsInto p.τ R := fun p hp => (hC.mapsCoeffsInto_of_isMember c hV hI hR (isMember_of_isPresentationWordAt hl' p hp)).1
  exact gaussNorm_eq_of_coeffSpan_eq hG hν (mapsCoeffsInto_expansionOfList hA hk) (mapsCoeffsInto_expansionOfList hA hk') hf
    (hC.wordAt_eq c hV hR le_rfl hk hk' hl hl' {f})

theorem le_support_and_eq_of_isLocalizationOf {z0 z : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {ν : K → ℝ} (hz : z ≤ w.R) (hloc : IsLocalizationOf z0 w.R)
    (h0 : z0 ≤ z) (hη0 : z0 ≤ η.R) (hν : IsBoundedMulSeminorm z ν) (hge : ∀ b ∈ z0, w.v b ≤ ν b)
    (hagree : ∀ f ∈ z0, η.v f = ν f) : z ≤ η.R ∧ ∀ f ∈ z, η.v f = ν f := by
  have key : ∀ f ∈ z, f ∈ η.R ∧ η.v f = ν f := by
    intro f hf
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 f (hz hf)
    have hwb : 0 < w.v b := by
      rcases (w.nonneg b).lt_or_eq with h | h
      · exact h
      · exact absurd ((w.supp b hbu.1).1 h.symm) (not_not.mpr hbu)
    have hνb : 0 < ν b := lt_of_lt_of_le hwb (hge b hb)
    have hηb : η.v b ≠ 0 := by rw [hagree b hb]; exact hνb.ne'
    have hbη : IsUnitIn η.R b := by
      by_contra h
      exact hηb ((η.supp b (hη0 hb)).2 h)
    have hb0 : b ≠ 0 := hbu.2.1
    have hmem : a / b ∈ η.R := by
      rw [div_eq_mul_inv]; exact η.R.mul_mem (hη0 ha) hbη.2.2
    refine ⟨hmem, ?_⟩
    have e1 : a = a / b * b := by field_simp
    have m1 : η.v a = η.v (a / b) * η.v b := by
      conv_lhs => rw [e1]
      exact η.mul _ hmem _ (hη0 hb)
    have m2 : ν a = ν (a / b) * ν b := by
      conv_lhs => rw [e1]
      exact hν.mul _ hf _ (h0 hb)
    rw [hagree a ha, hagree b hb] at m1
    rw [m1] at m2
    exact mul_right_cancel₀ hνb.ne' m2
  exact ⟨fun f hf => (key f hf).1, fun f hf => (key f hf).2⟩

theorem le_support_and_eq_gaussNorm_of_isGaussPoint (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk) (c : PresentationChain F V) (hV : IsSeparatedVariety V)
    (hI : F.G.IsCoveredByHomogeneousCharts V) {w η : SeminormPoint vk K} (hg : c.IsGaussPoint w η) {z : Subalgebra vk.integer K} (hz : z ∈ V)
    (hw : w.HasCenter z) {l : List (LocalPresentation vk K)} (hl : c.IsPresentationWordAt z l) :
    z ≤ η.R ∧ η.R ∈ V ∧ ∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f) := by
  obtain ⟨R, hR, hwR, hRη, hηV, l₀, hl₀, hf⟩ := hg
  obtain rfl := hP.cen_uniq hV hR hz hwR hw
  refine ⟨hRη, hηV, fun f hf' => ?_⟩
  rw [hf f hf']
  exact gaussNorm_expansionOfList_congr hA hG hC c hV hI hR (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hl₀ hl f hf'

theorem isGenericTranslate_of_eq_gaussNorm (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hG : GaussNormProperties vk) (hP : ValuationPointProperties vk) {V' : ModelSpace vk K} (hV' : IsSeparatedVariety V')
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {σ : Type} (τ : PowerSeriesHom vk K σ) (hτ : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hz : z ∈ V') (hξ : ξ ∈ V')
    (hle : z ≤ η.R) (hw : w.HasCenter z) (hη : η.HasCenter ξ) (hK : MapsCoeffsInto τ z)
    (hf : ∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ f)) : IsGenericTranslate τ z ξ := by
  have h1 : ∀ f ∈ z, η.v f ≤ 1 := fun f hf' => by
    rw [hf f hf']; exact (hG.le_gaussNorm (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) (hK f hf')).2.1
  obtain ⟨ξ', hξ', hηξ'⟩ := hP.cen_ex hle h1
  have hξ'V : ξ' ∈ V' := ((hV.gen hV' hz).1 hξ').1
  obtain rfl := hP.cen_uniq hV' hξ hξ'V hη hηξ'
  exact hG.gen τ (isPoint_of_mem hV hV' hz) hτ hK hw hη hξ' hf

theorem isGenericTranslate_expansionOfList_of_eq_gaussNorm (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hP : ValuationPointProperties vk) {V' : ModelSpace vk K} (hV' : IsSeparatedVariety V')
    {z ξ : Subalgebra vk.integer K} {w η : SeminormPoint vk K} {l : List (LocalPresentation vk K)} (hlv : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList l).τ) (hz : z ∈ V') (hξ : ξ ∈ V')
    (hle : z ≤ η.R) (hw : w.HasCenter z) (hη : η.HasCenter ξ) (hK : MapsCoeffsInto (expansionOfList l).τ z)
    (hf : ∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) : IsGenericTranslate (expansionOfList l).τ z ξ := by
  obtain ⟨τ, hτ, -⟩ := hA.word_hom l
  have e : ⇑τ = (expansionOfList l).τ := funext hτ
  have hg' : IsGenericTranslate ⇑τ z ξ := isGenericTranslate_of_eq_gaussNorm hB hV hG hP hV' τ (by rw [e]; exact hlv) hz hξ hle hw hη
    (by rw [e]; exact hK) (by rw [e]; exact hf)
  rw [e] at hg'
  exact hg'

theorem coeff_expansionOfList_mem_subfield (K₀ : Subfield K) :
    ∀ l : List (LocalPresentation vk K), (∀ p ∈ l, ∀ f ∈ K₀, ∀ d, coeff d (p.τ f) ∈ K₀) → ∀ f ∈ K₀, ∀ d, coeff d ((expansionOfList l).τ f) ∈ K₀
  | [], _, f, hf, d => by
    classical
    change coeff d (C f) ∈ K₀
    rw [coeff_C]
    split_ifs
    · exact hf
    · exact K₀.zero_mem
  | p :: l, h, f, hf, d =>
    h p List.mem_cons_self _ (coeff_expansionOfList_mem_subfield K₀ l (fun q hq => h q (List.mem_cons_of_mem _ hq)) f hf _) _

theorem mapsFieldOfDefinitionToPowerSeries_of_isMember (c : PresentationChain F V) {S : Subalgebra vk.integer K} {l : List (LocalPresentation vk K)} (h : ∀ p ∈ l, IsMember c S p) :
    MapsFieldOfDefinitionToPowerSeries vk (expansionOfList l).τ := by
  obtain ⟨K₀, hK₀, htor, hfam, -⟩ := c.lev
  refine ⟨K₀, hK₀, coeff_expansionOfList_mem_subfield K₀ l fun p hp => ?_⟩
  rcases h p hp with rfl | ⟨m, hm, a, rfl, -⟩
  · exact htor
  · exact (hfam m hm a).2

theorem mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt (c : PresentationChain F V) {z : Subalgebra vk.integer K} {l : List (LocalPresentation vk K)}
    (hl : c.IsPresentationWordAt z l) : MapsFieldOfDefinitionToPowerSeries vk (expansionOfList l).τ := by
  obtain ⟨K₀, hK₀, htor, hfam, -⟩ := c.lev
  refine ⟨K₀, hK₀, coeff_expansionOfList_mem_subfield K₀ l fun p hp => ?_⟩
  obtain ⟨l', rfl, h2⟩ := hl
  rcases List.mem_cons.1 hp with rfl | hp'
  · exact htor
  · have key : ∀ (Ms : List (PresentationFamily V)) (L : List (LocalPresentation vk K)), List.Forall₂ (fun (m : PresentationFamily V) p => p ∈ m.presentationsAt z) Ms L →
        p ∈ L → ∃ m ∈ Ms, p ∈ m.presentationsAt z := by
      intro Ms L h
      induction h with
      | nil => intro h0; exact absurd h0 List.not_mem_nil
      | @cons m q M L hq _ ih =>
        intro h0
        rcases List.mem_cons.1 h0 with rfl | h
        · exact ⟨m, List.mem_cons_self, hq⟩
        · obtain ⟨m', hm', h'⟩ := ih h
          exact ⟨m', List.mem_cons_of_mem _ hm', h'⟩
    obtain ⟨m, hm, i, rfl, -⟩ := key _ _ h2 hp'
    exact (hfam m hm i).2

theorem eq_gaussNorm_and_isGenericTranslate (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) (hC : ChainProperties vk) (hP : ValuationPointProperties vk) (c : PresentationChain F V)
    (hV' : IsSeparatedVariety V) (hI : F.G.IsCoveredByHomogeneousCharts V) {w η : SeminormPoint vk K} (hg : c.IsGaussPoint w η) {z ξ : Subalgebra vk.integer K}
    (hz : z ∈ V) (hξ : ξ ∈ V) (hw : w.HasCenter z) (hη : η.HasCenter ξ) {l : List (LocalPresentation vk K)} (hl : c.IsPresentationWordAt z l) :
    (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) ∧ IsGenericTranslate (expansionOfList l).τ z ξ := by
  obtain ⟨hle, -, hf⟩ := le_support_and_eq_gaussNorm_of_isGaussPoint hA hG hC hP c hV' hI hg hz hw hl
  exact ⟨hf, isGenericTranslate_expansionOfList_of_eq_gaussNorm hB hV hA hG hP hV' (mapsFieldOfDefinitionToPowerSeries_of_isPresentationWordAt c hl) hz hξ hle hw hη (mapsCoeffsInto_of_isPresentationWordAt hA hC hV' hI hz hl) hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussPointDescent
