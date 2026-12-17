import Foliation.AllRanks.Global.FoliationFreePatching.NormalizedBlowupOpens

namespace Foliation.AllRanks.Global.FoliationFreePatching
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels Curves.GlobalStep IdealExtension

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

def listProdIdeal : List (IdealSheaf k K) → IdealSheaf k K
  | [] => oneIdeal
  | a :: l => mulIdeal a (listProdIdeal l)

theorem isFrameSupportedIdeal_listProdIdeal {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) :
    ∀ l : List (IdealSheaf k K), (∀ I ∈ l, IsFrameSupportedIdeal W β I) → IsFrameSupportedIdeal W β (listProdIdeal l)
  | [], _ => FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
  | a :: l, h => FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW (h a (List.mem_cons_self ..)) (isFrameSupportedIdeal_listProdIdeal hW hβ l fun I hI => h I (List.mem_cons_of_mem _ hI))

theorem nbl_mulIdeal_over_right {W : Model k K} (hW : IsNormalVariety W) {J J' : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (hJ' : IsCoherentIdeal W J') :
    LiesOver (normalizedBlowup W (mulIdeal J J')) (normalizedBlowup W J') := by
  rw [((ChartProperties.normalizedBlowupProperties k).mul hW hJ hJ').2]
  exact nbl_mulIdeal_over_left hW hJ' hJ

theorem nbl_listProdIdeal_over {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) :
    ∀ l : List (IdealSheaf k K), (∀ I ∈ l, IsFrameSupportedIdeal W β I) → ∀ I ∈ l, LiesOver (normalizedBlowup W (listProdIdeal l)) (normalizedBlowup W I)
  | [], _, I, hI => by simp at hI
  | a :: l, h, I, hI => by
    have ha : IsFrameSupportedIdeal W β a := h a (List.mem_cons_self ..)
    have hl : ∀ I ∈ l, IsFrameSupportedIdeal W β I := fun I hI => h I (List.mem_cons_of_mem _ hI)
    have hP : IsFrameSupportedIdeal W β (listProdIdeal l) := isFrameSupportedIdeal_listProdIdeal hW hβ l hl
    rcases List.mem_cons.1 hI with rfl | hI
    · exact nbl_mulIdeal_over_left hW ha.1 hP.1
    · exact FrameOfVariety.over_trans (nbl_mulIdeal_over_right hW ha.1 hP.1) (nbl_listProdIdeal_over hW hβ l hl I hI)

theorem minZero_fn {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {p : IdealQuotientPresentation k K}
    (hp : p.IsFrameSupported W β) : p.minZero.toFun W β = fun w => min (p.toFun W β w) 0 := by
  funext w
  have hN : (0 : ℝ) < p.N := by exact_mod_cast hp.2.2
  simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.minZero]
  rw [FrameOfVariety.negLogIdealNorm_addIdeal hW hβ hp.1 hp.2.1]
  rcases le_total (negLogIdealNorm W p.J₁ w.pt) (negLogIdealNorm W p.J₂ w.pt) with h | h
  · rw [min_eq_left h, min_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le)]
  · rw [min_eq_right h, min_eq_right (div_nonneg (by linarith) hN.le)]
    simp

end

theorem existsStructureStronglySeeing' : ExistsStructureStronglySeeing.{u} := by
  intro k K _ _ _ _ W β hW hβ Kc hKc W' V hs n Ψ hΨ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨⟨J₀, hJ₀, rfl⟩, hV, htube⟩ := hs
  let l : List (IdealSheaf k K) := β :: oneIdeal :: (List.ofFn (fun i => (Ψ i).J₁) ++ List.ofFn (fun i => (Ψ i).J₂) ++
    List.ofFn (fun i => addIdeal (Ψ i).J₁ (Ψ i).J₂))
  have hl : ∀ I ∈ l, IsFrameSupportedIdeal W β I := by
    intro I hI
    simp only [l, List.mem_cons, List.mem_append, List.mem_ofFn] at hI
    rcases hI with rfl | rfl | ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact FrameOfVariety.isFrameSupportedIdeal_self hW hβ
    · exact FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ
    · exact (hΨ i).1
    · exact (hΨ i).2.1
    · exact FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (hΨ i).1 (hΨ i).2.1
  have hP : IsFrameSupportedIdeal W β (listProdIdeal l) := isFrameSupportedIdeal_listProdIdeal hW hβ l hl
  have hJP : IsFrameSupportedIdeal W β (mulIdeal J₀ (listProdIdeal l)) := FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hJ₀ hP
  have hW''v : IsNormalVariety (normalizedBlowup W (mulIdeal J₀ (listProdIdeal l))) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJP.1).1
  have hYv : IsNormalVariety (normalizedBlowup W J₀) := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJ₀.1).1
  have hovW : LiesOver (normalizedBlowup W (mulIdeal J₀ (listProdIdeal l))) W := ((ChartProperties.normalizedBlowupChartDescription k).var hW hJP.1).2.1.1
  have hov0 : LiesOver (normalizedBlowup W (mulIdeal J₀ (listProdIdeal l))) (normalizedBlowup W J₀) := nbl_mulIdeal_over_left hW hJ₀.1 hP.1

  have hpr : ∀ I ∈ l, ∀ R ∈ normalizedBlowup W (mulIdeal J₀ (listProdIdeal l)), IsPrincipalAt (pullback W I) R := by
    intro I hI
    exact ((ChartProperties.normalizedBlowupProperties k).over_iff hW (hl I hI).1 (fun R hR => FrameOfVariety.isPoint_of_mem_isVariety hW''v hR) hovW).2
      (FrameOfVariety.over_trans (nbl_mulIdeal_over_right hW hJ₀.1 hP.1) (nbl_listProdIdeal_over hW hβ l hl I hI))
  have mem1 : ∀ i, (Ψ i).J₁ ∈ l := fun i => by simp [l, List.mem_ofFn]
  have mem2 : ∀ i, (Ψ i).J₂ ∈ l := fun i => by simp [l, List.mem_ofFn]
  have mem3 : ∀ i, addIdeal (Ψ i).J₁ (Ψ i).J₂ ∈ l := fun i => by simp [l, List.mem_ofFn]
  have hpreV : preimageModel (normalizedBlowup W (mulIdeal J₀ (listProdIdeal l))) V ⊆ normalizedBlowup W (mulIdeal J₀ (listProdIdeal l)) := fun R hR => hR.1
  have hteq : tube W β (preimageModel (normalizedBlowup W (mulIdeal J₀ (listProdIdeal l))) V) = tube W β V :=
    FrameOfVariety.tube_preimageModel hW hβ (FrameOfVariety.isModel_nbl hW hβ hJ₀) (FrameOfVariety.isModel_nbl hW hβ hJP) hov0 hV.1
  refine ⟨normalizedBlowup W (mulIdeal J₀ (listProdIdeal l)), preimageModel (normalizedBlowup W (mulIdeal J₀ (listProdIdeal l))) V,
    ⟨⟨_, hJP, rfl⟩, ((ChartProperties.normalVarietyProperties k).preim hW''v hYv hov0 hV).1, by rw [hteq]; exact htube⟩, hov0, rfl, hteq,
    ⟨⟨FrameOfVariety.isFrameSupportedIdeal_self hW hβ, FrameOfVariety.isFrameSupportedIdeal_oneIdeal hW hβ, one_pos⟩, fun R hR =>
      ⟨hpr β (by simp [l]) R (hpreV hR), hpr oneIdeal (by simp [l]) R (hpreV hR)⟩⟩, fun i => ?_⟩
  refine ⟨⟨hΨ i, fun R hR => ⟨hpr _ (mem1 i) R (hpreV hR), hpr _ (mem2 i) R (hpreV hR)⟩⟩,
    ⟨⟨FrameOfVariety.isFrameSupportedIdeal_addIdeal hW (hΨ i).1 (hΨ i).2.1, (hΨ i).2.1, (hΨ i).2.2⟩,
      fun R hR => ⟨hpr _ (mem3 i) R (hpreV hR), hpr _ (mem2 i) R (hpreV hR)⟩⟩, minZero_fn hW hβ (hΨ i)⟩

end Foliation.AllRanks.Global.FoliationFreePatching
