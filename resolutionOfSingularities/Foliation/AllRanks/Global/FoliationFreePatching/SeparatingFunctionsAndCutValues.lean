import Foliation.AllRanks.Global.FoliationFreePatching.Statements
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice
import Foliation.Curves.GlobalStep.GluingIdealsConstruction

namespace Foliation.AllRanks.Global.FoliationFreePatching
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra Compat.Patching Statement.CompleteModels Curves.GlobalStep

universe u

theorem separatingFunctionsWithConstant (c : ℚ) : SeparatingFunctionsWithConstant.{u} c := by
  intro k K _ _ _ _ W β hW hβ Kc₀ Kc₁ hK₀ hK₁ W₀ V₀ W₁ V₁ hs₀ hs₁
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have := FrameOfVariety.compactSpace_LT hW hβ
  have := FrameOfVariety.t2Space_LT hW hβ
  have hKc : IsCompact (Kc₀ ∪ Kc₁) := hK₀.union hK₁
  have hI₀ : Kc₀ ⊆ interiorTube W β V₀ := subset_interior_iff_mem_nhdsSet.2 hs₀.2.2
  have hI₁ : Kc₁ ⊆ interiorTube W β V₁ := subset_interior_iff_mem_nhdsSet.2 hs₁.2.2
  have hA : IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) := hKc.diff isOpen_interior
  have hB : IsCompact ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀) := hKc.diff isOpen_interior
  have hdisj : Disjoint ((Kc₀ ∪ Kc₁) \ interiorTube W β V₁) ((Kc₀ ∪ Kc₁) \ interiorTube W β V₀) := by
    rw [Set.disjoint_left]
    rintro w ⟨hw, hw1⟩ ⟨-, hw0⟩
    rcases hw with h | h
    · exact hw0 (hI₀ h)
    · exact hw1 (hI₁ h)
  refine ⟨⟨hI₀, hI₁, hA, hB, hdisj⟩, ?_, ?_⟩
  · obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hA.isClosed hB.isClosed hdisj
    obtain ⟨ψ, hψ, hψf⟩ := FrameOfVariety.exists_mem_rationalIdealFunctions_approx hW hβ (fun w => (|(c : ℝ)| + 2) * f w - 1 / 2) (by fun_prop) (1 / 4)
      (by norm_num)
    refine ⟨ψ, hψ, fun w hw => ?_, fun w hw => ?_⟩
    · have h := hψf w
      have h0 : f w = 0 := hf0 hw
      rw [h0, abs_lt] at h
      linarith [h.1, h.2]
    · have h := hψf w
      have h1 : f w = 1 := hf1 hw
      rw [h1, abs_lt] at h
      have hc := le_abs_self (c : ℝ)
      linarith [h.1, h.2]
  · intro ψ hψ hneg hbig
    have hc : Continuous ψ := FrameOfVariety.continuous_of_mem_rationalIdealFunctions hW hβ hψ
    have hclosed : IsClosed {w | 0 ≤ ψ w ∧ ψ w ≤ (c : ℝ)} :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hmidc : IsCompact ((Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ (c : ℝ)}) := hKc.inter_right hclosed
    have hmid : (Kc₀ ∪ Kc₁) ∩ {w | 0 ≤ ψ w ∧ ψ w ≤ (c : ℝ)} ⊆ interiorTube W β V₀ ∩ interiorTube W β V₁ := by
      rintro w ⟨hw, h0, h7⟩
      refine ⟨?_, ?_⟩
      · by_contra hn
        have := hbig w ⟨hw, hn⟩
        linarith
      · by_contra hn
        have := hneg w ⟨hw, hn⟩
        linarith
    refine ⟨hmidc, hmid, ?_⟩
    have hUo : IsOpen (interiorTube W β V₀ ∩ interiorTube W β V₁) := isOpen_interior.inter isOpen_interior
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hmidc.isClosed hUo.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hmid)
    obtain ⟨χ, hχ, hχf⟩ := FrameOfVariety.exists_mem_rationalIdealFunctions_approx hW hβ (fun w => 1 / 2 - f w) (by fun_prop) (1 / 4) (by norm_num)
    refine ⟨χ, hχ, fun w hw => ?_, fun w hw => ?_⟩
    · have h := hχf w
      have h0 : f w = 0 := hf0 hw
      rw [h0, abs_lt] at h
      linarith [h.1, h.2]
    · by_contra hn
      have h := hχf w
      have h1 : f w = 1 := hf1 hn
      rw [h1, abs_lt] at h
      have hw' : 0 ≤ χ w := hw
      linarith [h.1, h.2]

theorem separatingFunctionsExist : SeparatingFunctionsExist.{u} := separatingFunctionsExist_of_separatingFunctionsWithConstant (separatingFunctionsWithConstant 11)

theorem exists_uniform_bound_negLogIdealNorm {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] {W : Model k K} {β : IdealSheaf k K}
    (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) (n : ℕ) (I : Fin n → IdealSheaf k K) (hI : ∀ j, IsFrameSupportedIdeal W β (I j)) :
    ∃ C₂ : ℕ, 0 < C₂ ∧ ∀ w : AnalyticFrameLocus W β, ∀ j, negLogIdealNorm W (I j) w.pt < (C₂ : ℝ) / 5 := by
  choose N hN using fun j => FrameOfVariety.negLogIdealNormOnLocus_bounded hW hβ (hI j)
  refine ⟨5 * (∑ j, N j + 1), by omega, fun w j => ?_⟩
  have h1 : negLogIdealNormOnLocus W β W (I j) w ≤ N j := (hN j w).2
  have h2 : (N j : ℝ) ≤ ∑ j, (N j : ℝ) :=
    Finset.single_le_sum (f := fun j => (N j : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
  show negLogIdealNormOnLocus W β W (I j) w < _
  push_cast
  linarith

theorem cutOffPowersInvertible : CutOffPowersInvertible.{u} := by
  intro k K _ _ _ _ W β hW hβ
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  refine ⟨fun p p' hp hp' hN hfn e => ?_, fun n I hI => exists_uniform_bound_negLogIdealNorm hW hβ n I hI⟩
  have hNpos : (0 : ℝ) < p.N := by exact_mod_cast hp.2.2
  have key1 : ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W p.J₁ w.pt - negLogIdealNorm W p.J₂ w.pt = p.N * p.toFun W β w := by
    intro w; simp only [IdealQuotientPresentation.toFun]; field_simp
  have key2 : ∀ w : AnalyticFrameLocus W β, negLogIdealNorm W p'.J₁ w.pt - negLogIdealNorm W p'.J₂ w.pt = p.N * min (p.toFun W β w) 0 := by
    intro w
    have h : p'.toFun W β w = min (p.toFun W β w) 0 := congrFun hfn w
    rw [← h]; simp only [IdealQuotientPresentation.toFun]; rw [hN]; field_simp
  refine ⟨⟨FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hp'.2.1 e, FrameOfVariety.isFrameSupportedIdeal_powIdeal hW hp'.1 e, fun w => ?_⟩,
    ⟨FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp.1 hp'.2.1) e, FrameOfVariety.isFrameSupportedIdeal_powIdeal hW (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp.2.1 hp'.1) e, fun w => ?_⟩, ?_⟩
  · rw [FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hp'.2.1, FrameOfVariety.negLogIdealNorm_powIdeal hW hβ hp'.1]
    have k2 := key2 w
    have : max 0 (- p.toFun W β w) = - min (p.toFun W β w) 0 := by
      rcases le_total (p.toFun W β w) 0 with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
      · rw [min_eq_right h, max_eq_left (by linarith)]; ring
    rw [this]
    push_cast
    linear_combination (-(e : ℝ)) * k2
  · rw [FrameOfVariety.negLogIdealNorm_powIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp.1 hp'.2.1), FrameOfVariety.negLogIdealNorm_powIdeal hW hβ (FrameOfVariety.isFrameSupportedIdeal_mulIdeal hW hp.2.1 hp'.1),
      FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp.1 hp'.2.1, FrameOfVariety.negLogIdealNorm_mulIdeal hW hβ hp.2.1 hp'.1]
    have k1 := key1 w
    have k2 := key2 w
    have : max 0 (p.toFun W β w) = p.toFun W β w - min (p.toFun W β w) 0 := by
      rcases le_total (p.toFun W β w) 0 with h | h
      · rw [max_eq_left h, min_eq_left h]; ring
      · rw [max_eq_right h, min_eq_right h]; ring
    rw [this]
    push_cast
    linear_combination (e : ℝ) * k1 - (e : ℝ) * k2
  · intro W' V hW' hV hs hs' R hR
    have a := hs.2 R hR
    have b := hs'.2 R hR
    exact ⟨principal_pull_powIdeal_on_open_of_bModel hW hW' hV hR b.2 e, principal_pull_powIdeal_on_open_of_bModel hW hW' hV hR b.1 e,
      principal_pull_powIdeal_on_open_of_bModel hW hW' hV hR (principal_pull_mulIdeal hW hW' hV hR a.1 b.2) e,
      principal_pull_powIdeal_on_open_of_bModel hW hW' hV hR (principal_pull_mulIdeal hW hW' hV hR a.2 b.1) e⟩

end Foliation.AllRanks.Global.FoliationFreePatching
