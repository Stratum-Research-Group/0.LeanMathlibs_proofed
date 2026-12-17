import Desingularization.SemistableReduction.PolydiscInvariance.NormOneLocalization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {s : ℕ}
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {η' : Desingularization.LogRegularModels.SeminormPoint k K'} {i : K →ₐ[k] K'} {v : Fin s → K'} {c : Fin s → ℝ} {R₀ : Subalgebra k K}

theorem toFun_le_one_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hR' : η'.R = ⊤) (hcen : η.HasCenter R₀) :
    ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v), η'.v g ≤ 1 := by
  intro g hg
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  refine toFun_eval₂_le hR' i v P 1 zero_le_one fun d => ?_
  rw [← hGE.1.2, hvc]
  have h0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  exact mul_le_one₀ (hcen.2 _ (hP d)).1 (radiusPow_nonneg h0 d)
    (radiusPow_le_one h0 (fun a => (hc a).2) d)

theorem exists_lt_one_toFun_le_of_mem_adjoin (hGE : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a ∧ c a ≤ 1) (hη : η.R = ⊤) (hR' : η'.R = ⊤)
    (hcen : η.HasCenter R₀) (hM : MaximalIdealNormBounded η R₀) : ∃ c' < 1, ∀ g ∈ Algebra.adjoin k (i '' (R₀ : Set K) ∪ Set.range v),
      η'.v g < 1 → η'.v g ≤ c' := by
  classical
  obtain ⟨cR, hcR, hcRb⟩ := hM
  have hm : ∃ m, 0 ≤ m ∧ m < 1 ∧ ∀ a, c a < 1 → c a ≤ m := by
    by_cases hne : (Finset.univ.filter fun a => c a < 1).Nonempty
    · obtain ⟨a0, ha0, hmax⟩ := Finset.exists_max_image _ c hne
      exact ⟨c a0, (hc a0).1.le, (Finset.mem_filter.1 ha0).2,
        fun a ha => hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun a ha => absurd ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩ hne⟩
  obtain ⟨m, hm0, hm1, hm⟩ := hm
  refine ⟨max cR m, max_lt hcR hm1, fun g hg hlt => ?_⟩
  obtain ⟨P, hP, rfl⟩ := exists_eval₂_eq_of_mem_adjoin i v R₀ g hg
  have hvc : (fun a => η'.v (v a)) = c := funext hGE.2.2.1
  have h0 : ∀ a, 0 ≤ c a := fun a => (hc a).1.le
  refine toFun_eval₂_le hR' i v P _ (le_max_of_le_right hm0) fun d => ?_
  rw [← hGE.1.2, hvc]
  have hgauss := hGE.2.2.2 P (fun d => mem_ring_of_ring_eq_top hη _) d
  have hPd1 : η.v (P.coeff d) ≤ 1 := (hcen.2 _ (hP d)).1
  by_cases hex : ∃ a, d a ≠ 0 ∧ c a < 1
  · obtain ⟨a, hda, hca⟩ := hex
    calc η.v (P.coeff d) * radiusPow c d ≤ 1 * c a :=
          mul_le_mul hPd1 (radiusPow_le_of_ne_zero h0 (fun a => (hc a).2) d hda) (radiusPow_nonneg h0 d) zero_le_one
      _ ≤ max cR m := by rw [one_mul]; exact le_max_of_le_right (hm a hca)
  · push Not at hex
    have hrp : radiusPow c d = 1 := radiusPow_eq_one d fun a ha => le_antisymm (hc a).2 (hex a ha)
    rw [hrp, mul_one] at hgauss ⊢
    have hlt' : η.v (P.coeff d) < 1 := lt_of_le_of_lt hgauss hlt
    exact le_max_of_le_left (hcRb _ ⟨hP d, (hcen.2 _ (hP d)).2.1 hlt'⟩)

theorem isGroupLaw_of_inducesFixing (hV : IsPureTranscendentalExtension i v) (p : LocalPresentation k K) (τ' : SeriesAlgHom k K' (Fin p.N)) (hid : ∀ f, constantCoeff (τ' f) = f)
    (hT : τ' (i p.T) = C (i p.T)) (hE : ExtendsFixing i v p.τ τ') (p' : LocalPresentation k K') (hI : Cubes.InducesFixing i v p p') (hg : p'.IsGroupLaw) :
    LocalPresentation.IsGroupLaw (⟨p.N, τ', hid, i p.T, p.ε, hT⟩ : LocalPresentation k K') := by
  obtain ⟨N', τ'', id0'', T'', ε'', fixT''⟩ := p'
  obtain ⟨⟨hN, hε, ⟨hTm, hTe⟩, hc⟩, hv⟩ := hI
  change N' = p.N at hN
  subst hN
  have hε' : ε'' = p.ε := funext fun a => by simpa using hε a
  have hT' : T'' = i p.T := hTe
  have hτ : τ'' = τ' := by
    refine algHom_ext_of_isPureTranscendentalExtension hV τ'' τ' (fun f => ?_) (fun b => ?_)
    · refine MvPowerSeries.ext fun d => ?_
      obtain ⟨hf, e⟩ := hc ⟨f, Algebra.mem_top⟩ d
      have e' : coeff d (τ'' (i f)) = i (coeff d (p.τ f)) := by simpa using e
      rw [e', hE.1 f d]
    · exact (hv b).trans (hE.2 b).symm
  subst hε' hT' hτ
  exact hg

end Desingularization.SemistableReduction.CubeTranslations.NormOneLocalization
