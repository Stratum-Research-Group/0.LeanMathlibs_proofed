import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.GaussNormOnAdjoin
import Desingularization.SemistableReduction.SeriesFamilies.CodimensionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem radiusPow_eq_prod (c : ι → ℝ) (d : ι →₀ ℕ) : radiusPow c d = ∏ a ∈ d.support, c a ^ d a := rfl

theorem isBoundedOnPolydisc_of_mem_adjoin_of_isGaussExtension (hWeightedBoundProperties : WeightedBoundProperties k) {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : Desingularization.LogRegularModels.SeminormPoint k K} {ζ : Desingularization.LogRegularModels.SeminormPoint k K'}
    (hG : IsGaussExtension i v c η ζ) {σ : Type} (τ' : SeriesAlgHom k K' σ)
    (h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (i f)) (η.v f)) (h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (v a)) (c a)) :
    ∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), IsBoundedOnPolydisc ζ (fun _ => 1) (τ' x) (ζ.v x) := by
  intro x hx
  obtain ⟨P, hP, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin η.R i v hx
  have hρ : ∀ _ : σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hval := hG.2.2.2 P hP
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine isBoundedOnPolydisc_sum hWeightedBoundProperties hρ _ _ (ζ.nonneg _) fun d _ => ?_
  rw [map_mul, map_prod]
  have hp : IsBoundedOnPolydisc ζ (fun _ => 1) (∏ a ∈ d.support, τ' (v a ^ d a)) (∏ a ∈ d.support, c a ^ d a) :=
    isBoundedOnPolydisc_prod hWeightedBoundProperties hρ _ _ _ fun a _ => by rw [map_pow]; exact isBoundedOnPolydisc_pow hWeightedBoundProperties hρ (h2 a) _
  have hm := hWeightedBoundProperties.mul hρ (h1 _ (hP d)) hp
  refine hWeightedBoundProperties.mono hm (fun s => ⟨hρ s, le_rfl⟩) ?_
  have h := hval d
  rw [radiusPow_eq_prod, MvPolynomial.eval₂_eq] at h
  exact h
end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem isInvariant_composeList_of_toFun_eq_gaussNorm (hL : Cubes.LocalAlgebraInputs k) (hFc : Cubes.FamilyResults k) (hWeightedBoundProperties : WeightedBoundProperties k) (A : LocalizedFrame k) (η : A.Point) (R : Subalgebra k A.K)
    (hR : R ∈ A.space) (hηc : η.HasCenter R) (hηX : η.R ∈ A.space) (l : List (LocalPresentation k A.K)) (hl : A.c.IsPresentationWordAt R l)
    (hg : ∀ f ∈ R, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η ((composeList l).τ f)) (τh : SeriesAlgHom k A.K (composeList l).σ) (hτ : ∀ f, τh f = (composeList l).τ f)
    (hm : IsDeformation τh) : IsInvariantUnderUnitPolydisc η τh := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hkeep : PreservesCoeffs (composeList l).τ (R : Set A.K) := hFc.seriesExpansion_exists.word_keeps l R.zero_mem fun p hp =>
    (hFc.chainProperties.mapsCoeffsInto_of_isMember A.c hX A.F.inv hR ((hFc.chainProperties.word_ok A.c hR hl).1 p hp)).1
  have hloc : IsLocalizationOf R η.R :=
    (hL.base.spec_iff.1 ((hL.var.gen hX hR).2 ⟨hηX, hηc.1⟩)).2
  refine hWeightedBoundProperties.frac τh (fun _ => zero_le_one) hm hloc fun f hf => ?_
  rw [hτ]
  exact isBoundedOnPolydisc_of_toFun_eq_gaussNorm hWeightedBoundProperties hηc (hkeep f hf) (hg f hf)

theorem coeff_rename_eq_zero_or_exists {K : Type u} [Field K] {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) (d' : σ' →₀ ℕ) :
    coeff d' (Desingularization.SemistableReduction.BallFamilies.rename e F) = 0 ∨ ∃ d₀, coeff d' (Desingularization.SemistableReduction.BallFamilies.rename e F) = coeff d₀ F := by
  unfold Desingularization.SemistableReduction.BallFamilies.rename
  rw [show ∀ g : (σ' →₀ ℕ) → K, coeff d' (g : MvPowerSeries σ' K) = g d' from fun g => rfl]
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem isGaussPoint_of_isGaussExtension (hL : Cubes.LocalAlgebraInputs k) (hFc : Cubes.FamilyResults k) (hWeightedBoundProperties : WeightedBoundProperties k) (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsLift k)
    (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (η : A.Point) (ζ : B.Point) (c : ι → ℝ) (hη : η ∈ A.F.tube A.space) (hcb : ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1)
    (hG : IsGaussExtension i v c η ζ) (hisG : IsGaussPoint A η) : IsGaussPoint B ζ := by
  obtain ⟨htube, hcen⟩ := isGaussExtension_mem_tube_and_center hL hGE A B i ι v N hc η ζ c hη hcb hG
  obtain ⟨-, R, hR, hηc, -, hηX, l, hl, hg⟩ := hisG
  obtain ⟨R', hR', hζc, hdom, -⟩ := hcen R hR hηc
  obtain ⟨l', hl', e, e', -, -, -, hτi, hτv⟩ := hW A B i ι v N hc R' hR' R hR hdom l hl
  obtain ⟨τh, hτh, hmh⟩ := hFc.seriesExpansion_exists.word_hom l
  obtain ⟨τh', hτh', hmh'⟩ := hFc.seriesExpansion_exists.word_hom l'
  have hfixA : IsInvariantUnderUnitPolydisc η τh := isInvariant_composeList_of_toFun_eq_gaussNorm hL hFc hWeightedBoundProperties A η R hR hηc hηX l hl hg τh hτh hmh
  have hρ : ∀ _ : (composeList l').σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hiR : ∀ f ∈ η.R, i f ∈ ζ.R := fun f hf => by rw [hG.1.1] at hf; exact hf
  have h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τh' (i f)) (η.v f) := by
    intro f hf
    rw [hτh', hτi, ← hτh]
    have hb := hfixA f hf
    refine ⟨fun d' => ?_, fun d' => ?_⟩
    · rcases coeff_rename_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom (τh f)) d' with h | ⟨d₀, h⟩
      · rw [h]; exact ζ.R.zero_mem
      · rw [h, MvPowerSeries.coeff_map]; exact hiR _ (hb.1 d₀)
    · rw [radiusPow_one hWeightedBoundProperties, mul_one]
      rcases coeff_rename_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom (τh f)) d' with h | ⟨d₀, h⟩
      · rw [h, toFun_zero]; exact η.nonneg f
      · rw [h, MvPowerSeries.coeff_map]
        have hb2 := hb.2 d₀
        rw [radiusPow_one hWeightedBoundProperties, mul_one] at hb2
        show ζ.v (i _) ≤ _
        rw [← hG.1.2]; exact hb2
  have h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τh' (v a)) (c a) := by
    intro a
    rw [hτh', hτv]
    have hva : v a ∈ ζ.R := hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
    have h3 := hWeightedBoundProperties.mul hρ ((hWeightedBoundProperties.const hρ).1 (v a) hva)
      (hWeightedBoundProperties.add hρ (isBoundedOnPolydisc_one hWeightedBoundProperties ζ hρ) ((hWeightedBoundProperties.const hρ).2 (e' a))).1
    rwa [hG.2.2.1 a, mul_one] at h3
  have hfix : IsInvariantUnderUnitPolydisc ζ τh' := hWeightedBoundProperties.frac τh' hρ hmh' hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin_of_isGaussExtension hWeightedBoundProperties hG τh' h1 h2)
  refine ⟨htube, R', hR', hζc, hζc.1, htube.1, l', hl', fun f hf => ?_⟩
  rw [← hτh']
  exact (gaussNorm_eq_of_isBoundedOnPolydisc hWeightedBoundProperties (hfix f (hζc.1 hf)) (hmh' f)).symm

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
