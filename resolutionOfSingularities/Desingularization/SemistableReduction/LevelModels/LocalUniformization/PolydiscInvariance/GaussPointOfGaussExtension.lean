import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CoeffsInGaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionRankConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem radiusPow_eq_prod (c : ι → ℝ) (d : ι →₀ ℕ) : radiusPow c d = ∏ a ∈ d.support, c a ^ d a := rfl

theorem isBoundedOnPolydisc_of_mem_adjoin (hWeightedBoundProperties : WeightedBoundProperties vk) {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint vk K} {ζ : SeminormPoint vk K'}
    (hG : IsGaussExtension i v c η ζ) {σ : Type} (τ' : PowerSeriesHom vk K' σ)
    (h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (i f)) (η.v f)) (h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (v a)) (c a)) :
    ∀ x ∈ Algebra.adjoin vk.integer (i '' (η.R : Set K) ∪ Set.range v), IsBoundedOnPolydisc ζ (fun _ => 1) (τ' x) (ζ.v x) := by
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

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isInvariantUnderUnitPolydisc_of_gaussNorm_eq (hL : CubeTowers.AlgebraicLemmas vk) (hFc : CubeTowers.FamilyLemmas vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (A : LocalizedFrame vk) (η : A.Point) (R : Subalgebra vk.integer A.K)
    (hR : R ∈ A.variety) (hηc : η.HasCenter R) (hηX : η.R ∈ A.variety) (l : List (LocalPresentation vk A.K)) (hl : A.c.IsPresentationWordAt R l)
    (hg : ∀ f ∈ R, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η ((expansionOfList l).τ f)) (τh : PowerSeriesHom vk A.K (expansionOfList l).σ) (hτ : ∀ f, τh f = (expansionOfList l).τ f)
    (hm : IsDeformationMap τh) : IsInvariantUnderUnitPolydisc η τh := by
  have hX : IsSeparatedVariety A.variety := A.F.var
  have hkeep : MapsCoeffsInto (expansionOfList l).τ (R : Set A.K) := hFc.seriesExpansion_exists.word_keeps l R.zero_mem fun p hp =>
    (hFc.chainProperties.mapsCoeffsInto_of_isMember A.c hX A.F.inv hR ((hFc.chainProperties.word_ok A.c hR hl).1 p hp)).1
  have hloc : IsLocalizationOf R η.R :=
    (hL.base.spec_iff.1 ((hL.var.gen hX hR).2 ⟨hηX, hηc.1⟩)).2
  refine hWeightedBoundProperties.frac τh (fun _ => zero_le_one) hm hloc fun f hf => ?_
  rw [hτ]
  exact isBoundedOnPolydisc_of_gaussNorm_eq hWeightedBoundProperties hηc (hkeep f hf) (hg f hf)

theorem coeff_rename_eq_zero_or_exists {K : Type u} [Field K] {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) (d' : σ' →₀ ℕ) :
    coeff d' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e F) = 0 ∨ ∃ d₀, coeff d' (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename e F) = coeff d₀ F := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.rename
  rw [show ∀ g : (σ' →₀ ℕ) → K, coeff d' (g : MvPowerSeries σ' K) = g d' from fun g => rfl]
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem isGaussPoint_of_isGaussExtension (hL : CubeTowers.AlgebraicLemmas vk) (hFc : CubeTowers.FamilyLemmas vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hGE : GaussExtensionProperties vk) (hW : BallFamilies.CubeWordsExtend vk)
    (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (η : A.Point) (ζ : B.Point) (c : ι → ℝ) (hη : η ∈ A.F.tube A.variety) (hcb : ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1)
    (hG : IsGaussExtension i v c η ζ) (hisG : IsGaussPoint A η) : IsGaussPoint B ζ := by
  obtain ⟨htube, hcen⟩ := mem_tube_and_hasCenter_of_isGaussExtension hL hGE A B i ι v N hc η ζ c hη hcb hG
  obtain ⟨-, R, hR, hηc, -, hηX, l, hl, hg⟩ := hisG
  obtain ⟨R', hR', hζc, hdom, -⟩ := hcen R hR hηc
  obtain ⟨l', hl', e, e', -, -, -, hτi, hτv⟩ := hW A B i ι v N hc R' hR' R hR hdom l hl
  obtain ⟨τh, hτh, hmh⟩ := hFc.seriesExpansion_exists.word_hom l
  obtain ⟨τh', hτh', hmh'⟩ := hFc.seriesExpansion_exists.word_hom l'
  have hfixA : IsInvariantUnderUnitPolydisc η τh := isInvariantUnderUnitPolydisc_of_gaussNorm_eq hL hFc hWeightedBoundProperties A η R hR hηc hηX l hl hg τh hτh hmh
  have hρ : ∀ _ : (expansionOfList l').σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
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
  have hfix : IsInvariantUnderUnitPolydisc ζ τh' := hWeightedBoundProperties.frac τh' hρ hmh' hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hWeightedBoundProperties hG τh' h1 h2)
  refine ⟨htube, R', hR', hζc, hζc.1, htube.1, l', hl', fun f hf => ?_⟩
  rw [← hτh']
  exact (gaussNorm_eq_of_isBoundedOnPolydisc hWeightedBoundProperties (hfix f (hζc.1 hf)) (hmh' f)).symm

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
