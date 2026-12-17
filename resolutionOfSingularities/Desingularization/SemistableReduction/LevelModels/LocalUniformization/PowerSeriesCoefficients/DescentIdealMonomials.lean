import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BoundaryIdealPow
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma span_singleton_pow {O : Subalgebra vk.integer K'} (y : K') (n : ℕ) :
    (Submodule.span O {y}) ^ n = Submodule.span O {y ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, span_singleton_mul_span_singleton, pow_succ]

lemma map_pow_mul_zpow_neg_eq (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) (M : ℕ) (g c : K) (e : ℤ) :
    i (g ^ M * c ^ (-e)) = (μ ^ M * i c) ^ (-e) * (i g * μ ^ e) ^ M := by
  rw [map_mul, map_pow, map_zpow₀]
  exact pow_mul_zpow_neg_eq (i g) (i c) μ M e hμ
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma pow_mul_zpow_neg_mem_descentIdeal (hB : SpecLocalizationProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hμ0 : μ ≠ 0) {R₀ C₁ : Subalgebra vk.integer A.K} (hR₀C : R₀ ∈ spec C₁) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.variety a R₀ = span R₀ {f₀}) (hpb : pullback A.variety b R₀ = span R₀ {g₀})
    (hDc : (normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀))).comap (i.restrictScalars vk.integer) = C₁)
    {S : Set B.K} (hS : ∀ O : Subalgebra vk.integer B.K, IsLocalSubalgebra O → normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ O →
      pullback B.variety Ξ O = span O S) (hSD : S ⊆ normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)))
    {g : A.K} {e : ℤ} (ht : i g * μ ^ e ∈ S) :
    g ^ M * (g₀ / f₀) ^ (-e) ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  have hid := map_pow_mul_zpow_neg_eq i hμ0 M g (g₀ / f₀) e
  rw [← hu₀] at hid
  refine ⟨?_, ?_⟩
  · have : i (g ^ M * (g₀ / f₀) ^ (-e)) ∈ normalizedAdjoinUnit i C₁ u₀ := by
      rw [hid]
      exact Subalgebra.mul_mem _ (zpow_mem_of_inv_mem mem_normalizedAdjoinUnit inv_mem_normalizedAdjoinUnit _) (Subalgebra.pow_mem _ (hSD ht) _)
    have h2 : g ^ M * (g₀ / f₀) ^ (-e) ∈ (normalizedAdjoinUnit i C₁ u₀).comap (i.restrictScalars vk.integer) := this
    rw [hDc] at h2
    exact le_of_mem_spec hR₀C h2
  · rintro O ⟨hOv, hle, hμO, hspan⟩
    obtain ⟨hOl, hOn, -⟩ := hB.val hOv
    have huO : IsUnitIn O u₀ := (span_image_pullback_eq_iff_isUnitIn hle hf0 hg0 hμ0 hpa hpb).mp hspan
    have hDO : normalizedAdjoinUnit i C₁ u₀ ≤ O := by
      refine normalization_le hB hOn (Algebra.adjoin_le ?_)
      rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
      · exact hle (le_of_mem_spec hR₀C hz)
      · exact huO.1
      · exact huO.2.2
    have htO : i g * μ ^ e ∈ pullback B.variety Ξ O := by
      rw [hS O hOl hDO]
      exact subset_span ht
    show i (g ^ M * (g₀ / f₀) ^ (-e)) ∈ ((Submodule.span O (pullback B.variety Ξ O)) ^ M : Submodule O B.K)
    rw [hid]
    have hp : (i g * μ ^ e) ^ M ∈ (Submodule.span O (pullback B.variety Ξ O)) ^ M :=
      Submodule.pow_mem_pow _ (Submodule.subset_span htO) M
    have := Submodule.smul_mem _ (⟨u₀ ^ (-e), zpow_mem_of_inv_mem huO.1 huO.2.2 _⟩ : O) hp
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma div_mem_comap_of_mem_descentIdeal (hB : SpecLocalizationProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K}
    (hμ0 : μ ≠ 0) {R₀ C₁ : Subalgebra vk.integer A.K} {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : pullback A.variety a R₀ = span R₀ {f₀}) (hpb : pullback A.variety b R₀ = span R₀ {g₀})
    {S : Set B.K} (hS : ∀ O : Subalgebra vk.integer B.K, IsLocalSubalgebra O → normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ O →
      pullback B.variety Ξ O = span O S)
    {R' : Subalgebra vk.integer B.K} (hR'n : IsNormal R') (hDR : normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ R')
    (hR₀ : R₀ ≤ R'.comap (i.restrictScalars vk.integer)) (hμR : μ ∈ R') (huR : IsUnitIn R' (μ ^ M * i (g₀ / f₀)))
    {g : A.K} {e : ℤ} (hy0 : i g * μ ^ e ≠ 0) (hgen : span R' S = span R' {i g * μ ^ e})
    {h : A.K} (hh : h ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀) :
    h / (g ^ M * (g₀ / f₀) ^ (-e)) ∈ R'.comap (i.restrictScalars vk.integer) := by
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  set y := i g * μ ^ e with hy
  have hid := map_pow_mul_zpow_neg_eq i hμ0 M g (g₀ / f₀) e
  rw [← hu₀, ← hy] at hid
  show i (h / (g ^ M * (g₀ / f₀) ^ (-e))) ∈ R'
  rw [map_div₀, hid]
  apply hR'n
  rw [hB.normal_val]
  intro O hOv hRO
  obtain ⟨hOl, -, -⟩ := hB.val hOv
  have hle : R₀ ≤ O.comap (i.restrictScalars vk.integer) := fun x hx => hRO (hR₀ hx)
  have huO : IsUnitIn O u₀ := ⟨hRO huR.1, huR.2.1, hRO huR.2.2⟩
  have hW : O ∈ DescentIdeals.wallValuationRings A B i μ M a b R₀ :=
    ⟨hOv, hle, hRO hμR, (span_image_pullback_eq_iff_isUnitIn hle hf0 hg0 hμ0 hpa hpb).mpr huO⟩
  have hhO := hh.2 O hW
  have hpO : pullback B.variety Ξ O ⊆ span O {y} := by
    rw [hS O hOl (hDR.trans hRO)]
    refine span_subset_of_subset_span (fun x hx => ?_)
    have hx' : x ∈ span R' {y} := hgen ▸ subset_span hx
    exact span_subset_span_of_le hRO subset_span hx'
  have h1 : i h ∈ (Submodule.span O {y}) ^ M :=
    mem_span_pow_of_subset_span le_rfl (by rw [show span O {y} = span O {y} from rfl]; exact hpO) M _ hhO
  rw [span_singleton_pow] at h1
  obtain ⟨r, hr, hre⟩ := mem_span_singleton.mp (show i h ∈ span O {y ^ M} from h1)
  have hyM : y ^ M ≠ 0 := pow_ne_zero _ hy0
  have hu0 : u₀ ≠ 0 := huR.2.1
  have : i h / (u₀ ^ (-e) * y ^ M) = r * u₀ ^ e := by
    rw [hre, zpow_neg]
    field_simp
  rw [this]
  exact O.mul_mem hr (zpow_mem_of_inv_mem huO.1 huO.2.2 e)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
