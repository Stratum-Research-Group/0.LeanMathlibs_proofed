import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroIdealMembership
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.SpanInMapUnits
namespace Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.pow_mul_zpow_mem_weightZeroIdeal (hB : SubalgebraSpectrumProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hμ0 : μ ≠ 0) {R₀ C₁ : Subalgebra k A.K} (hR₀C : R₀ ∈ Desingularization.LogRegularModels.spec C₁) {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f₀}) (hpb : Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g₀})
    (hDc : (normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀))).comap i = C₁)
    {S : Set B.K} (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ O →
      Desingularization.LogRegularModels.pullback B.space Ξ O = Desingularization.LogRegularModels.spanIn O S) (hSD : S ⊆ normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)))
    {g : A.K} {e : ℤ} (ht : i g * μ ^ e ∈ S) :
    g ^ M * (g₀ / f₀) ^ (-e) ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R₀ := by
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  have hid := map_pow_mul_zpow_eq i hμ0 M g (g₀ / f₀) e
  rw [← hu₀] at hid
  refine ⟨?_, ?_⟩
  · have : i (g ^ M * (g₀ / f₀) ^ (-e)) ∈ normalizedAdjoinUnit i C₁ u₀ := by
      rw [hid]
      exact Subalgebra.mul_mem _ (zpow_mem_of_inv_mem mem_normalizedAdjoinUnit inv_mem_normalizedAdjoinUnit _) (Subalgebra.pow_mem _ (hSD ht) _)
    have h2 : g ^ M * (g₀ / f₀) ^ (-e) ∈ (normalizedAdjoinUnit i C₁ u₀).comap i := this
    rw [hDc] at h2
    exact le_of_mem_spec hR₀C h2
  · rintro O ⟨hOv, hle, hμO, hspan⟩
    obtain ⟨hOl, hOn, -⟩ := hB.val hOv
    have huO : Desingularization.LogRegularModels.IsUnitIn O u₀ := (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.spanIn_map_eq_iff_isUnit hle hf0 hg0 hμ0 hpa hpb).mp hspan
    have hDO : normalizedAdjoinUnit i C₁ u₀ ≤ O := by
      refine normalize_le_of_isNormal hB hOn (Algebra.adjoin_le ?_)
      rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
      · exact hle (le_of_mem_spec hR₀C hz)
      · exact huO.1
      · exact huO.2.2
    have htO : i g * μ ^ e ∈ Desingularization.LogRegularModels.pullback B.space Ξ O := by
      rw [hS O hOl hDO]
      exact subset_spanIn ht
    show i (g ^ M * (g₀ / f₀) ^ (-e)) ∈ ((Submodule.span O (Desingularization.LogRegularModels.pullback B.space Ξ O)) ^ M : Submodule O B.K)
    rw [hid]
    have hp : (i g * μ ^ e) ^ M ∈ (Submodule.span O (Desingularization.LogRegularModels.pullback B.space Ξ O)) ^ M :=
      Submodule.pow_mem_pow _ (Submodule.subset_span htO) M
    have := Submodule.smul_mem _ (⟨u₀ ^ (-e), zpow_mem_of_inv_mem huO.1 huO.2.2 _⟩ : O) hp
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.div_mem_comap_of_mem_weightZeroIdeal (hB : SubalgebraSpectrumProperties k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {M : ℕ} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K}
    (hμ0 : μ ≠ 0) {R₀ C₁ : Subalgebra k A.K} {f₀ g₀ : A.K} (hf0 : f₀ ≠ 0) (hg0 : g₀ ≠ 0)
    (hpa : Desingularization.LogRegularModels.pullback A.space a R₀ = Desingularization.LogRegularModels.spanIn R₀ {f₀}) (hpb : Desingularization.LogRegularModels.pullback A.space b R₀ = Desingularization.LogRegularModels.spanIn R₀ {g₀})
    {S : Set B.K} (hS : ∀ O : Subalgebra k B.K, IsLocalSubalgebra O → normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ O →
      Desingularization.LogRegularModels.pullback B.space Ξ O = Desingularization.LogRegularModels.spanIn O S)
    {R' : Subalgebra k B.K} (hR'n : IsNormal R') (hDR : normalizedAdjoinUnit i C₁ (μ ^ M * i (g₀ / f₀)) ≤ R')
    (hR₀ : R₀ ≤ R'.comap i) (hμR : μ ∈ R') (huR : Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * i (g₀ / f₀)))
    {g : A.K} {e : ℤ} (hy0 : i g * μ ^ e ≠ 0) (hgen : Desingularization.LogRegularModels.spanIn R' S = Desingularization.LogRegularModels.spanIn R' {i g * μ ^ e})
    {h : A.K} (hh : h ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.weightZeroIdeal A B i μ M a b Ξ R₀) :
    h / (g ^ M * (g₀ / f₀) ^ (-e)) ∈ R'.comap i := by
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  set y := i g * μ ^ e with hy
  have hid := map_pow_mul_zpow_eq i hμ0 M g (g₀ / f₀) e
  rw [← hu₀, ← hy] at hid
  show i (h / (g ^ M * (g₀ / f₀) ^ (-e))) ∈ R'
  rw [map_div₀, hid]
  apply hR'n
  rw [hB.normal_val]
  intro O hOv hRO
  obtain ⟨hOl, -, -⟩ := hB.val hOv
  have hle : R₀ ≤ O.comap i := fun x hx => hRO (hR₀ hx)
  have huO : Desingularization.LogRegularModels.IsUnitIn O u₀ := ⟨hRO huR.1, huR.2.1, hRO huR.2.2⟩
  have hW : O ∈ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.WallValuations.wallValuations A B i μ M a b R₀ :=
    ⟨hOv, hle, hRO hμR, (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.NormalizedAdjoinUnit.spanIn_map_eq_iff_isUnit hle hf0 hg0 hμ0 hpa hpb).mpr huO⟩
  have hhO := hh.2 O hW
  have hpO : Desingularization.LogRegularModels.pullback B.space Ξ O ⊆ Desingularization.LogRegularModels.spanIn O {y} := by
    rw [hS O hOl (hDR.trans hRO)]
    refine spanIn_subset_of_subset_spanIn (fun x hx => ?_)
    have hx' : x ∈ Desingularization.LogRegularModels.spanIn R' {y} := hgen ▸ subset_spanIn hx
    exact spanIn_subset_spanIn_of_le hRO subset_spanIn hx'
  have h1 : i h ∈ (Submodule.span O {y}) ^ M :=
    mem_span_pow_of_subset_spanIn le_rfl (by rw [show Desingularization.LogRegularModels.spanIn O {y} = Desingularization.LogRegularModels.spanIn O {y} from rfl]; exact hpO) M _ hhO
  rw [span_singleton_pow] at h1
  obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.mp (show i h ∈ Desingularization.LogRegularModels.spanIn O {y ^ M} from h1)
  have hyM : y ^ M ≠ 0 := pow_ne_zero _ hy0
  have hu0 : u₀ ≠ 0 := huR.2.1
  have : i h / (u₀ ^ (-e) * y ^ M) = r * u₀ ^ e := by
    rw [hre, zpow_neg]
    field_simp
  rw [this]
  exact O.mul_mem hr (zpow_mem_of_inv_mem huO.1 huO.2.2 e)
end
end Desingularization.SemistableReduction.BallFamilies.NormalizedAdjoinUnit
