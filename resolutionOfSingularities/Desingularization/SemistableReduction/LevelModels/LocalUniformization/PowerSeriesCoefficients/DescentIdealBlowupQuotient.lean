import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedBlowupComparison
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem quotientMemBlowupOfDescentIdeal_of_properties (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) (hGrad : GradedSubalgebraProperties vk) (hNF : NormalizationFinite vk)
    (hNI : NormalizationGradingInvariant vk) (hMu : ExistsGradingByPowers vk) (hGL : InvariantChartComapIsChart vk) (hWP : PullbackPrincipalOnWall vk) (hQU : QuotientOfWallLiesOverOpen vk) : DescentIdeals.QuotientMemBlowupOfDescentIdeal vk := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R' hR' R₀ hR₀ hdq
  have ht : Transcendental i.fieldRange μ := hc.indep.transcendental ()
  have hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤ := by
    have := hc.gen; rwa [Set.range_const] at this
  have hμ0 : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨G, hGpc, hGhom⟩ := hMu A B i μ N hc
  obtain ⟨hsQ, hUopen, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  obtain ⟨C₁, hC₁, hR₀C, hC₁U, f₀, g₀, hf0, hg0, hGa, hGb⟩ :=
    exists_affineChart_isGeneratedOn_pullback hB hI hV hN ha.1.1 hb.1.1 hsQ.1.1 hUopen hR₀
  have hpa := hGa.2 R₀ hR₀C
  have hpb := hGb.2 R₀ hR₀C
  have hc0 : g₀ / f₀ ≠ 0 := div_ne_zero hg0 hf0
  have hcinv := inv_div_mem_of_isGeneratedOn hB hC₁U hg0 hGa hGb
  set u₀ := μ ^ M * i (g₀ / f₀) with hu₀
  obtain ⟨hDch, hDG, -⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC₁ hc0 hcinv
  obtain ⟨hDcomap, -⟩ := comap_normalizedAdjoinUnit_eq_and_comap_mem_spec hB hNF hNI hGrad hGL ht hgen hM G hGpc hC₁ hc0 hcinv
  have hover := exists_dominates_of_mem_spec_normalizedAdjoinUnit hB hNF hNI hGrad hGL hI hc hM G hGpc hC₁ hC₁U hf0 hg0 hGa hGb
  obtain ⟨S, hSf, hSD, hSh, hS0, hSne, hS⟩ := exists_homogeneous_generators_pullback_of_dominates hB hI hGrad B.F.var B.F.G B.F.inv hΞ.1.1 hΞ.1.2.1 G
    (isHomogeneousSubalgebra_of_hasWeight hGrad B.F.G G hGpc hGhom)
    (fun L x hx => let ⟨e, he⟩ := hGhom L x hx; ⟨_, mem_component_of_hasWeight G hGpc e he⟩) hDch hDG hover
  obtain ⟨R₁, hR₁, hd₁, hR'l, -⟩ := exists_of_mem_normalizedBlowup hB hR'.1
  have hRql := isLocalSubalgebra_comap i hR'l
  obtain ⟨A', hA', hR'A', -⟩ := hV.pt (hN.var B.F.var hΞ.1.1).1 hR'.1
  obtain ⟨-, hR'n, -⟩ := hB.pt ⟨A', hA', hR'A'⟩
  have hRqn : IsNormal (R'.comap (i.restrictScalars vk.integer)) := isNormal_comap i hR'n
  have hμR : μ ∈ R' := by
    have hR₁' : R₁ ∈ B.F.X := hR₁
    rw [hc.X_eq] at hR₁'
    obtain ⟨R, -, -, hsp⟩ := hR₁'
    exact hd₁.1 (mem_of_mem_spec_normalization_adjoin hsp (Or.inl (Or.inr ⟨(), rfl⟩)))
  obtain ⟨Rb, hRb, hdRb, hR₀l, -⟩ := exists_of_mem_normalizedBlowup hB hR₀.1
  have hpq : ∀ (J : IdealSheaf vk A.K) (t : A.K), pullback A.variety J R₀ = span R₀ {t} →
      pullback A.variety J (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) {t} := by
    intro J t hJ
    rw [hI.pull_at A.F.var hRb hRql (dominates_trans hdq hdRb), ← span_span_of_le hdq.1,
      ← hI.pull_at A.F.var hRb hR₀l hdRb, hJ, span_span_of_le hdq.1]
  obtain ⟨f, g, hf, hg, -, -, hu, hqa, hqb⟩ := hWP A B i μ N M a b Ξ hc hM ha hb hΞ R' hR'
  have hUf : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) (f₀ / f) := isUnitIn_div_of_span_eq hf0 hf ((hpq a f₀ hpa).symm.trans hqa)
  have hUg : IsUnitIn (R'.comap (i.restrictScalars vk.integer)) (g₀ / g) := isUnitIn_div_of_span_eq hg0 hg ((hpq b g₀ hpb).symm.trans hqb)
  have huR : IsUnitIn R' u₀ := by
    have heq : u₀ = (μ ^ M * i g / i f) * i (g₀ / g) * (i (f₀ / f))⁻¹ := by
      have hf' : i f ≠ 0 := (map_ne_zero i).mpr hf
      have hg' : i g ≠ 0 := (map_ne_zero i).mpr hg
      have hf0' : i f₀ ≠ 0 := (map_ne_zero i).mpr hf0
      rw [hu₀]; simp only [map_div₀]; field_simp
    rw [heq]
    exact isUnitIn_mul (isUnitIn_mul hu ((isUnitIn_comap_iff i).mp hUg)) (isUnitIn_inv ((isUnitIn_comap_iff i).mp hUf))
  have hDR : normalizedAdjoinUnit i C₁ u₀ ≤ R' := normalization_le hB hR'n (Algebra.adjoin_le (by
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    exacts [hdq.1 (le_of_mem_spec hR₀C hz), huR.1, huR.2.2]))
  have hSR : pullback B.variety Ξ R' = span R' S := hS R' hR'l hDR
  obtain ⟨gP, hgP⟩ := (hN.var B.F.var hΞ.1.1).2.2.1 R' hR'.1
  have hgP0 : gP ≠ 0 := by
    rintro rfl
    obtain ⟨t₀, ht₀⟩ := hSne
    have : t₀ ∈ span R' {(0 : B.K)} := by rw [← hgP, hSR]; exact subset_span ht₀
    obtain ⟨r, -, hr⟩ := mem_span_singleton.mp this
    exact hS0 t₀ ht₀ (by rw [hr, mul_zero])
  obtain ⟨y, hyS, hy0, hgenY⟩ := hB.gen_of_princ hR'l hgP0 (hSR.symm.trans hgP)
  obtain ⟨l, hl⟩ := hSh y hyS
  have hwy : HasWeight i μ (l 0) y := by rw [← SetLike.mem_coe, hGpc] at hl; exact hl
  obtain ⟨gy, rfl⟩ := hwy
  set e := l 0 with he
  set s := gy ^ M * (g₀ / f₀) ^ (-e) with hs
  have hgy0 : gy ≠ 0 := by rintro rfl; exact hy0 (by rw [map_zero, zero_mul])
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero _ hgy0) (zpow_ne_zero _ hc0)
  have hsr : s ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := pow_mul_zpow_neg_mem_descentIdeal hB hμ0 hR₀C hf0 hg0 hpa hpb hDcomap hS hSD hyS
  have hq : ∀ h ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀, h / s ∈ R'.comap (i.restrictScalars vk.integer) := fun h hh =>
    div_mem_comap_of_mem_descentIdeal hB hμ0 hf0 hg0 hpa hpb hS hR'n hDR hdq.1 hμR huR hy0 hgenY hh
  have hw : ∀ t : S, ∃ ge : A.K × ℤ, (t : B.K) = i ge.1 * μ ^ ge.2 := by
    intro t
    obtain ⟨l', hl'⟩ := hSh t t.2
    rw [← SetLike.mem_coe, hGpc] at hl'
    obtain ⟨g', hg'⟩ := hl'
    exact ⟨(g', l' 0), hg'⟩
  choose ge hge using hw
  set T : Set A.K := Set.range (fun t : S => (ge t).1 ^ M * (g₀ / f₀) ^ (-(ge t).2)) with hT
  have hTf : T.Finite := by
    haveI := hSf.to_subtype
    exact Set.finite_range _
  have hTr : T ⊆ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
    rintro _ ⟨t, rfl⟩
    have ht : i (ge t).1 * μ ^ (ge t).2 ∈ S := by rw [← hge t]; exact t.2
    exact pow_mul_zpow_neg_mem_descentIdeal hB hμ0 hR₀C hf0 hg0 hpa hpb hDcomap hS hSD ht
  have hC : GlobalPrincipalization.IsAffineChart (normalizedBlowupChart C₁ T s) := (hN.blc_chart hC₁ hTf).1
  have hC₁C : C₁ ≤ normalizedBlowupChart C₁ T s := fun x hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
  have hcinvC := hC₁C hcinv
  have hCRq : normalizedBlowupChart C₁ T s ≤ R'.comap (i.restrictScalars vk.integer) := by
    refine normalization_le hB hRqn (Algebra.adjoin_le (Set.union_subset (fun x hx => hdq.1 (le_of_mem_spec hR₀C hx)) ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact hq x (hTr hx)
  obtain ⟨hEch, -, -⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC hc0 hcinvC
  obtain ⟨-, hEsp⟩ := comap_normalizedAdjoinUnit_eq_and_comap_mem_spec hB hNF hNI hGrad hGL ht hgen hM G hGpc hC hc0 hcinvC
  have hER : normalizedAdjoinUnit i (normalizedBlowupChart C₁ T s) u₀ ≤ R' := normalization_le hB hR'n (Algebra.adjoin_le (by
    rintro x (⟨z, hz, rfl⟩ | rfl | rfl)
    exacts [hCRq hz, huR.1, huR.2.2]))
  obtain ⟨L, ⟨hLE, hdL⟩, -⟩ := hB.centre hR'l hER
  obtain ⟨hLl, hLn, -⟩ := hB.pt ⟨_, hEch, hLE⟩
  have hEL := le_of_mem_spec hLE
  have hDE : normalizedAdjoinUnit i C₁ u₀ ≤ normalizedAdjoinUnit i (normalizedBlowupChart C₁ T s) u₀ :=
    normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hC₁C)))
  have hR₀L : ∀ x ∈ R₀, i x ∈ L := by
    intro x hx
    obtain ⟨a', ha', b', hb', hU, rfl⟩ := (hB.spec_iff.mp hR₀C).2.2 x hx
    have hUR : IsUnitIn R' (i b') := (isUnitIn_comap_iff i).mp ⟨hdq.1 hU.1, hU.2.1, hdq.1 hU.2.2⟩
    have hUL := isUnitIn_of_dominates hdL (hEL (apply_mem_normalizedAdjoinUnit (hC₁C hb'))) hUR
    rw [map_div₀, div_eq_mul_inv]
    exact L.mul_mem (hEL (apply_mem_normalizedAdjoinUnit (hC₁C ha'))) hUL.2.2
  have hμL : μ ∈ L := hEL (mem_normalizedAdjoinUnit_of_pow_mul hB hM hc0 hcinvC)
  have huL : u₀⁻¹ ∈ L := hEL inv_mem_normalizedAdjoinUnit
  have huL' : u₀ ∈ L := hEL mem_normalizedAdjoinUnit
  have hSL : ∀ t ∈ S, t / (i gy * μ ^ e) ∈ L := by
    intro t htS
    have hgt := hge ⟨t, htS⟩
    set gt := (ge ⟨t, htS⟩).1
    set et := (ge ⟨t, htS⟩).2
    have hsT : gt ^ M * (g₀ / f₀) ^ (-et) ∈ T := ⟨⟨t, htS⟩, rfl⟩
    have hsC : (gt ^ M * (g₀ / f₀) ^ (-et)) / s ∈ normalizedBlowupChart C₁ T s :=
      le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨_, hsT, rfl⟩))
    have hid1 := map_pow_mul_zpow_neg_eq i hμ0 M gt (g₀ / f₀) et
    have hid2 := map_pow_mul_zpow_neg_eq i hμ0 M gy (g₀ / f₀) e
    rw [← hu₀, ← hgt] at hid1
    rw [← hu₀] at hid2
    have hu0 : u₀ ≠ 0 := huR.2.1
    have hpow : (t / (i gy * μ ^ e)) ^ M = i ((gt ^ M * (g₀ / f₀) ^ (-et)) / s) * (u₀ ^ et * u₀ ^ (-e)) := by
      rw [map_div₀, hid1, hs, hid2, zpow_neg, zpow_neg, div_pow]
      field_simp
    apply mem_of_pow_mem hLn hM
    rw [hpow]
    exact L.mul_mem (hEL (apply_mem_normalizedAdjoinUnit hsC)) (L.mul_mem (zpow_mem_of_inv_mem huL' huL _) (zpow_mem_of_inv_mem huL' huL _))
  have hR'L : R' ≤ L := le_of_dominates_of_mem_normalizedBlowup hB hI hV hN hc hM hΞ.1.1 hR₀ hf0 hg0 hpa hpb hR'.1 hdq hDR hS hyS hy0 hgenY
    hLn hLl hdL (hDE.trans hEL) hR₀L hμL huL hSL
  have hR'E : R' ∈ spec (normalizedAdjoinUnit i (normalizedBlowupChart C₁ T s) u₀) := by
    rw [le_antisymm hR'L hdL.1]; exact hLE
  have hRqC : R'.comap (i.restrictScalars vk.integer) ∈ spec (normalizedBlowupChart C₁ T s) := hEsp R' hR'E
  refine ⟨s, hsr, hs0, hB.mid hRqC ?_ ?_⟩
  · exact normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union (fun x hx => le_of_mem_spec hR₀C hx)
      (Set.image_mono hTr)))
  · refine normalization_le hB hRqn (Algebra.adjoin_le (Set.union_subset hdq.1 ?_))
    rintro _ ⟨h, hh, rfl⟩
    exact hq h hh
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
