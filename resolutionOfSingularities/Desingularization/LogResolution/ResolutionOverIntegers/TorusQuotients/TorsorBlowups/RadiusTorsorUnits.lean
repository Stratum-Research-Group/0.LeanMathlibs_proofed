import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeBoundarySpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {U W : PointSpace k K} {m : RationalPowerRatio F} {μ : K'} {Fp : EquivariantBoundaryVariety k K' (j + 1)}

theorem isUnitIn_algebraMap_of_le_comapBase {R₀ : Subalgebra k K} {R' : Subalgebra k K'} (hle : R₀ ≤ comapBase (K := K) R') {f : K}
    (hf : IsUnitIn R₀ f) : IsUnitIn R' (algebraMap K K' f) :=
  ⟨hle hf.1, (map_ne_zero _).2 hf.2.1, by rw [← map_inv₀]; exact hle hf.2.2⟩

theorem exists_dominated_mem_radiusTorsor_of_isUnitIn (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hgr : GradingProperties k)
    (hUvar : IsNormalVariety U) (hUX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X) (hgen : NumeratorDenominatorIdeals.HasMonomialGeneratorsNumDen F U m)
    (hm0 : IsCoherentIdeal U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m))
    (hH : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorHypotheses F W (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (pullback U (NumeratorDenominatorIdeals.numPowIdeal F m)) (pullback U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (m.num.D * m.den.D))
    (hT : IsRadiusTorsorFrame F (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (pullback U (NumeratorDenominatorIdeals.numPowIdeal F m)) (pullback U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) (m.num.D * m.den.D) μ Fp)
    {R' : Subalgebra k K'} (hl : IsLocalSubalgebra R') (hnR : IsNormal R') (hμR : μ ∈ R') {Ru : Subalgebra k K} (hRu : Ru ∈ U)
    (hdu : Dominates (comapBase (K := K) R') Ru) {a b : K'}
    (ha : pullToExtension F.X (idealPow m.num.J m.den.D) R' = spanIn R' {a})
    (hbb : pullToExtension F.X (idealPow m.den.J m.num.D) R' = spanIn R' {b})
    (hu : IsUnitIn R' (μ ^ (m.num.D * m.den.D) * b / a)) :
    ∃ Rt ∈ Fp.X, Dominates R' Rt := by
  have hμ0 := coord_ne_zero hT
  have ha0 : a ≠ 0 := by intro h; apply hu.2.1; rw [h, div_zero]
  have hb0 : b ≠ 0 := by intro h; apply hu.2.1; rw [h, mul_zero, zero_div]
  have hdl : IsLocalSubalgebra (comapBase (K := K) R') := CubeExtension.isLocalSubalgebra_comapBase hl
  have hdn : IsNormal (comapBase (K := K) R') := RadiusTorsorBlowup.isNormal_comapBase hnR
  obtain ⟨Rx, hRx, hdx⟩ := hUX Ru hRu
  have hdx' : Dominates (comapBase (K := K) R') Rx := dominates_trans hdu hdx
  have hlRu : IsLocalSubalgebra Ru := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hUvar hRu).1
  have hvia : ∀ J : IdealSheaf k K, pullToExtension F.X J R' = spanIn R' (algebraMap K K' '' pullback F.X J Ru) := by
    intro J
    have hset : {f | ∃ R ∈ F.X, Dominates (comapBase (K := K) R') R ∧ f ∈ J R} = J Rx := by
      ext f; constructor
      · rintro ⟨R, hR, hd, hf⟩; rwa [hv.dom_eq F.var hR hRx hdl hd hdx'] at hf
      · intro hf; exact ⟨Rx, hRx, hdx', hf⟩
    unfold pullToExtension; rw [hset, hI.pull_at F.var hRx hlRu hdx, spanIn_image_spanIn_eq_spanIn_image hdu.1]
  obtain ⟨⟨n, -, hn⟩, d, -, hd⟩ := hgen Ru hRu
  have hna : spanIn R' {algebraMap K K' n} = spanIn R' {a} := by
    rw [← ha, hvia, hn, spanIn_image_spanIn_eq_spanIn_image hdu.1, Set.image_singleton]
  have hdb : spanIn R' {algebraMap K K' d} = spanIn R' {b} := by
    rw [← hbb, hvia, hd, spanIn_image_spanIn_eq_spanIn_image hdu.1, Set.image_singleton]
  obtain ⟨e₁, he₁, hn1⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq ha0 hna.symm
  obtain ⟨e₂, he₂, hd1⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hb0 hdb.symm
  have he₁0 := he₁.2.1
  have he₂0 := he₂.2.1
  have hd0 : d ≠ 0 := by
    intro h; rw [h, map_zero] at hd1; exact mul_ne_zero he₂0 hb0 hd1.symm
  have hn0 : n ≠ 0 := by
    intro h; rw [h, map_zero] at hn1; exact mul_ne_zero he₁0 ha0 hn1.symm
  have hab : a / b ∈ R' := by
    have e : a / b = μ ^ (m.num.D * m.den.D) * (μ ^ (m.num.D * m.den.D) * b / a)⁻¹ := by
      field_simp
    rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hμR _) hu.2.2
  have hnd : n / d ∈ comapBase (K := K) R' := by
    show algebraMap K K' (n / d) ∈ R'
    have e : algebraMap K K' (n / d) = e₁ * e₂⁻¹ * (a / b) := by
      rw [map_div₀, hn1, hd1]; field_simp
    rw [e]; exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ he₁.1 he₂.2.2) hab
  have hm0R : spanIn (comapBase (K := K) R') (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m Ru) = spanIn (comapBase (K := K) R') {d} := by
    show spanIn _ (spanIn Ru (NumeratorDenominatorIdeals.numPowIdeal F m Ru ∪ NumeratorDenominatorIdeals.denPowIdeal F m Ru)) = _
    rw [spanIn_spanIn_of_le hdu.1]
    show spanIn _ (pullback F.X (idealPow m.num.J m.den.D) Ru ∪ pullback F.X (idealPow m.den.J m.num.D) Ru) = _
    rw [hn, hd]
    apply Set.Subset.antisymm
    · refine spanIn_subset_of_subset_spanIn (Set.union_subset ?_ (spanIn_mono_subalgebra hdu.1 _))
      refine (spanIn_mono_subalgebra hdu.1 _).trans (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 ?_))
      exact mem_spanIn_singleton.2 ⟨⟨n / d, hnd⟩, div_mul_cancel₀ n hd0⟩
    · exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 (subset_spanIn (Or.inr (subset_spanIn rfl))))
  obtain ⟨R₀, hR₀, hd₀⟩ := hN.up hUvar hm0 hRu hdl hdn hdu ⟨d, hm0R⟩
  obtain ⟨A, m₁, m₂, hD, hR₀A⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties hb hgr K j F W _ _ _ _ hH R₀ hR₀
  have hR₀l : IsLocalSubalgebra R₀ := (hb.spec_iff.1 hR₀A).1
  obtain ⟨Ru', hRu', hdu'⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup U (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m)) U) R₀ hR₀
  have e : Ru' = Ru := hv.dom_eq hUvar hRu' hRu hdl (dominates_trans hd₀ hdu') hdu
  subst e
  obtain ⟨hN1, hD2⟩ := hD.2.2.2.2.2.2.2 R₀ hR₀A
  rw [hI.pull_at hUvar hRu' hR₀l hdu'] at hN1 hD2
  have hN1' : spanIn R₀ {n} = spanIn R₀ {m₁} := by
    rw [← hN1]; show _ = spanIn R₀ (pullback F.X (idealPow m.num.J m.den.D) Ru'); rw [hn, spanIn_spanIn_of_le hdu'.1]
  obtain ⟨f₁, hf₁, hm1⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hn0 hN1'
  have hF₁ := isUnitIn_algebraMap_of_le_comapBase hd₀.1 hf₁
  have hF₁0 := hF₁.2.1
  have hm₁ : algebraMap K K' m₁ = algebraMap K K' f₁ * e₁ * a := by rw [hm1, map_mul, hn1, mul_assoc]
  have hnb : algebraMap K K' n ∈ spanIn R' {b} :=
    mem_spanIn_singleton.2 ⟨⟨e₁ * (a / b), Subalgebra.mul_mem _ he₁.1 hab⟩, by rw [hn1]; field_simp⟩
  have hdb' : algebraMap K K' d ∈ spanIn R' {b} := mem_spanIn_singleton.2 ⟨⟨e₂, he₂.1⟩, hd1.symm⟩
  have hm2b : algebraMap K K' m₂ ∈ spanIn R' {b} := by
    have h1 : m₂ ∈ spanIn R₀ (NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m Ru') := by rw [hD2]; exact subset_spanIn rfl
    have h2 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hd₀.1 h1
    have h3 : spanIn R' (algebraMap K K' '' NumeratorDenominatorIdeals.numPowAddDenPowIdeal F m Ru') = spanIn R' (algebraMap K K' ''
        (pullback F.X (idealPow m.num.J m.den.D) Ru' ∪ pullback F.X (idealPow m.den.J m.num.D) Ru')) := spanIn_image_spanIn_eq_spanIn_image hdu.1 _
    rw [h3, hn, hd] at h2
    refine spanIn_subset_of_subset_spanIn ?_ h2
    rintro _ ⟨x, hx | hx, rfl⟩
    · have h4 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hdu.1 hx
      rw [Set.image_singleton] at h4
      exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 hnb) h4
    · have h4 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hdu.1 hx
      rw [Set.image_singleton] at h4
      exact spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 hdb') h4
  have hdm : d ∈ spanIn R₀ {m₂} := by
    rw [← hD2]
    refine subset_spanIn ?_
    show d ∈ spanIn Ru' (NumeratorDenominatorIdeals.numPowIdeal F m Ru' ∪ NumeratorDenominatorIdeals.denPowIdeal F m Ru')
    exact subset_spanIn (Or.inr (show d ∈ pullback F.X (idealPow m.den.J m.num.D) Ru' by rw [hd]; exact subset_spanIn rfl))
  have h4 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hd₀.1 hdm
  rw [Set.image_singleton] at h4
  obtain ⟨c, hc⟩ := mem_spanIn_singleton.1 h4
  have hbm : b ∈ spanIn R' {algebraMap K K' m₂} :=
    mem_spanIn_singleton.2 ⟨⟨e₂⁻¹ * c, Subalgebra.mul_mem _ he₂.2.2 c.2⟩, by
      show e₂⁻¹ * (c : K') * algebraMap K K' m₂ = b
      rw [mul_assoc, hc, hd1]; field_simp⟩
  have hm₂span : spanIn R' {b} = spanIn R' {algebraMap K K' m₂} :=
    Set.Subset.antisymm (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 hbm)) (spanIn_subset_of_subset_spanIn (Set.singleton_subset_iff.2 hm2b))
  obtain ⟨g₂, hg₂, hm₂⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hb0 hm₂span
  have hU : IsUnitIn R' (radiusTorsorUnit m₁ m₂ (m.num.D * m.den.D) μ) := by
    have e : radiusTorsorUnit m₁ m₂ (m.num.D * m.den.D) μ =
        g₂ * ((algebraMap K K' f₁)⁻¹ * (e₁⁻¹ * (μ ^ (m.num.D * m.den.D) * b / a))) := by
      unfold radiusTorsorUnit; rw [map_div₀, hm₁, hm₂]; field_simp
    rw [e]
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_mul hg₂ (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_inv hF₁)
      (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_mul (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.isUnitIn_inv he₁) hu))
  have hle : radiusTorsorChart A m₁ m₂ (m.num.D * m.den.D) μ ≤ R' := by
    refine RadiusTorsor.normalization_le_of_le (Algebra.adjoin_le (Set.union_subset ?_ ?_)) hnR
    · exact fun x hx => (ToricExtensionNormalizedBlowup.mapToExtensionField_le_iff.2 ((RadiusTorsor.le_of_mem_spec hR₀A).trans hd₀.1)) hx
    · rintro x (rfl | rfl)
      · exact hU.1
      · exact hU.2.2
  obtain ⟨Rt, ⟨hRt, hdt⟩, -⟩ := hb.centre hl hle
  exact ⟨Rt, by rw [hT.2.2.1]; exact ⟨A, m₁, m₂, hD, hRt⟩, hdt⟩

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
