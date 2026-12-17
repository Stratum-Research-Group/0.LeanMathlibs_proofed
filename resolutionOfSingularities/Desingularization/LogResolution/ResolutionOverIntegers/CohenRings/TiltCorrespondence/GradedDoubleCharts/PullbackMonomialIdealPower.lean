import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyMonomialBoundaryIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.BoundaryTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PullbackMonomialIdeal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocallyMonomialBoundaryIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SurjectiveOverWithBoundaryPullback Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
universe u
variable {p : ℕ} [Fact p.Prime]

theorem pullbackMonomialIdealIsPower (Λ : Type u) [CommRing Λ] {m : ℕ} (t : Fin m → Λ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PullbackMonomialIdealIsPower (p := p) Λ t := by
  intro K K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA ι X₃ hTow hιeq hX₃ Tm r₀ hr₀ hTm
  obtain ⟨-, ⟨-, -, hon1, -, -, hπ1, -⟩, ⟨hch, hX2, hon2, -, -, hπ2, hα, hπX, hprime, hdist, -⟩,
    ⟨hch3, hX3, hon3, -, -, hπ3, -⟩⟩ := hTow
  have hO2 := isSurjectiveOverWithBoundaryPullback_comp (isSurjectiveOverWithBoundaryPullback_comp (isSurjectiveOverWithBoundaryPullback_id F) hon1 hπ1) hon2 hπ2
  have hO3 : IsSurjectiveOverWithBoundaryPullback ι F F₃ := by
    have e : ι = (IsScalarTower.toAlgHom Λ K₂ K₃).comp ((IsScalarTower.toAlgHom Λ K₁ K₂).comp
        ((IsScalarTower.toAlgHom Λ K K₁).comp (AlgHom.id Λ K))) := AlgHom.ext fun x => hιeq x
    rw [e]; exact isSurjectiveOverWithBoundaryPullback_comp hO2 hon3 hπ3
  set ι₂ : K →ₐ[Λ] K₂ := (IsScalarTower.toAlgHom Λ K₁ K₂).comp ((IsScalarTower.toAlgHom Λ K K₁).comp (AlgHom.id Λ K))
    with hι₂
  have hXne : ∀ {R₂ : Subalgebra Λ K₂}, R₂ ∈ F₂.X → ∏ j, (X j : K₂) ^ α j ≠ 0 := by
    intro R₂ hR₂ h0
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_pullback_boundaryIdeal F₂ hR₂
    rw [hπX R₂ hR₂, h0] at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
    exact hf0 (by rw [← ha, smul_zero])
  have hdvd : ∀ i, r₀ ∣ α i := by
    intro i
    have hp := hprime i
    set P₂ : Ideal AA₀ := Ideal.span {X i} with hP₂
    set R₂ : Subalgebra Λ K₂ := localizationAt AA₀ P₂ with hR₂d
    have hR₂ : R₂ ∈ F₂.X := by rw [hX2]; exact ⟨P₂, hp, rfl⟩
    have hne := hXne hR₂
    have hX0 : ∀ j, X j ≠ 0 := fun j h0 => hne (Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [h0, ZeroMemClass.coe_zero, zero_pow (Nat.one_le_iff_ne_zero.1 (hα j))]))
    have hXi0 : (X i : K₂) ≠ 0 := fun h => hX0 i (Subtype.ext h)
    obtain ⟨R₀, hR₀, hd⟩ := hO2.1 R₂ hR₂
    obtain ⟨t, -, hπt⟩ := hTm R₀ hR₀
    have e1 : pullback F₂.X F₂.π R₂ = spanIn R₂ {ι₂ (t ^ r₀)} := by
      rw [hO2.2.2 R₂ hR₂ R₀ hR₀ hd, hπt, spanIn_image_spanIn ι₂ (fun x hx => hd.1 hx), Set.image_singleton]
    obtain ⟨w, hw, hsw⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hne (e1.symm.trans (hπX R₂ hR₂))
    have hXj : ∀ j, j ≠ i → X j ∉ P₂ := by
      intro j hji hjm
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hjm
      have hm : c * X i ∈ Ideal.span {X j} := hc ▸ Ideal.mem_span_singleton_self _
      rcases (hprime j).mem_or_mem hm with h | h
      · obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 h
        have h1 : c' * X i = 1 := by
          refine mul_left_cancel₀ (hX0 j) ?_
          calc X j * (c' * X i) = (c' * X j) * X i := by ring
            _ = X j := by rw [hc', hc]
            _ = X j * 1 := (mul_one _).symm
        exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self _)
          (IsUnit.of_mul_eq_one_right _ h1))
      · exact hji (hdist j i (le_antisymm (Ideal.span_le.2 (by simpa using hjm))
          (Ideal.span_le.2 (by simpa using h))))
    have hU : IsUnitIn R₂ (∏ j ∈ Finset.univ.erase i, (X j : K₂) ^ α j) :=
      isUnitIn_prod _ _ fun j hj => isUnitIn_pow (isUnitIn_localizationAt_of_not_mem (hXj j (Finset.ne_of_mem_erase hj))) _
    have hs : (ι₂ t) ^ r₀ = (w * ∏ j ∈ Finset.univ.erase i, (X j : K₂) ^ α j) * (X i : K₂) ^ α i := by
      rw [← map_pow, hsw, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]; ring
    refine dvd_of_pow_eq_unit_mul_pow (R := R₂) (fun x hx => mem_localizationAt_of_isIntegral hp hch.2.2 x hx)
      (Algebra.subset_adjoin (Or.inl (X i).2)) hXi0 (fun h => not_isUnitIn_localizationAt_of_mem hp (Ideal.mem_span_singleton_self (X i))
        ⟨Algebra.subset_adjoin (Or.inl (X i).2), hXi0, h⟩) ?_ (isUnitIn_mul hw hU) hr₀ hs
    intro y hy hyn
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hy
    by_cases ha : a ∈ P₂
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha
      refine ⟨(c : K₂) / b, ?_, ?_⟩
      · rw [div_eq_mul_inv]
        exact R₂.mul_mem (Algebra.subset_adjoin (Or.inl c.2)) (isUnitIn_localizationAt_of_not_mem hb).2.2
      · rw [← hc, MulMemClass.coe_mul]; ring
    · exact absurd (by rw [div_eq_mul_inv]; exact isUnitIn_mul (isUnitIn_localizationAt_of_not_mem ha) (isUnitIn_inv (isUnitIn_localizationAt_of_not_mem hb))) hyn
  refine ⟨fun i => α i / r₀, fun i => (Nat.mul_div_cancel' (hdvd i)).symm, ?_⟩
  intro R' hR' R₀ hR₀ h1 h2 t ht
  have hd : Dominates (R'.comap ι) R₀ := (dominates_comap_iff ι).2 ⟨h1, h2⟩
  obtain ⟨t', ht', hπt'⟩ := hTm R₀ hR₀
  have hπt : pullback F.X F.π R₀ = spanIn R₀ {t ^ r₀} := by
    rw [hπt', spanIn_pow_eq_of_spanIn_eq (ht.symm.trans ht') r₀]
  have e1 : pullback F₃.X F₃.π R' = spanIn R' {ι (t ^ r₀)} := by
    rw [hO3.2.2 R' hR' R₀ hR₀ hd, hπt, spanIn_image_spanIn ι (fun x hx => h1 x hx), Set.image_singleton]
  have e2 : pullback F₃.X F₃.π R' = spanIn R' {∏ i, X₃ i ^ α i} := by
    rw [pullback_eq_spanIn_of_pullToExtension_principal hon3 hπ3 hπX R' hR', map_prod]
    simp only [map_pow, hX₃]
  have hne3 : ∏ i, X₃ i ^ α i ≠ 0 := by
    intro h0
    obtain ⟨f, hf, hf0⟩ := exists_ne_zero_mem_pullback_boundaryIdeal F₃ hR'
    rw [e2, h0] at hf
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hf
    exact hf0 (by rw [← ha, smul_zero])
  obtain ⟨v, hv, hvt⟩ := exists_isUnitIn_eq_mul_of_spanIn_eq hne3 (e1.symm.trans e2)
  set P := ∏ i, X₃ i ^ (α i / r₀) with hP
  have hPα : ∏ i, X₃ i ^ α i = P ^ r₀ := by
    rw [hP, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hdvd i)]
  have hP0 : P ≠ 0 := fun h => hne3 (by rw [hPα, h, zero_pow hr₀.ne'])
  have hzr : (ι t / P) ^ r₀ = v := by
    rw [div_pow, ← map_pow, hvt, hPα, mul_div_assoc, div_self (pow_ne_zero _ hP0), mul_one]
  refine ⟨ι t / P, isUnitIn_of_pow (isIntegrallyClosed_of_mem_spec hch3 (hX3 ▸ hR')) hr₀ (by rw [hzr]; exact hv), ?_⟩
  rw [div_mul_cancel₀ _ hP0]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.PullbackMonomialIdeal
