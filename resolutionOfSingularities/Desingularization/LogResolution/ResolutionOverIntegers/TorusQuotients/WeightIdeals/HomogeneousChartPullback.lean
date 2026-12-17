import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousWeightIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
  {F' : EquivariantBoundaryVariety k K' (j + 1)} {Wp Vp : PointSpace k K'}

theorem exists_homogeneous_chart_pullback_eq_span (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hG : GradingProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k)
    (H : WeightIdealProductDescent.TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) (hsnc : ∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R)
    (R : Subalgebra k K') (hR : R ∈ Vp) :
    ∃ (E : Subalgebra k K') (c : K) (h₀ : K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E ∧ F'.G.IsHomogeneous E ∧ R ∈ spec E ∧ spec E ⊆ Vp ∧
      IsUnitIn E (algebraMap K K' c * T ^ r) ∧ algebraMap K K' h₀ ∈ E ∧ h₀ ≠ 0 ∧ T ∈ E ∧
      ∀ S : Subalgebra k K', IsLocalSubalgebra S → E ≤ S →
        ∃ R₂ ∈ F'.X, Dominates S R₂ ∧ pullback F'.X F'.π S = spanIn S {algebraMap K K' h₀} := by
  classical
  have H' := H
  obtain ⟨-, -, -, -, hr, -, hTO, hWp, hVp, -, hVinv⟩ := H
  have hpc := hasWeight_of_mem_piece_snoc hTO
  obtain ⟨A₀, hA₀, hA₀i, hRA₀, hA₀V⟩ := hVinv R hR
  have hlocR : IsLocalSubalgebra R := (hB.spec_iff.mp hRA₀).1
  obtain ⟨R₂, hR₂, hdR₂⟩ := WeightIdealProductDescent.exists_dominates_of_isOpenSubspace hWp hVp hR
  obtain ⟨B, hBc, hBi, hR₂B, hBX, S, hSB, hS0, hSgen⟩ := F'.πdeg0 R₂ hR₂
  obtain ⟨Tg, hTgS, hTgfin, hTgspan⟩ := hB.fin_span (hB.chart hBc).1 hSB
  have hBle : ∀ R' ∈ spec B, B ≤ R' := fun R' h => ((hB.spec_iff.mp h).2).1
  have hBgen : ∀ R' ∈ spec B, F'.π R' = spanIn R' Tg := by
    intro R' hR'
    rw [hSgen R' hR']
    apply TranscendentalLastCoordinate.spanIn_eq_of_subset
    · intro s hs
      have : s ∈ spanIn B Tg := by rw [hTgspan]; exact Submodule.subset_span hs
      exact TranscendentalLastCoordinate.spanIn_subset_of_le (hBle R' hR') this
    · intro t ht; exact Submodule.subset_span (hTgS ht)
  have hpR : pullback F'.X F'.π R = spanIn R Tg := by
    rw [hI.pull_at F'.var hR₂ hlocR hdR₂, hBgen R₂ hR₂B, RatioLevelIdeal.spanIn_spanIn_of_le hdR₂.1]
  obtain ⟨g, hg⟩ := (hsnc R hR).2
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨S', -, -, ⟨f, hfS, hf0⟩, hS'⟩ := F'.idl B hBc hBX
    have hf : f ∈ pullback F'.X F'.π R :=
      Submodule.subset_span ⟨R₂, hR₂, hdR₂, by rw [hS' R₂ hR₂B]; exact Submodule.subset_span hfS⟩
    rw [hg, WeightIdealPullback.mem_spanIn_singleton_iff] at hf
    obtain ⟨c, -, rfl⟩ := hf
    exact hf0 (mul_zero c)
  obtain ⟨t, htTg, ht0, htgen⟩ := TorusQuotientPrincipal.exists_mem_spanIn_eq_spanIn_singleton hlocR hg0 (hpR.symm.trans hg)
  obtain ⟨h₀, hh₀⟩ := exists_eq_algebraMap_of_mem_piece_zero hpc (hS0 t (hTgS htTg))
  obtain ⟨hTR, u, du, huU, hud, hdl⟩ := WeightIdealProductDescent.mem_and_exists_homogeneous_isUnitIn hB hV H' hR
  obtain ⟨c, hcu⟩ := hasWeight_last_of_mem_piece hpc hud
  rw [hdl] at hcu
  have hThom : IsHomogeneous F'.G T := ⟨_, hTO.2.2.2.2.2.2.1⟩
  have htspan : t ∈ spanIn R Tg := by rw [htgen]; exact Submodule.subset_span rfl
  have hhomS : ∀ x ∈ Tg, IsHomogeneous F'.G x := fun x hx => ⟨0, hS0 x (hTgS hx)⟩
  obtain ⟨hd, hdA, ⟨dd, hdd⟩, hdU, hdt⟩ := hG.denom hA₀i hRA₀ hhomS ⟨0, hS0 t (hTgS htTg)⟩ htspan
  obtain ⟨Tb, hTbfin, hTbhom, hBeq⟩ := hG.gens hBi hBc.1
  have htR : t ∈ R := hdR₂.1 (hBle R₂ hR₂B (hSB (hTgS htTg)))
  have hTbR : ∀ x ∈ Tb, x ∈ R := fun x hx =>
    hdR₂.1 (hBle R₂ hR₂B (by rw [hBeq]; exact Algebra.subset_adjoin hx))
  have hdivR : ∀ x ∈ Tg, x / t ∈ R := by
    intro x hx
    have : x ∈ spanIn R {t} := by rw [← htgen]; exact Submodule.subset_span hx
    obtain ⟨c', hc', rfl⟩ := WeightIdealPullback.mem_spanIn_singleton_iff.mp this
    rw [mul_div_cancel_right₀ _ ht0]; exact hc'
  set X : Finset K' := ({T, u, u⁻¹, t, hd⁻¹} ∪ hTbfin.toFinset) ∪ hTgfin.toFinset.image (fun x => x / t) with hXdef
  have hX : ∀ x ∈ X, IsHomogeneous F'.G x ∧ x ∈ R := by
    intro x hx
    rw [hXdef, Finset.mem_union, Finset.mem_union, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset, Finset.mem_image] at hx
    rcases hx with ((rfl | rfl | rfl | rfl | rfl) | hx) | ⟨y, hy, rfl⟩
    · exact ⟨hThom, hTR⟩
    · exact ⟨⟨_, hud⟩, huU.1⟩
    · exact ⟨⟨_, F'.G.inv _ _ hud⟩, huU.2.2⟩
    · exact ⟨⟨0, hS0 _ (hTgS htTg)⟩, htR⟩
    · exact ⟨⟨_, F'.G.inv _ _ hdd⟩, hdU.2.2⟩
    · exact ⟨hTbhom x hx, hTbR x hx⟩
    · rw [Set.Finite.mem_toFinset] at hy
      refine ⟨⟨0 + -0, ?_⟩, hdivR y hy⟩
      rw [div_eq_mul_inv]; exact F'.G.mul _ _ _ _ (hS0 y (hTgS hy)) (F'.G.inv _ _ (hS0 t (hTgS htTg)))
  obtain ⟨E, hE, hEi, hRE, hEA, hAE, hXE⟩ := TranscendentalLastCoordinate.exists_homogeneous_chart_containing_finset hB hG hA₀ hA₀i hRA₀ X hX
  have mX : ∀ x, x ∈ ({T, u, u⁻¹, t, hd⁻¹} : Finset K') → x ∈ E := fun x hx =>
    hXE x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have huE : IsUnitIn E (algebraMap K K' c * T ^ r) := by
    rw [← zpow_natCast, ← hcu]
    exact ⟨mX u (by simp), huU.2.1, mX u⁻¹ (by simp)⟩
  have htE : t ∈ E := mX t (by simp)
  have hBE : B ≤ E := by
    rw [hBeq]; refine Algebra.adjoin_le (fun x hx => hXE x ?_)
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hTbfin.mem_toFinset.mpr hx))
  have hT1 : Tg ⊆ spanIn E {t} := by
    intro x hx
    refine WeightIdealPullback.mem_spanIn_singleton_iff.mpr ⟨x / t, hXE _ ?_, (div_mul_cancel₀ x ht0).symm⟩
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hTgfin.mem_toFinset.mpr hx))
  have hT2 : t ∈ spanIn E Tg := by
    have h1 : hd * t ∈ spanIn E Tg := TranscendentalLastCoordinate.spanIn_subset_of_le hAE hdt
    have h2 := Submodule.smul_mem (Submodule.span E Tg) (⟨hd⁻¹, mX hd⁻¹ (by simp)⟩ : E) h1
    rw [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel_left₀ hdU.2.1] at h2
    exact h2
  have hpg := TranscendentalLastCoordinate.exists_pullback_eq_spanIn_of_le hB hI (F := F') (fun R' h => hBX h) hBgen hBE hT1 hT2
  refine ⟨E, c, h₀, hE, hEi, hRE, hEA.trans hA₀V, huE, hh₀ ▸ htE, ?_, mX T (by simp), ?_⟩
  · rintro rfl; apply ht0; rw [hh₀, map_zero]
  · intro S' hS' hES'
    rw [← hh₀]; exact hpg S' hS' hES'

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousPullbackSpan
