import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NormOfPullbackToTiltFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ProductPullbackNormAndSncPrincipal

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def SncDescendsFromProductChart (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop :=
  ∀ (Kb K : Type u) [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N : ℕ} (ι : Kb →ₐ[k] K) (β : Fin N → K),
    AlgebraicIndependent ι.fieldRange β → IntermediateField.adjoin k (Set.range ι ∪ Set.range β) = ⊤ →
    ∀ (A : Subalgebra k Kb) (h : K) (R' : Subalgebra k K) (g : Kb), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A →
    h ∈ Algebra.adjoin k ((ι '' (A : Set Kb)) ∪ Set.range β) → h ≠ 0 → R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ι β A h) →
    g ∈ A → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt (fun R => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {ι g}) R' →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt (fun R => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) (R'.comap ι)

def NormalizedBlowupCommutesWithProjection (kb : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [CharP kb p]
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    (∀ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' → R'.comap yy.ib ∈ normalizedBlowup yy.tiltData.T.Fb.X Ib ∧
      ∃ (Ab : Subalgebra kb yy.tiltData.Kb) (h : yy.A.K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart Ab ∧ (∏ a, yy.tiltData.tiltCoord a ^ yy.tiltData.α a) ∈ Ab ∧
        h ∈ Algebra.adjoin kb ((yy.ib '' (Ab : Set yy.tiltData.Kb)) ∪ Set.range yy.prod.β) ∧ h ≠ 0 ∧
        R' ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart yy.ib yy.prod.β Ab h)) ∧
    (∀ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb → ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' ∧ R'.comap yy.ib = Rb)

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

theorem spanIn_spanIn_of_le {R₀ R : Subalgebra kb Kb} (h : R₀ ≤ R) (S : Set Kb) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R₀ S) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    intro y hy
    change y ∈ Submodule.span R₀ S at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ (⟨c, h c.2⟩ : R) hx
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem globalSpanIn_globalSpanIn_of_le {R₀ R : Subalgebra kb K} (h : R₀ ≤ R) (S : Set K) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₀ S) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R S := by
  apply Set.Subset.antisymm
  · refine Submodule.span_le.2 ?_
    intro y hy
    change y ∈ Submodule.span R₀ S at hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ (⟨c, h c.2⟩ : R) hx
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)

theorem dominates_comap (ib : Kb →ₐ[kb] K) {R' R : Subalgebra kb K} (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R' R) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (R'.comap ib) (R.comap ib) := by
  refine ⟨fun x hx => h.1 hx, ?_⟩
  rintro x ⟨hx, hnu⟩
  have h2 := h.2 ⟨hx, fun hU => hnu ((isUnitIn_comap_iff ib R x).2 hU)⟩
  exact ⟨h2.1, fun hU => h2.2 ((isUnitIn_comap_iff ib R' x).1 hU)⟩

theorem exists_spanIn_comap_eq_singleton_of_principal (ib : Kb →ₐ[kb] K) {R' : Subalgebra kb K}
    (hadd : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R') = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R') {T : Set Kb} {u : K}
    (hu : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (ib '' T) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {u}) :
    ∃ g, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ib) T = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (R'.comap ib) {g} := by
  have hinj : Function.Injective ib := ib.toRingHom.injective
  have hmul : ∀ t ∈ T, ∃ b : K, b ∈ R' ∧ ib t = b * u := by
    intro t ht
    have : ib t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {u} := hu ▸ Submodule.subset_span ⟨t, ht, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨r, r.2, hr.symm⟩
  have hNmem : ∀ x ∈ Submodule.span R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R'), x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R' := fun x hx => by
    have : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R') := hx
    rwa [hadd] at this
  by_cases hu0 : u = 0
  · refine ⟨0, ?_⟩
    have hT0 : ∀ t ∈ T, t = 0 := fun t ht => by
      obtain ⟨b, -, hb⟩ := hmul t ht
      rw [hu0, mul_zero] at hb
      exact hinj (by rw [hb, map_zero])
    apply Set.Subset.antisymm
    · refine Submodule.span_le.2 (fun t ht => ?_)
      rw [hT0 t ht]; exact Submodule.zero_mem _
    · refine Submodule.span_le.2 (fun t ht => ?_)
      rw [Set.mem_singleton_iff.1 ht]; exact Submodule.zero_mem _
  · have hex : ∃ t ∈ T, ∃ b : K, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsUnitIn R' b ∧ ib t = b * u := by
      by_contra hne
      push Not at hne
      have hall : ∀ y ∈ Submodule.span R' (ib '' T), ∃ m ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn R', y = m * u := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨t, ht, rfl⟩ := hx
          obtain ⟨b, hbR, hb⟩ := hmul t ht
          exact ⟨b, ⟨hbR, fun hU => hne t ht b hU hb⟩, hb⟩
        | zero => exact ⟨0, hNmem 0 (Submodule.zero_mem _), by rw [zero_mul]⟩
        | add x y _ _ hx hy =>
          obtain ⟨m₁, hm₁, rfl⟩ := hx
          obtain ⟨m₂, hm₂, rfl⟩ := hy
          exact ⟨m₁ + m₂, hNmem _ (Submodule.add_mem _ (Submodule.subset_span hm₁) (Submodule.subset_span hm₂)),
            by rw [add_mul]⟩
        | smul c x _ hx =>
          obtain ⟨m, hm, rfl⟩ := hx
          refine ⟨(c : K) * m, hNmem _ (Submodule.smul_mem _ c (Submodule.subset_span hm)), ?_⟩
          rw [Subalgebra.smul_def, mul_assoc]; rfl
      have hu' : u ∈ Submodule.span R' (ib '' T) := by
        have : u ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' {u} := Submodule.subset_span rfl
        rw [← hu] at this; exact this
      obtain ⟨m, hm, hum⟩ := hall u hu'
      have h1 : (1 - m) * u = 0 := by rw [sub_mul, one_mul, ← hum, sub_self]
      rcases mul_eq_zero.1 h1 with h | h
      · have hm1 : m = 1 := (sub_eq_zero.1 h).symm
        rw [hm1] at hm
        exact hm.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
      · exact hu0 h
    obtain ⟨t₀, ht₀, b, hbU, hb⟩ := hex
    have hb0 : b ≠ 0 := hbU.2.1
    have ht₀0 : ib t₀ ≠ 0 := by rw [hb]; exact mul_ne_zero hb0 hu0
    have ht₀0' : t₀ ≠ 0 := fun h => ht₀0 (by rw [h, map_zero])
    refine ⟨t₀, Set.Subset.antisymm (Submodule.span_le.2 (fun t ht => ?_))
      (Submodule.span_le.2 (fun x hx => ?_))⟩
    · obtain ⟨c, hcR, hc⟩ := hmul t ht
      have hq : ib (t / t₀) = c * b⁻¹ := by
        rw [map_div₀, hc, hb]; field_simp
      have hqR : t / t₀ ∈ R'.comap ib := by
        show ib (t / t₀) ∈ R'
        rw [hq]; exact R'.mul_mem hcR hbU.2.2
      refine Submodule.mem_span_singleton.2 ⟨⟨t / t₀, hqR⟩, ?_⟩
      show t / t₀ * t₀ = t
      field_simp
    · rw [Set.mem_singleton_iff.1 hx]; exact Submodule.subset_span ht₀
end

end ProductPullbackNormAndSncPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
