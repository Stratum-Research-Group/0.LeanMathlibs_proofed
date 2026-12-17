import Foliation.AllRanks.Global.FieldCriterion.ValuativeProperFromFibreEtale

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Stages Classical

set_option linter.style.haveILetI false

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

variable (K : IntermediateField k E)

theorem isEtaleOverAt_fibreProductNormalization_lastChart_of_coveredPair_charts {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {Y : Model k K} {CS : ChartSystem k E K} {S : ResolutionSequence k E K} (hR : IsResolutionOutput K F X π Y CS S)
    (B0 : Subalgebra k E)
    (hDfib : ∀ (c0 : CS.ι) (α : E ≃ₐ[K] E) (P0 : Ideal (fibreProductNormalization K B0 (CS.chart c0) α)), P0.IsPrime →
      IsEtaleOverAt (autImage K α (CS.chart c0)) (fibreProductNormalization K B0 (CS.chart c0) α) (idealSet P0))
    (a : (S.charts S.length).ι) (σ : E ≃ₐ[K] E)
    (P : Ideal (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ)) (hP : P.IsPrime) :
    IsEtaleOverAt (autImage K σ ((S.charts S.length).chart a)) (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) (idealSet P) := by
  haveI := hP
  have h1p := hR.2.2.2.2.1
  obtain ⟨c0, τ, hτ⟩ := isResolutionOutput_chart_contains_autImage_chart K hR S.length le_rfl a
  have hαN : autImage K (τ.trans σ) (CS.chart c0) ≤ autImage K σ ((S.charts S.length).chart a) :=
    (autImage_trans_le K σ τ _).trans (autImage_le_autImage K σ hτ)
  have hfib : fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ) ≤ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ :=
    normE_mono (Algebra.adjoin_mono (Set.union_subset_union_right _ (fun x hx => hαN hx)))
  have hP0 : (P.comap (Subalgebra.inclusion hfib)).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨-, g, hg, hgP0, hBCg, hEtg⟩ :=
    hDfib c0 (τ.trans σ) _ hP0
  rw [IdealDescent.idealSet_comap_inclusion] at hgP0
  have hgP : g ∉ idealSet P := fun h => hgP0 ⟨h, hg⟩
  have hNn : IsNormalDomE (autImage K σ ((S.charts S.length).chart a)) :=
    isNormalDomE_autImage K σ ((h1p.1 S.length le_rfl).2.1 a)
  have hND : autImage K σ ((S.charts S.length).chart a) ≤ awayE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) g := fun x hx =>
    Algebra.subset_adjoin (Or.inl (subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hx))))
  have hCgD : awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g ≤ awayE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) g :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (fun x hx => hfib hx))
  have hB0Cg : B0 ≤ awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g := fun x hx =>
    Algebra.subset_adjoin (Or.inl (subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inl hx))))
  have hginv : g⁻¹ ∈ awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g := Algebra.subset_adjoin (Or.inr rfl)
  have hEt := EtaleBaseChange.isEtaleInclusion_of_integral_compositum (autImage K (τ.trans σ) (CS.chart c0)) (autImage K σ ((S.charts S.length).chart a))
    (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g) (awayE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) g)
    (IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E)) hαN hBCg hEtg
    (fun x hx => IntermediateField.subset_adjoin k _ hx)
    (fun x hx hint => hNn.2 x (mem_fracE_of_mem_adjoin hx) hint) hND hCgD
    (by
      intro T hNT hCgT x hx
      refine isIntegral_of_mem_adjoin (fun y hy => ?_) x hx
      rcases hy with hy | hy
      · refine isIntegral_of_mem_normE ?_ y hy
        rw [Algebra.adjoin_le_iff]
        rintro z (hz | hz)
        · exact hCgT (hB0Cg hz)
        · exact hNT hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact isIntegral_of_mem_subalgebra (hCgT hginv))
    (by
      intro x hx
      have hsub : Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ {g⁻¹}) ≤
          (IntermediateField.adjoin k ((IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E) : Set E) ∪
            (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g : Set E))).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        rintro y (hy | hy)
        · have hyF := hy.2
          have hle : IntermediateField.adjoin k ((Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E) ≤
              IntermediateField.adjoin k ((IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E) : Set E) ∪
                (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g : Set E)) := by
            rw [IntermediateField.adjoin_le_iff]
            intro z hz
            have hz' : z ∈ Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) := hz
            have hle2 : Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) ≤
                (IntermediateField.adjoin k ((IntermediateField.adjoin k (autImage K σ ((S.charts S.length).chart a) : Set E) : Set E) ∪
                  (awayE (fibreProductNormalization K B0 (CS.chart c0) (τ.trans σ)) g : Set E))).toSubalgebra := by
              rw [Algebra.adjoin_le_iff]
              rintro w (hw | hw)
              · exact IntermediateField.subset_adjoin k _ (Or.inr (hB0Cg hw))
              · exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ hw))
            exact hle2 hz'
          exact hle hyF
        · rw [Set.mem_singleton_iff] at hy
          rw [hy]
          exact IntermediateField.subset_adjoin k _ (Or.inr hginv)
      exact hsub hx)
  exact ⟨fun x hx => subalgebra_le_normE _ (Algebra.subset_adjoin (Or.inr hx)), g, hfib hg, hgP, hND, hEt⟩

theorem isEtaleOverAt_fibreProductNormalization_autImage_coveredPair_chart {Good : CoverGoodness k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}
    {V Y : Model k K} {CS : ChartSystem k E K} (hcov : IsCoveredPair K Good F X π V Y CS) (c1 : CS.ι)
    (α1 : E ≃ₐ[K] E) :
    ∀ (c0 : CS.ι) (α : E ≃ₐ[K] E) (P0 : Ideal (fibreProductNormalization K (autImage K α1 (CS.chart c1)) (CS.chart c0) α)), P0.IsPrime →
      IsEtaleOverAt (autImage K α (CS.chart c0)) (fibreProductNormalization K (autImage K α1 (CS.chart c1)) (CS.chart c0) α) (idealSet P0) := by
  intro c0 α P0 hP0
  have hH4 := hcov.2.2.2.2.2.2.2.2.2.2.1
  have h2 := Stages.isEtaleOverAt_autImage K α1 (fun P hP => ((hH4 c1 c0 (α1⁻¹ * α)).1 P hP).2)
  have e2 : autImage K α1 (autImage K (α1⁻¹ * α) (CS.chart c0)) = autImage K α (CS.chart c0) := by
    rw [← Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul, mul_inv_cancel_left]
  have hGeq0 : autImage K α1 (fibreProductNormalization K (CS.chart c1) (CS.chart c0) (α1⁻¹ * α)) = fibreProductNormalization K (autImage K α1 (CS.chart c1)) (CS.chart c0) α := by
    rw [autImage_fibreProductNormalization, mul_inv_cancel_left]
    rfl
  have hGeq : autImage K α1 (normE (Algebra.adjoin k ((CS.chart c1 : Set E) ∪ autImage K (α1⁻¹ * α) (CS.chart c0)))) =
      fibreProductNormalization K (autImage K α1 (CS.chart c1)) (CS.chart c0) α := hGeq0
  rw [hGeq, e2] at h2
  exact h2 P0 hP0

variable (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

set_option maxHeartbeats 2000000 in

theorem valuativeProperOnEtaleCharts_of_tensorPrimeLiesOnTwistComponent (hTw : TensorPrimeLiesOnTwistComponent.{u}) : ValuativeProperOnEtaleCharts K F X π := by
  intro hS ff V La af Mb hD CS hKum hCP S hR W B0 hB0 hB0W
  obtain ⟨a, σ, haW⟩ := exists_autImage_lastChart_subset_valuationSubring K hS hCP hR W B0 hB0 hB0W
  obtain ⟨hk, h0, hE, hKE, -⟩ := hS
  haveI := h0
  have h1p := hR.2.2.2.2.1
  have hBan : IsNormalDomE ((S.charts S.length).chart a) := (h1p.1 S.length le_rfl).2.1 a
  have hB0' : IsEtaleChart K CS.toChartFamily B0 := by rw [← hR.2.1]; exact hB0
  have hBn : IsNormalDomE B0 := hB0.1
  have hKB := hB0.2.1
  have hNorm : IsNormalDomE (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) := isNormalDomE_fibreProductNormalization K σ hBn.1 hBan.1
  have hBfib : B0 ≤ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ := le_fibreProductNormalization K B0 _ σ
  have hσfib : autImage K σ ((S.charts S.length).chart a) ≤ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ := autImage_le_fibreProductNormalization K B0 _ σ
  refine ⟨fibreProductNormalization K B0 ((S.charts S.length).chart a) σ, ⟨hNorm, fun x => mem_fracE_of_le hBfib (hKB x), ?_⟩, hBfib, ?_⟩
  swap
  · refine mem_valuationSubring_of_mem_normE W (adjoin_subset_valuationSubring_of_algebraMap_mem W ?_ (fun c => hB0W _ (B0.algebraMap_mem c)))
    rintro y (hy | hy)
    · exact hB0W y hy
    · exact haW y hy
  intro P hP
  haveI := hP
  have hQ : (P.comap (Subalgebra.inclusion hBfib)).IsPrime := Ideal.IsPrime.comap _
  have hQP : idealSet (P.comap (Subalgebra.inclusion hBfib)) = idealSet P ∩ (B0 : Set E) := IdealDescent.idealSet_comap_inclusion hBfib P
  obtain ⟨c1, σ1, B'', Q'', hQ''p, hBB'', hσB'', hB''n, hQ''B, e1, e2⟩ := hB0'.2.2 _ hQ
  obtain ⟨-, g1, hg1, hg1Q, et1⟩ := e1
  obtain ⟨-, g2, hg2, hg2Q, et2⟩ := e2
  have hg10 : g1 ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hg1Q
  have hg20 : g2 ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hg2Q
  have hgQ : g1 * g2 ∉ idealSet Q'' := fun h => (IdealDescent.mem_or_mem_idealSet_of_mul_mem hQ''p hg1 hg2 h).elim hg1Q hg2Q
  have hg0 : g1 * g2 ≠ 0 := mul_ne_zero hg10 hg20
  have hgB'' : g1 * g2 ∈ B'' := B''.mul_mem hg1 hg2
  have etC1 : IsEtaleOver B0 (awayE B'' (g1 * g2)) := isEtaleOver_awayE_mul hg1 hg2 hg10 hg20 et1
  have etC2 : IsEtaleOver (autImage K σ1 (CS.chart c1)) (awayE B'' (g1 * g2)) := by
    have := isEtaleOver_awayE_mul hg2 hg1 hg20 hg10 et2
    rwa [mul_comm] at this
  obtain ⟨Qc, hQc, hQcc⟩ := exists_prime_awayE hgB'' hg0 Q'' hQ''p hgQ
  have hQcB'' : idealSet Qc ∩ (B'' : Set E) = idealSet Q'' := by
    have := congrArg idealSet hQcc
    rwa [IdealDescent.idealSet_comap_inclusion] at this
  have hQcB : idealSet P ∩ (B0 : Set E) = idealSet Qc ∩ (B0 : Set E) := by
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      have h2 : x ∈ idealSet (P.comap (Subalgebra.inclusion hBfib)) := by rw [hQP]; exact ⟨hx, hxB⟩
      rw [← hQ''B] at h2
      have h1 : x ∈ idealSet Qc ∩ (B'' : Set E) := by rw [hQcB'']; exact h2.1
      exact ⟨h1.1, hxB⟩
    · rintro ⟨hx, hxB⟩
      have h1 : x ∈ idealSet Q'' := by rw [← hQcB'']; exact ⟨hx, hBB'' hxB⟩
      have h2 : x ∈ idealSet (P.comap (Subalgebra.inclusion hBfib)) := by rw [← hQ''B]; exact ⟨h1, hxB⟩
      rw [hQP] at h2
      exact h2

  obtain ⟨ρ, hρB, PP, hPP, hPPN, -⟩ :=
    hTw hE K hKE B0 (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) (awayE B'' (g1 * g2)) hKB hBfib etC1 P Qc hP hQc hQcB
  haveI := hPP
  have hρB' : autImage K ρ B0 = B0 := autImage_eq_self_of_forall_apply_eq K ρ hρB
  have etB' : IsEtaleOver B0 (autImage K ρ (awayE B'' (g1 * g2))) := by
    have := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage ρ etC1
    rwa [hρB'] at this
  have etC2' : IsEtaleOver (autImage K (ρ * σ1) (CS.chart c1)) (autImage K ρ (awayE B'' (g1 * g2))) := by
    rw [Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]; exact Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage ρ etC2
  have hfibT : fibreProductNormalization K B0 ((S.charts S.length).chart a) σ ≤
      normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))) :=
    fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inl hx))
  have hC'T : autImage K ρ (awayE B'' (g1 * g2)) ≤
      normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))) :=
    fun x hx => self_le_normE _ (Algebra.subset_adjoin (Or.inr hx))
  have hBC' : B0 ≤ autImage K ρ (awayE B'' (g1 * g2)) := etB'.1
  have hfibint : ∀ T' : Subalgebra k E, B0 ≤ T' → autImage K σ ((S.charts S.length).chart a) ≤ T' →
      ∀ y ∈ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ, IsIntegral T' y :=
    fun T' h1 h2 => isIntegral_of_mem_normE (Algebra.adjoin_le (Set.union_subset h1 h2))
  have hTint : ∀ T' : Subalgebra k E, B0 ≤ T' → autImage K σ ((S.charts S.length).chart a) ≤ T' →
      autImage K ρ (awayE B'' (g1 * g2)) ≤ T' →
      ∀ x ∈ normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))),
        IsIntegral T' x := by
    intro T' h1 h2 h3
    refine isIntegral_of_mem_normE_adjoin (S := (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2))) ?_ rfl
    rintro y (hy | hy)
    · exact hfibint T' h1 h2 y hy
    · exact isIntegral_of_mem_subalgebra (h3 hy)

  have etFT : IsEtaleOver (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ)
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2))))) := by
    refine ⟨hfibT, EtaleBaseChange.isEtaleInclusion_of_integral_compositum B0 (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ) (autImage K ρ (awayE B'' (g1 * g2)))
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))))
      (IntermediateField.adjoin k ((Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E))
      hBfib etB'.1 etB'.2 (fun x hx => hx.2)
      (fun x hx hi => mem_normE_of_isIntegral _ hx hi) hfibT hC'T
      (fun T' h1 h2 => hTint T' (hBfib.trans h1) (hσfib.trans h1) h2) ?_⟩
    intro x hx
    refine mem_of_mem_normE ?_ hx
    intro y hy
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k
      (((IntermediateField.adjoin k ((Algebra.adjoin k ((B0 : Set E) ∪ autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E)) : Set E) ∪
        autImage K ρ (awayE B'' (g1 * g2)))).toSubalgebra) ?_) hy
    rintro z (hz | hz)
    · exact IntermediateField.subset_adjoin k _ (Or.inl hz.2)
    · exact IntermediateField.subset_adjoin k _ (Or.inr hz)

  have hGet : ∀ PG : Ideal (fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ), PG.IsPrime →
      IsEtaleOverAt (autImage K σ ((S.charts S.length).chart a)) (fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ) (idealSet PG) :=
    fun PG hPG => isEtaleOverAt_fibreProductNormalization_lastChart_of_coveredPair_charts K hR (autImage K (ρ * σ1) (CS.chart c1)) (isEtaleOverAt_fibreProductNormalization_autImage_coveredPair_chart K hCP c1 (ρ * σ1)) a σ PG hPG
  have hBc1'G : autImage K (ρ * σ1) (CS.chart c1) ≤ fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ :=
    le_fibreProductNormalization K _ _ σ
  have hσG : autImage K σ ((S.charts S.length).chart a) ≤ fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ :=
    autImage_le_fibreProductNormalization K _ _ σ
  have hGT : fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ ≤
      normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))) :=
    normE_mono (Algebra.adjoin_le (Set.union_subset
      (fun x hx => Algebra.subset_adjoin (Or.inr (etC2'.1 hx)))
      (fun x hx => Algebra.subset_adjoin (Or.inl (hσfib hx)))))
  have hfibLG : ∀ y ∈ fibreProductNormalization K B0 ((S.charts S.length).chart a) σ, y ∈ IntermediateField.adjoin k
      (((IntermediateField.adjoin k ((Algebra.adjoin k ((autImage K (ρ * σ1) (CS.chart c1) : Set E) ∪
        autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E)) : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2))) := by
    intro y hy
    refine mem_of_mem_normE ?_ hy
    intro z hz
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k
      (((IntermediateField.adjoin k ((Algebra.adjoin k ((autImage K (ρ * σ1) (CS.chart c1) : Set E) ∪
        autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E)) : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))).toSubalgebra) ?_) hz
    rintro w (hw | hw)
    · exact IntermediateField.subset_adjoin k _ (Or.inr (hBC' hw))
    · exact IntermediateField.subset_adjoin k _ (Or.inl (hσG hw).2)
  have etGT : IsEtaleOver (fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ)
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2))))) := by
    refine ⟨hGT, EtaleBaseChange.isEtaleInclusion_of_integral_compositum (autImage K (ρ * σ1) (CS.chart c1)) (fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ)
      (autImage K ρ (awayE B'' (g1 * g2)))
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))))
      (IntermediateField.adjoin k ((Algebra.adjoin k ((autImage K (ρ * σ1) (CS.chart c1) : Set E) ∪
        autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E))
      hBc1'G etC2'.1 etC2'.2 (fun x hx => hx.2)
      (fun x hx hi => mem_normE_of_isIntegral _ hx hi) hGT hC'T
      (fun T' h1 h2 => hTint T' (hBC'.trans h2) (hσG.trans h1) h2) ?_⟩
    intro x hx
    refine mem_of_mem_normE ?_ hx
    intro y hy
    refine (Algebra.adjoin_le (S := (IntermediateField.adjoin k
      (((IntermediateField.adjoin k ((Algebra.adjoin k ((autImage K (ρ * σ1) (CS.chart c1) : Set E) ∪
        autImage K σ ((S.charts S.length).chart a)) : Subalgebra k E) : Set E)) : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))).toSubalgebra) ?_) hy
    rintro z (hz | hz)
    · exact hfibLG z hz
    · exact IntermediateField.subset_adjoin k _ (Or.inr hz)
  have hPG : (PP.comap (Subalgebra.inclusion hGT)).IsPrime := Ideal.IsPrime.comap _
  have hPGs : idealSet (PP.comap (Subalgebra.inclusion hGT)) = idealSet PP ∩
      (fibreProductNormalization K (autImage K (ρ * σ1) (CS.chart c1)) ((S.charts S.length).chart a) σ : Set E) := IdealDescent.idealSet_comap_inclusion hGT PP
  obtain ⟨-, h, hhG, hhP, eth⟩ := hGet _ hPG
  have hhPP : h ∉ idealSet PP := fun hm => hhP (by rw [hPGs]; exact ⟨hm, hhG⟩)
  have hh0 : h ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hhPP
  have etσT : IsEtaleOverAt (autImage K σ ((S.charts S.length).chart a))
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))))
      (idealSet PP) :=
    ⟨hσfib.trans hfibT, h, hGT hhG, hhPP, Stages.isEtaleOver_trans eth (InitialCharts.isEtaleOver_awayE_of_isEtaleOver etGT hhG hh0)⟩
  have etBT : IsEtaleOverAt (fibreProductNormalization K B0 ((S.charts S.length).chart a) σ)
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2)))))
      (idealSet PP) := by
    refine ⟨hfibT, 1, Subalgebra.one_mem _, one_not_mem_idealSet PP hPP, ?_⟩
    rw [awayE_one]
    exact etFT
  have hCn : IsNormalDomE (awayE B'' (g1 * g2)) := CentreLocus.isNormalDomE_awayE hB''n hgB'' hg0
  have hTn : IsNormalDomE
      (normE (Algebra.adjoin k ((fibreProductNormalization K B0 ((S.charts S.length).chart a) σ : Set E) ∪ autImage K ρ (awayE B'' (g1 * g2))))) :=
    ⟨InitialZigzag.normE_fg _ (InitialZigzag.adjoin_union_fg hNorm.1 (hCn.1.map _)), isIntClosedInFracE_normE _⟩
  exact ⟨a, σ, _, PP, hPP, hfibT, hσfib.trans hfibT, hTn, hPPN, etBT, etσT⟩

end Foliation.AllRanks.Global.FieldCriterion

end
