import Foliation.Curves.GlobalStep.JoinInequalityHypotheses

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

namespace JoinDatum
section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (d : JoinDatum k K)

theorem exists_charts_localEq_generator (hSp : ChartsWithGeneratorCover.{u}) {E : Subalgebra k K} (hEl : IsLocalSubalgebra E) (h₀ : ∃ R₀ ∈ d.V₀, Dominates E R₀)
    (h₁ : ∃ R₁ ∈ d.V₁, Dominates E R₁) {OX : Subalgebra k K} (hOX : OX ∈ d.X) (hEOX : Dominates E OX) :
    ∃ (A₀ A₁ : Subalgebra k K) (G₀ G₁ lc fπ : K),
      IsAffineChart A₀ ∧ spec A₀ ⊆ d.V₀ ∧ d.pointBelow₀ E ∈ spec A₀ ∧ (∀ R ∈ spec A₀, IsDeltaLocalEquation d.D d.X d.blowup₀ d.m R G₀) ∧
      IsAffineChart A₁ ∧ spec A₁ ⊆ d.V₁ ∧ d.pointBelow₁ E ∈ spec A₁ ∧ (∀ R ∈ spec A₁, IsDeltaLocalEquation d.D d.X d.blowup₁ d.m R G₁) ∧
      (∀ R ∈ spec A₀, ∀ R₀ ∈ d.X, Dominates R R₀ → IsLocalGeneratorAt k d.D R₀ lc) ∧
      (∀ R ∈ spec A₁, ∀ R₀ ∈ d.X, Dominates R R₀ → IsLocalGeneratorAt k d.D R₀ lc) ∧
      IsLocalGeneratorAt k d.D OX lc ∧
      fπ ∈ A₀ ∧ fπ ≠ 0 ∧ (∀ R ∈ spec A₀, pullback d.X (nonGoodLocusIdeal d.D d.X) R = spanIn R {fπ}) ∧
      (∀ R ∈ spec A₀, R ∉ preimageNonGoodLocus d.D d.X d.blowup₀ → IsUnitIn R fπ) := by
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hr0, hd0⟩ := d.pointBelow₀_spec h₀
  obtain ⟨hr1, hd1⟩ := d.swap.pointBelow₀_spec h₁

  obtain ⟨AX, hAX, hOXA, hAXX, lc, hlc⟩ := d.xGood.2.2.2 OX hOX
  have oX : IsOpenSubspace (spec AX) d.X := ⟨hAXX, fun _ h => ⟨AX, hAX, h, subset_rfl⟩⟩
  have overX0 : LiesOver d.blowup₀ d.X := fun R h => exists_centre_of_isPrincipalizingBlowupModel d.isPrincipalizingBlowupModel_blowup₀ h
  have overX1 : LiesOver d.blowup₁ d.X := fun R h => exists_centre_of_isPrincipalizingBlowupModel d.swap.isPrincipalizingBlowupModel_blowup₀ h
  have pX0 := ((ChartProperties.normalVarietyProperties k).preim d.isVariety_blowup₀ d.isVariety_X overX0 oX).1
  have pX1 := ((ChartProperties.normalVarietyProperties k).preim d.swap.isVariety_blowup₀ d.isVariety_X overX1 oX).1

  have below : ∀ {W' : Model k K} {R : Subalgebra k K}, LiesOver W' d.X → R ∈ W' → Dominates E R →
      ∃ R' ∈ spec AX, Dominates R R' := by
    intro W' R hO hR hdE
    obtain ⟨OX', hOX', hd'⟩ := hO R hR
    have e : OX' = OX := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_X hOX' hOX hEl (Seeing.dominates_trans hdE hd') hEOX
    exact ⟨OX', by rw [e]; exact hOXA, hd'⟩

  have genBelow : ∀ {R : Subalgebra k K}, IsLocalSubalgebra R → (∃ R' ∈ spec AX, Dominates R R') →
      ∀ R₀ ∈ d.X, Dominates R R₀ → IsLocalGeneratorAt k d.D R₀ lc := by
    rintro R hRl ⟨R', hR', hdR'⟩ R₀ hR₀ hdR₀
    have e : R₀ = R' := (ChartProperties.normalVarietyProperties k).dom_eq d.isVariety_X hR₀ (hAXX hR') hRl hdR₀ hdR'
    rw [e]; exact hlc R' hR'

  obtain ⟨A₀', hA₀', hrA₀', hA₀'V, -, G₀, hG₀⟩ :=
    hSp k K d.D d.X d.blowup₀ d.V₀ d.xGood d.isPrincipalizingBlowupModel_blowup₀ d.isPreGood_V₀ d.m d.m_pos d.exists_isDeltaLocalEquation_V₀ (d.pointBelow₀ E) hr0
  obtain ⟨A₁', hA₁', hrA₁', hA₁'V, -, G₁, hG₁⟩ :=
    hSp k K d.D d.X d.blowup₁ d.V₁ d.xGood d.swap.isPrincipalizingBlowupModel_blowup₀ d.isPreGood_V₁ d.m d.m_pos d.exists_isDeltaLocalEquation_V₁ (d.pointBelow₁ E) hr1
  have o0 : IsOpenSubspace (spec A₀') d.blowup₀ := ⟨fun _ h => d.V₀_subset_blowup₀ (hA₀'V h), fun _ h => ⟨A₀', hA₀', h, subset_rfl⟩⟩
  have o1 : IsOpenSubspace (spec A₁') d.blowup₁ :=
    ⟨fun _ h => d.swap.V₀_subset_blowup₀ (hA₁'V h), fun _ h => ⟨A₁', hA₁', h, subset_rfl⟩⟩
  have hU0 := (ChartProperties.normalVarietyProperties k).inter o0 pX0
  have hU1 := (ChartProperties.normalVarietyProperties k).inter o1 pX1
  obtain ⟨A₁, hA₁, hrA₁, hA₁U⟩ := hU1.2 (d.pointBelow₁ E)
    ⟨hrA₁', d.swap.V₀_subset_blowup₀ hr1, below overX1 (d.swap.V₀_subset_blowup₀ hr1) hd1⟩
  obtain ⟨A'', hA'', hrA'', hA''U⟩ := hU0.2 (d.pointBelow₀ E) ⟨hrA₀', d.V₀_subset_blowup₀ hr0, below overX0 (d.V₀_subset_blowup₀ hr0) hd0⟩

  have hpI := ((ChartProperties.idealSheafAxioms k).pull_idl d.isVariety_X (Seeing.isOpenIn_self d.isVariety_blowup₀) overX0 d.xGood.2.1).1
  obtain ⟨S, hSfin, hSA, -, hSgen⟩ := hpI A'' hA'' (fun _ h => (hA''U h).2.1)
  have hRl : IsLocalSubalgebra (d.pointBelow₀ E) := (hb.spec_iff.1 hrA'').1
  obtain ⟨g, hg0, hgR⟩ := d.isPrincipalizingBlowupModel_blowup₀.choose_spec.2.2.2 (d.pointBelow₀ E) (d.V₀_subset_blowup₀ hr0)
  obtain ⟨t, htS, ht0, htspan⟩ := hb.gen_of_princ hRl hg0 (by rw [← hSgen _ hrA'', hgR])
  have hr : ∀ s ∈ S, ∃ r ∈ d.pointBelow₀ E, s = r * t := by
    intro s hs
    have h1 : s ∈ spanIn (d.pointBelow₀ E) {t} := by rw [← htspan]; exact Submodule.subset_span hs
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    exact ⟨r, r.2, by rw [← hr, Subalgebra.smul_def, smul_eq_mul]⟩
  choose! r hrR hrs using hr
  obtain ⟨h0, hhA, hhU, hT⟩ := hb.spread hrA'' (hSfin.image r) (by rintro _ ⟨s, hs, rfl⟩; exact hrR s hs)
  obtain ⟨hAc, hspecA⟩ := hb.away_chart hA'' hhA hhU.2.1
  have hRA : d.pointBelow₀ E ∈ spec (away A'' h0) := by rw [hspecA]; exact ⟨hrA'', hhU⟩
  have hAsub : spec (away A'' h0) ⊆ spec A'' := by rw [hspecA]; exact fun R' h => h.1
  have hA''le : A'' ≤ away A'' h0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have htA : t ∈ away A'' h0 := hA''le (hSA htS)
  have hgen : ∀ R' ∈ spec (away A'' h0), pullback d.X (nonGoodLocusIdeal d.D d.X) R' = spanIn R' {t} := by
    intro R' hR'
    rw [hSgen R' (hAsub hR')]
    have hAR' : away A'' h0 ≤ R' := (hb.spec_iff.1 hR').2.1
    have e : Submodule.span R' S = Submodule.span R' {t} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro s hs
        rw [hrs s hs]
        have hrs' : r s ∈ R' := hAR' (hT ⟨s, hs, rfl⟩)
        have : r s * t = (⟨r s, hrs'⟩ : R') • t := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [SetLike.mem_coe, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · exact Submodule.span_mono (Set.singleton_subset_iff.2 htS)
    unfold spanIn; rw [e]
  refine ⟨away A'' h0, A₁, G₀, G₁, lc, t, hAc, fun R h => hA₀'V (hA''U (hAsub h)).1, hRA,
    fun R h => hG₀ R (hA''U (hAsub h)).1, hA₁, fun R h => hA₁'V (hA₁U h).1, hrA₁,
    fun R h => hG₁ R (hA₁U h).1, fun R h => genBelow (hb.spec_iff.1 h).1 (hA''U (hAsub h)).2.2,
    fun R h => genBelow (hb.spec_iff.1 h).1 (hA₁U h).2.2, hlc OX hOXA, htA, ht0, hgen, ?_⟩
  intro R hR hRZ
  have hRl' : IsLocalSubalgebra R := (hb.spec_iff.1 hR).1
  have hRW : R ∈ d.blowup₀ := d.V₀_subset_blowup₀ (hA₀'V (hA''U (hAsub hR)).1)
  obtain ⟨OX', hOX', hdX⟩ := exists_centre_of_isPrincipalizingBlowupModel d.isPrincipalizingBlowupModel_blowup₀ hRW
  have hlcX : InLogCanonicalLocus k d.D OX' := by by_contra hn; exact hRZ ⟨hRW, OX', hOX', hdX, hn⟩
  have hπ : (1 : K) ∈ nonGoodLocusIdeal d.D d.X OX' := by
    by_contra hn; exact ((d.xGood.2.2.1 OX' hOX').2 hn) hlcX
  have h1 : (1 : K) ∈ pullback d.X (nonGoodLocusIdeal d.D d.X) R := Submodule.subset_span ⟨OX', hOX', hdX, hπ⟩
  rw [hgen R hR] at h1
  exact Seeing.isUnitIn_of_one_mem_spanIn ((hb.spec_iff.1 hR).2.1 htA) h1

end
end JoinDatum
end Foliation.Curves.GlobalStep
