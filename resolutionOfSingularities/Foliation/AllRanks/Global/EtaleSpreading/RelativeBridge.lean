import Foliation.AllRanks.Global.EtaleSpreading.RelativeResolutionStatements
import Foliation.AllRanks.Global.EtaleSpreading.RelativeBridgeAlgebra
import Foliation.AllRanks.Global.EtaleSpreading.PlaceOfPoint

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open IsLocalRing Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Curves.Local.Derivations Local.Uniformization Classical

theorem exists_nontrivial_value_of_inorm_eq {k K : Type u} [Field k] [Field K] [Algebra k K] (W : Model k K) (J : IdealSheaf k K) (w : SeminormPoint k K)
    (h : idealNorm W J w = Real.exp (-1)) : ∃ f ∈ w.R, 0 < w.v f ∧ w.v f < 1 := by
  by_contra H
  push_neg at H
  set T := {t | ∃ R ∈ W, w.HasCenter R ∧ ∃ f ∈ J R, t = w.v f} with hT
  have hT' : ∀ t ∈ T, t = 0 ∨ 1 ≤ t := by
    rintro t ⟨R, -, -, f, -, rfl⟩
    by_cases hf : f ∈ w.R
    · rcases (w.nonneg f).eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr (H f hf h0)
    · exact Or.inl (w.junk f hf)
  have he : idealNorm W J w = sSup T := rfl
  have hpos := Real.exp_pos (-1)
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  by_cases h1 : ∃ t ∈ T, 1 ≤ t
  · obtain ⟨t, ht, ht1⟩ := h1
    by_cases hb : BddAbove T
    · have := le_csSup hb ht
      rw [← he, h] at this; linarith
    · rw [he, Real.sSup_of_not_bddAbove hb] at h; linarith
  · push_neg at h1
    have : sSup T ≤ 0 := Real.sSup_nonpos fun t ht => by
      rcases hT' t ht with h0 | h0
      · exact h0.le
      · exact absurd h0 (not_le.2 (h1 t ht))
    rw [← he, h] at this; linarith

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 2000000 in

theorem relativeSituationOfFrame (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) {s : ℕ}
    (AX : Fin s → Subalgebra k K) (π : IdealSheaf k K) : ExistsValidRelativeResolutionData K F AX π := by
  intro hset _ _ hinv nd rk htr hrk S
  haveI : CharZero k := hset.2.1
  haveI : IsAlgClosed E := hset.2.2.1
  haveI : Algebra.IsAlgebraic K E := hset.2.2.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  haveI := Curves.LocalToGlobal.pt_isLocalRing S.valuationPoint
  obtain ⟨R₀, hR₀, hcen⟩ := S.exists_center_mem_spec
  have hAR₀ : S.chartRing ≤ R₀ := (hB.spec_iff.1 hR₀).2.1
  have hAR : S.chartRing ≤ S.valuationPoint.R := hAR₀.trans hcen.1
  have hRW : S.valuationPoint.R ∈ S.model := S.valuationPoint_mem.1.1
  have hRspec : S.valuationPoint.R ∈ spec S.chartRing := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).chart_mem S.isFrame.2.1 S.spec_chartRing_subset hRW hAR
  obtain ⟨-, hlo⟩ := hB.spec_iff.1 hRspec

  have hm : ∀ a, a ∈ S.centerIdeal ↔ ¬ IsUnitIn S.valuationPoint.R (inclusionToOverring hlo.1 a) := by
    intro a
    rw [S.mem_centerIdeal_iff a]
    constructor
    · rintro ⟨b, hb, e⟩
      have : b = (inclusionToOverring hlo.1 a : K) := Subtype.ext (e.trans (inclusionToOverring_coe hlo.1 a).symm)
      rw [← this]; exact hb.2
    · intro h
      exact ⟨(inclusionToOverring hlo.1 a : K), ⟨(inclusionToOverring hlo.1 a).2, h⟩, inclusionToOverring_coe hlo.1 a⟩
  have heq : S.centerIdeal = (maximalIdeal S.valuationPoint.R).comap (inclusionToOverring hlo.1) := Ideal.ext fun a => by
    rw [hm a, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, Curves.LocalToGlobal.isUnit_iff_isUnitIn]
  have hp : S.centerIdeal.IsPrime := heq ▸ Ideal.comap_isPrime _ _
  have hO := locAt_toE hlo S.centerIdeal hp hm
  obtain ⟨hAK, hfg, hfr, hno⟩ := toE_fg_isIntegrallyClosed_of_isChart (E := E) S.isChart_chartRing
  have hvg := S.isStronglyVeryGood_roots
  rw [← hO] at hvg
  obtain ⟨ups, n', h1, h2, h3, h4⟩ := Local.Slicing.existsNormalizedWeakKummerData k E K _ _ inferInstance inferInstance hAK hfg hno hfr hp
    S.numRoots S.rootDegree (toEFamily S.boundaryEquations) S.roots hvg.1.1
  have h5 := Local.Slicing.stronglyGoodRenaming E K F _ _ inferInstance inferInstance hAK hfg hno hfr hp S.numRoots S.rootDegree
    (toEFamily S.boundaryEquations) S.roots ups n' hvg.1 h1 h2 h3
  obtain ⟨Ω, i1, i2, i3, ρ, hnρ, hkρ, hS⟩ := exists_place_of_point S.valuationPoint S.isChart_chartRing hRspec (exists_nontrivial_value_of_inorm_eq _ _ _ S.valuationPoint_mem.2)
  have hKfg : K.FG := by
    obtain ⟨s, hs⟩ := hfg
    refine ⟨s, le_antisymm (IntermediateField.adjoin_le_iff.2 fun x hx => hAK (hs ▸ Algebra.subset_adjoin hx))
      fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x hx
    rw [← hs] at ha hb
    exact div_mem (IntermediateField.algebra_adjoin_le_adjoin k _ ha) (IntermediateField.algebra_adjoin_le_adjoin k _ hb)
  have hAv : ∀ (a : Statement.mapToExtension K S.chartRing) (h : (a : E) ∈ K), (⟨a, h⟩ : K) ∈ S.chartRing := fun a h => by
    obtain ⟨h', ha⟩ := mem_toE.1 a.2
    exact ha
  have hρmem : ∀ a : Statement.mapToExtension K S.chartRing, ρ a ∈ IntermediateField.adjoin k (Set.range ρ) := fun a =>
    IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  have hker : ∀ a : Statement.mapToExtension K S.chartRing, ρ a = 0 ↔ a ∈ S.centerIdeal := fun a => by
    rw [hkρ a (hAK a.2), hm a]
    have : (⟨a, hAK a.2⟩ : K) = (inclusionToOverring hlo.1 a : K) := Subtype.ext (inclusionToOverring_coe hlo.1 a).symm
    rw [this]
  have hint : ∀ a : Statement.mapToExtension K S.chartRing, ‖ρ a‖ ≤ 1 := fun a => by
    rw [hnρ a (hAK a.2)]
    exact (hcen.2 _ (hAR₀ (hAv a (hAK a.2)))).1
  let D := resolutionDataOfSituation S n' ρ
  have hb : D.IsValidWithoutGoodOrDensity nd rk :=
    { isAlgClosed := inferInstance
      isAlgebraic := ‹Algebra.IsAlgebraic K E›
      K_fg := hKfg
      trdeg_eq := htr
      finrank_F := hrk
      F_lie_closed := hinv
      A_subset_K := hAK
      A_fg := hfg
      K_eq_fractions := hfr
      A_isIntegrallyClosed := hno
      supportPrime_isPrime := hp
      isWeakKummerData := h3
      isNormalized := h4
      ker_ρ := Ideal.ext fun a => RingHom.mem_ker.trans (hker a)
      norm_le_one := hint
      norm_algebraMap_eq_one := hS.norm_algebraMap_eq_one
      exists_norm_ne_one := hS.exists_norm_ne_one
      algClosedΩ := hS.isAlgClosed
      completeSpace := hS.completeSpace
      monomials_not_mem_supportPrime := fun a ha => S.unitElements_not_mem a ha
      positiveValues_mem_divisibleValueGroup := fun γ hγ => by
        obtain ⟨hγ0, N, hN, a, ha, b, hb, hua, hub, e⟩ := S.positiveValues_spec γ hγ
        refine ⟨?_, hγ0⟩
        let a' : Statement.mapToExtension K S.chartRing := ⟨(a : E), a, ha, rfl⟩
        let b' : Statement.mapToExtension K S.chartRing := ⟨(b : E), b, hb, rfl⟩
        have ea : ‖ρ a'‖ = S.valuationPoint.v a := hnρ a' a.2
        have eb : ‖ρ b'‖ = S.valuationPoint.v b := hnρ b' b.2
        have hva : S.valuationPoint.v a ≠ 0 := fun h => ((S.valuationPoint.supp a hua.1).1 h) hua
        have hvb : S.valuationPoint.v b ≠ 0 := fun h => ((S.valuationPoint.supp b hub.1).1 h) hub
        have hρa : ρ a' ≠ 0 := fun h => hva (by rw [← ea, h, norm_zero])
        have hρb : ρ b' ≠ 0 := fun h => hvb (by rw [← eb, h, norm_zero])
        have hmem : ∀ z, z ∈ IntermediateField.adjoin k (Set.range ρ) → z ≠ 0 → addValReal z ∈ divisibleValueGroup D.residueField :=
          fun z hz hz0 => Submodule.subset_span ⟨z, ⟨hz, hz0⟩, rfl⟩
        have hγe : γ = ((N : ℚ)⁻¹ : ℚ) • (addValReal (ρ a') - addValReal (ρ b')) := by
          rw [Rat.smul_def]
          simp only [addValReal, ea, eb]
          have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
          push_cast
          field_simp
          linarith
        rw [hγe]
        exact Submodule.smul_mem _ _ (sub_mem (hmem _ (hρmem a') hρa) (hmem _ (hρmem b') hρb))
      divisorEquations_mem_supportPrime := fun a ha => S.vanishingElements_mem a ha }
  refine ⟨ups, n', h1, fun i => ?_, Ω, i1, i2, i3, ρ, ⟨⟨hb, h5⟩, hS⟩, ⟨S.isChart_chartRing, S.spec_chartRing_subset, ⟨R₀, hR₀, hcen⟩, rfl, hO, hnρ⟩, ?_⟩
  · obtain ⟨u1, u2, u3⟩ := h2 i
    exact ⟨hO ▸ u1, u2, hO ▸ u3⟩
  · obtain ⟨a, ha, hv3⟩ := hvg.2
    exact ⟨⟨h3, h5⟩, a, ha, centreMonomial_of_rescaledRoots K _ S.roots ups n' S.rootDegree hvg.1.1.1 (S.fπ : E) S.fπ.2 h1 (fun i => h2 i) a hv3⟩

end Foliation.AllRanks.Global.EtaleSpreading
