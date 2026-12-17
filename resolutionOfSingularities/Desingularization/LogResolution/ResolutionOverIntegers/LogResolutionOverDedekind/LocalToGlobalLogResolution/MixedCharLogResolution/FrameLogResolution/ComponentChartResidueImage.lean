import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueMapOnSubring
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring

theorem boundaryIdeal_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hAs, hRA⟩ := hR'
  have hsub : spec A ⊆ F.X := by rw [hX]; exact Set.subset_biUnion_of_mem hAs
  obtain ⟨S, -, hSA, -, hπ⟩ := F.idl A (hs A hAs) hsub
  obtain ⟨P, hP, rfl⟩ := hRA
  rw [hπ _ ⟨P, hP, rfl⟩]
  exact spanIn_subset_of_subset (hSA.trans (le_localizationAt A P))

theorem pullback_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j)
    (R' : Subalgebra k K) : pullback F.X F.π R' ⊆ R' := by
  refine spanIn_subset_of_subset ?_
  rintro f ⟨R, hR, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset F hR hf)

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem boundaryIdealOnClosure_subset {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : h.boundaryIdealOnClosure S ⊆ S := by
  intro z hz
  refine spanIn_subset_of_subset ?_ hz
  rintro _ ⟨x, RY, -, -, hx, hall, rfl⟩
  exact hall x (pullback_subset h.F RY hx)

theorem blowupCenterIdeal_subset {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH)
    (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) : h.blowupCenterIdeal MM S ⊆ S := by
  have hπ : h.boundaryIdealOnClosure S ⊆ S := boundaryIdealOnClosure_subset h S
  have key : ∀ z ∈ h.blowupCenterIdeal MM S, ∀ n ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S, n * z ∈ S := by
    intro z hz
    change z ∈ Submodule.span (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) _ at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, c, hc, y, hy, rfl⟩ := hx
      intro n hn
      have e : n * (a * c * y) = a * (c * (n * y)) := by ring
      rw [e]
      exact mul_mem (hπ ha) (hc.2 _ (mul_mem hn hy.1))
    | zero => intro n _; rw [mul_zero]; exact zero_mem S
    | add x y _ _ hx hy => intro n hn; rw [mul_add]; exact add_mem (hx n hn) (hy n hn)
    | smul c x _ hx =>
      intro n hn
      show n * ((c : h.KH) * x) ∈ S
      rw [← mul_assoc]; exact hx _ (mul_mem hn c.2)
  intro z hz
  simpa using key z hz 1 (one_mem _)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem componentChartResidueImage : ComponentChartResidueImage.{u} p := by
  intro K _ _ _ h _ MM R A S f g hA hAW hR hRO hoff hdiv hSfin hSA hgS hpre hgO hρg
  have hAR : A ≤ R := by obtain ⟨P, -, rfl⟩ := hR; exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.le_localizationAt A P
  have hAO : A ≤ h.O := hAR.trans hRO
  have hres := h.res
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hρg (by rw [show (⟨0, hgO⟩ : h.O) = 0 from rfl]; exact map_zero _)
  have hgU : IsUnitIn h.O g := isUnitIn_of_residueMap_ne_zero hres hρg
  have hgA : g ∈ A := hSA hgS
  have hSO : S ⊆ h.O := fun s hs => hAO (hSA hs)
  have hfI : f ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R := by
    rw [hdiv R hR]; exact Submodule.subset_span (Set.mem_singleton f)
  have hfN : f ∈ nonUnitsIn h.O := hfI.2 h.O h.hO hRO
  have hfO : f ∈ h.O := hfN.1
  have hρf : h.ρ ⟨f, hfO⟩ = 0 := (hres.2 _).2 hfN.2
  have hsgO : ∀ s ∈ S, s / g ∈ h.O := fun s hs => by
    rw [div_eq_mul_inv]; exact mul_mem (hSO hs) hgU.2.2
  have h1 : adjoinFractions A S g ≤ h.O := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact hAO hx
    · exact hsgO s hs
  refine ⟨h1, ?_, ?_⟩
  · intro r hr hrO
    constructor
    · intro hρr
      obtain ⟨a, ha, N, rfl⟩ := exists_eq_div_pow_of_mem_adjoinFractions hSA hgA hg0 hr
      have haO : a ∈ h.O := hAO ha
      have hρa : h.ρ ⟨a, haO⟩ = 0 := by
        have e : (⟨a, haO⟩ : h.O) = ⟨g, hgO⟩ ^ N * ⟨a / g ^ N, hrO⟩ := by
          apply Subtype.ext
          rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
          show a = g ^ N * (a / g ^ N)
          field_simp
        rw [e, map_mul, hρr, mul_zero]
      have haN : a ∈ nonUnitsIn h.O := ⟨haO, (hres.2 _).1 hρa⟩
      have hloc : ∀ Q : Ideal A, Q.IsPrime → ∃ c ∈ localizationAt A Q, a = c * f := by
        intro Q hQ
        have hQs : localizationAt A Q ∈ spec A := ⟨Q, hQ, rfl⟩
        have haI : a ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) (localizationAt A Q) := by
          refine ⟨Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.le_localizationAt A Q ha, fun O' hO' hle => ?_⟩
          by_cases hOO : O' = h.O
          · rw [hOO]; exact haN
          · exact absurd hle (hoff _ hQs O' hO' hOO)
        rw [hdiv _ hQs] at haI
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 haI
        exact ⟨c, c.2, hc.symm⟩
      by_cases hf0 : f = 0
      · obtain ⟨P, hP, hReq⟩ := hR
        obtain ⟨c, -, hc⟩ := hloc P hP
        rw [hf0, mul_zero] at hc
        subst hc
        exact ⟨hr, N, 0, zero_mem A, by rw [hf0]; simp⟩
      · have haf : a / f ∈ A := mem_of_forall_mem_localizationAt (fun Q hQ => by
          obtain ⟨c, hc, e⟩ := hloc Q hQ.isPrime
          rw [e, mul_div_cancel_right₀ _ hf0]; exact hc)
        refine ⟨hr, N, a / f, haf, ?_⟩
        field_simp
    · rintro ⟨-, n, s, hs, e⟩
      have hsO : s ∈ h.O := hAO hs
      have e' : (⟨g, hgO⟩ : h.O) ^ n * ⟨r, hrO⟩ = ⟨f, hfO⟩ * ⟨s, hsO⟩ := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_mul]
        exact e
      have h2 := congrArg h.ρ e'
      rw [map_mul, map_mul, map_pow, hρf, zero_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hρg)
  · intro T hT
    obtain ⟨P, hP, rfl⟩ := hT
    have hAadj : A ≤ adjoinFractions A S g := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hAB : residueSubalgebra h.O h.ρ A ≤ residueSubalgebra h.O h.ρ (adjoinFractions A S g) := residueSubalgebra_mono hAadj
    have hP₀ : (P.comap (Subalgebra.inclusion hAB)).IsPrime := Ideal.IsPrime.comap _
    obtain ⟨hR'O, hS₀⟩ := residueSubalgebra_localizationAt_comap hres hAO hP₀
    have hQ : ((P.comap (Subalgebra.inclusion hAB)).comap (residueMapOnSubring h.ρ hAO)).IsPrime := Ideal.IsPrime.comap _
    set Q := (P.comap (Subalgebra.inclusion hAB)).comap (residueMapOnSubring h.ρ hAO) with hQdef
    set S₀ := localizationAt (residueSubalgebra h.O h.ρ A) (P.comap (Subalgebra.inclusion hAB)) with hS₀def
    have hR'spec : localizationAt A Q ∈ spec A := ⟨Q, hQ, rfl⟩
    have hS₀Ha : S₀ ∈ h.closure := ⟨A, hA, hAW, hAO, _, hP₀, rfl⟩
    have hAR' : A ≤ localizationAt A Q := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.le_localizationAt A Q
    have hjsub : h.blowupCenterIdeal MM S₀ ⊆ S₀ := blowupCenterIdeal_subset h MM S₀
    have hjeq : h.blowupCenterIdeal MM S₀ = spanIn S₀ (residueImage h.O h.ρ S) := by
      apply Set.Subset.antisymm
      · intro y hy
        have hyS := hjsub hy
        rw [← hS₀] at hyS
        obtain ⟨x, hxR', rfl⟩ := mem_residueSubalgebra.1 hyS
        have hxpre : (x : K) ∈ componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) (localizationAt A Q) :=
          ⟨hxR', fun _ => by rw [hS₀]; exact hy⟩
        rw [hpre _ hR'spec] at hxpre
        obtain ⟨hxO, hx⟩ := exists_residue_mem_spanIn_of_mem_spanIn_insert hR'O hfO hρf hSO hxpre
        rw [hS₀] at hx
        exact hx
      · intro y hy
        have hsub : residueImage h.O h.ρ S ⊆ h.blowupCenterIdeal MM S₀ := by
          rintro _ ⟨s, hs, hsO, rfl⟩
          have hspre : s ∈ componentPreimage h.O h.ρ (h.blowupCenterIdeal MM) (localizationAt A Q) := by
            rw [hpre _ hR'spec]; exact Submodule.subset_span (Set.mem_insert_of_mem _ hs)
          obtain ⟨_, hall⟩ := hspre
          have h3 := hall hR'O
          rw [hS₀] at h3
          exact h3
        exact mem_spanIn_normalization_of_mem_spanIn (Submodule.span_mono hsub hy)
    have hρgJ : h.ρ ⟨g, hgO⟩ ∈ h.blowupCenterIdeal MM S₀ := by
      rw [hjeq]; exact Submodule.subset_span ⟨g, hgS, hgO, rfl⟩
    have hS₀T : S₀ ≤ localizationAt (residueSubalgebra h.O h.ρ (adjoinFractions A S g)) P := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.le_localizationAt _ P (hAB hx)
      · have hb' : Subalgebra.inclusion hAB b ∉ P := hb
        exact (isUnitIn_localizationAt_of_not_mem hb').2.2
    have hdom : Dominates (localizationAt (residueSubalgebra h.O h.ρ (adjoinFractions A S g)) P) S₀ := by
      refine ⟨hS₀T, ?_⟩
      rintro x ⟨hx, hxn⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_div_of_not_isUnitIn hP₀ hx hxn
      exact ⟨hS₀T hx, not_isUnitIn_div_of_mem_of_not_mem hP (a := Subalgebra.inclusion hAB a) (b := Subalgebra.inclusion hAB b) ha hb⟩
    set C : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH := Algebra.adjoin (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)
      ((S₀ : Set h.KH) ∪ (fun y => y / h.ρ ⟨g, hgO⟩) '' h.blowupCenterIdeal MM S₀) with hCdef
    have hBC : residueSubalgebra h.O h.ρ (adjoinFractions A S g) ≤ C := by
      have hD : adjoinFractions A S g ≤ (C.comap h.ρ).map h.O.val := by
        refine Algebra.adjoin_le ?_
        rintro x (hx | ⟨s, hs, rfl⟩)
        · refine Subalgebra.mem_map.2 ⟨⟨x, hAO hx⟩, ?_, rfl⟩
          show h.ρ ⟨x, hAO hx⟩ ∈ C
          apply Algebra.subset_adjoin
          left
          rw [← hS₀]
          exact mem_residueSubalgebra.2 ⟨⟨x, hAO hx⟩, hAR' hx, rfl⟩
        · have hsO := hSO hs
          refine Subalgebra.mem_map.2 ⟨⟨s / g, hsgO s hs⟩, ?_, rfl⟩
          show h.ρ ⟨s / g, hsgO s hs⟩ ∈ C
          rw [residueMap_div hsO hgO (hsgO s hs) hg0 hρg]
          apply Algebra.subset_adjoin
          right
          exact ⟨h.ρ ⟨s, hsO⟩, by rw [hjeq]; exact Submodule.subset_span ⟨s, hs, hsO, rfl⟩, rfl⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_residueSubalgebra.1 hy
      obtain ⟨x', hx', e⟩ := Subalgebra.mem_map.1 (hD hx)
      have e' : x' = x := Subtype.ext e
      subst e'
      exact hx'
    have hCT : C ≤ localizationAt (residueSubalgebra h.O h.ρ (adjoinFractions A S g)) P := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact hS₀T hx
      · rw [hjeq] at hy
        change y ∈ Submodule.span S₀ _ at hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨s, hs, hsO, rfl⟩ := hz
          show h.ρ ⟨s, hsO⟩ / h.ρ ⟨g, hgO⟩ ∈ _
          rw [← residueMap_div hsO hgO (hsgO s hs) hg0 hρg]
          exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.le_localizationAt _ P (mem_residueSubalgebra.2 ⟨⟨s / g, hsgO s hs⟩, Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩), rfl⟩)
        | zero =>
          show (0 : h.KH) / h.ρ ⟨g, hgO⟩ ∈ _
          rw [zero_div]; exact zero_mem _
        | add y z _ _ hy hz =>
          show (y + z) / h.ρ ⟨g, hgO⟩ ∈ _
          rw [add_div]; exact add_mem hy hz
        | smul c y _ hy =>
          show (c : h.KH) * y / h.ρ ⟨g, hgO⟩ ∈ _
          rw [mul_div_assoc]; exact mul_mem (hS₀T c.2) hy
    exact ⟨S₀, hS₀Ha, h.ρ ⟨g, hgO⟩, hρgJ, hρg, localizationAt_mem_spec_of_le_of_le hP hBC hCT, hdom⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
