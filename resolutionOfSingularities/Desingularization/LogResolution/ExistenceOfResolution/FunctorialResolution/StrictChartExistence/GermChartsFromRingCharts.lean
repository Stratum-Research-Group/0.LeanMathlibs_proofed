import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingChartCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.SpecPointsOfGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermChartsFromRingCharts
open AlgebraicGeometry CategoryTheory IsLocalRing Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.germ_charts_of_germ_ring_charts (p : ℕ) [Fact p.Prime] (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts.{u} p := by
  intro V s π ι B hV U z hzU hzZ
  classical
  obtain ⟨-, hlft, -, -, -, hpπ, -, -, hBcl, hunion, hgood⟩ := hV
  obtain ⟨hreg, m, zs, hzs, hdim, ⟨σ, hσ, hσB⟩, ⟨U0, f, hzU0, hfnzd, hU0f⟩, hZB⟩ := hgood z hzZ
  obtain ⟨g, hgle, hzg⟩ := U0.2.exists_basicOpen_le (V := U ⊓ U0.1) ⟨z, hzU, hzU0⟩ hzU0
  set W : V.affineOpens := ⟨V.basicOpen g, U0.2.basicOpen g⟩ with hWdef
  have hW : IsAffineOpen W.1 := W.2
  have hzW : z ∈ W.1 := hzg
  have hWU : W.1 ≤ U := hgle.trans inf_le_left
  have hWU0 : W ≤ U0 := V.basicOpen_le g
  let φ0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* Γ(V, W.1) :=
    (s.appLE ⊤ W.1 le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(V, W.1) := φ0.toAlgebra
  haveI : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Γ(V, W.1) := by
    have h1 : (s.appLE ⊤ W.1 le_top).hom.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType s hlft ⟨⊤, isAffineOpen_top _⟩ W le_top
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv.hom.FiniteType :=
      RingHom.FiniteType.of_surjective _ (fun a => ⟨(Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).hom a, by simp⟩)
    exact RingHom.FiniteType.comp h1 h2
  set y0 : PrimeSpectrum Γ(V, W.1) := hW.primeIdealOf ⟨z, hzW⟩ with hy0
  have hfy0 : hW.fromSpec y0 = z := hW.fromSpec_primeIdealOf ⟨z, hzW⟩
  letI : Algebra Γ(V, W.1) (V.presheaf.stalk z) := TopCat.Presheaf.algebra_section_stalk V.presheaf ⟨z, hzW⟩
  haveI : IsLocalization.AtPrime (V.presheaf.stalk z) y0.asIdeal := hW.isLocalization_stalk ⟨z, hzW⟩
  choose xs0 hxs0 using fun i => IsLocalization.surj y0.asIdeal.primeCompl (zs i)
  let x : Fin m → Γ(V, W.1) := fun i => (xs0 i).1
  have hxz : ∀ i, algebraMap Γ(V, W.1) (V.presheaf.stalk z) (x i) =
      zs i * algebraMap Γ(V, W.1) (V.presheaf.stalk z) (xs0 i).2 := fun i => (hxs0 i).symm
  have hsu : ∀ i, IsUnit (algebraMap Γ(V, W.1) (V.presheaf.stalk z) (xs0 i).2) := fun i =>
    IsLocalization.map_units (V.presheaf.stalk z) (xs0 i).2
  have hspan : Ideal.span (Set.range fun i => algebraMap Γ(V, W.1) (V.presheaf.stalk z) (x i)) =
      maximalIdeal (V.presheaf.stalk z) := by
    rw [← hzs]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      show algebraMap Γ(V, W.1) (V.presheaf.stalk z) (x i) ∈ Ideal.span (Set.range zs)
      rw [hxz]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have : zs i = algebraMap Γ(V, W.1) (V.presheaf.stalk z) (x i) * ↑(hsu i).unit⁻¹ := by
        rw [hxz, mul_assoc, IsUnit.mul_val_inv, mul_one]
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have hxq : ∀ i, x i ∈ y0.asIdeal := by
    intro i
    have hm : algebraMap Γ(V, W.1) (V.presheaf.stalk z) (x i) ∈ maximalIdeal (V.presheaf.stalk z) :=
      hspan ▸ Ideal.subset_span ⟨i, rfl⟩
    have hc := IsLocalization.AtPrime.under_maximalIdeal (V.presheaf.stalk z) y0.asIdeal
    rw [← hc]
    exact hm
  set fW : Γ(V, W.1) := (V.presheaf.map (homOfLE hWU0).op).hom f with hfW
  have hIW : π.ideal W = Ideal.span {fW} := by
    rw [← π.map_ideal hWU0, hU0f, Ideal.map_span, Set.image_singleton]
  have hfnzd' : fW ∈ nonZeroDivisors Γ(V, W.1) := by
    letI : Algebra Γ(V, U0.1) Γ(V, W.1) := (V.presheaf.map (homOfLE hWU0).op).hom.toAlgebra
    haveI : IsLocalization.Away g Γ(V, W.1) := U0.2.isLocalization_basicOpen g
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.algebraMap_mem_nonZeroDivisors (Submonoid.powers g) hfnzd
  have hfq : fW ∈ y0.asIdeal := by
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_support_iff hW π y0).1 (hfy0 ▸ hzZ)
    exact this (hIW ▸ Ideal.mem_span_singleton_self fW)
  have hpf : ((p : ℕ) : Γ(V, W.1)) ∈ Ideal.span {fW} := hIW ▸ hpπ W
  let Bq : ι → Set (PrimeSpectrum Γ(V, W.1)) := fun n => {y | hW.fromSpec y ∈ B n}
  have hqB : ∀ n, (⟨y0.asIdeal, inferInstance⟩ : PrimeSpectrum Γ(V, W.1)) ∈ Bq n ↔ z ∈ B n := fun n => by
    show hW.fromSpec y0 ∈ B n ↔ _
    rw [hfy0]
  let σ' : {n // (⟨y0.asIdeal, inferInstance⟩ : PrimeSpectrum Γ(V, W.1)) ∈ Bq n} → Fin m :=
    fun n => σ ⟨n.1, (hqB n.1).1 n.2⟩
  have hσ' : Function.Injective σ' := by
    intro a b hab
    have := hσ hab
    exact Subtype.ext (Subtype.mk.inj this)
  have hsp : ∀ q' : PrimeSpectrum Γ(V, W.1), q'.asIdeal ≤ y0.asIdeal → hW.fromSpec q' ⤳ z := fun q' hle =>
    hfy0 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_specializes_of_le hW hle
  have hcol : ∀ (n : {n // (⟨y0.asIdeal, inferInstance⟩ : PrimeSpectrum Γ(V, W.1)) ∈ Bq n})
      (q' : PrimeSpectrum Γ(V, W.1)), q'.asIdeal ≤ y0.asIdeal → (q' ∈ Bq n.1 ↔ x (σ' n) ∈ q'.asIdeal) := by
    intro n q' hle
    have hB := hσB ⟨n.1, (hqB n.1).1 n.2⟩ (hW.fromSpec q') (hsp q' hle)
    show hW.fromSpec q' ∈ B n.1 ↔ _
    rw [hB]
    have e := congrArg (fun a => (V.presheaf.stalkSpecializes (hsp q' hle)) a) (hxs0 (σ ⟨n.1, (hqB n.1).1 n.2⟩))
    have hg : ∀ a : Γ(V, W.1), V.presheaf.stalkSpecializes (hsp q' hle) (algebraMap Γ(V, W.1) (V.presheaf.stalk z) a) =
        V.presheaf.germ W.1 (hW.fromSpec q') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hW q') a := fun a =>
      TopCat.Presheaf.germ_stalkSpecializes_apply V.presheaf hzW (hsp q' hle) a
    simp only [map_mul, hg] at e
    have hu : IsUnit (V.presheaf.germ W.1 (hW.fromSpec q') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hW q')
        ((xs0 (σ ⟨n.1, (hqB n.1).1 n.2⟩)).2 : Γ(V, W.1))) :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isUnit_germ_fromSpec_iff hW q' _).2 (fun h => (xs0 (σ ⟨n.1, (hqB n.1).1 n.2⟩)).2.2 (hle h))
    have e2 : IsUnit (V.presheaf.stalkSpecializes (hsp q' hle) (zs (σ ⟨n.1, (hqB n.1).1 n.2⟩))) ↔
        IsUnit (V.presheaf.germ W.1 (hW.fromSpec q') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hW q') (x (σ ⟨n.1, (hqB n.1).1 n.2⟩))) := by
      rw [← e, IsUnit.mul_iff]
      exact ⟨fun h => ⟨h, hu⟩, fun h => h.1⟩
    rw [e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.isUnit_germ_fromSpec_iff hW q', not_not]
  have hcl : ∀ n (q' : PrimeSpectrum Γ(V, W.1)), q'.asIdeal ≤ y0.asIdeal → q' ∈ Bq n →
      (⟨y0.asIdeal, inferInstance⟩ : PrimeSpectrum Γ(V, W.1)) ∈ Bq n := fun n q' hle hq' =>
    (hqB n).2 ((hsp q' hle).mem_closed (hBcl n) hq')
  have hBZ : ∀ n (q' : PrimeSpectrum Γ(V, W.1)), q' ∈ Bq n → fW ∈ q'.asIdeal := by
    intro n q' hq'
    have hs : hW.fromSpec q' ∈ (π.support : Set V) := hunion ▸ Set.mem_iUnion.2 ⟨n, hq'⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_support_iff hW π q').1 hs (hIW ▸ Ideal.mem_span_singleton_self fW)
  have hZB' : ∀ q' : PrimeSpectrum Γ(V, W.1), q'.asIdeal ≤ y0.asIdeal → fW ∈ q'.asIdeal → ∃ n, q' ∈ Bq n := by
    intro q' hle hf
    have hs : hW.fromSpec q' ∈ (π.support : Set V) := by
      refine (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem_support_iff hW π q').2 ?_
      rw [hIW, Ideal.span_le, Set.singleton_subset_iff]
      exact hf
    exact hZB _ (hsp q' hle) hs
  obtain ⟨n, S, _, C, ψ, h, L, P, hPp, hh, hloc, hPc, hft, o1, o2, o3, o4, o5, o6⟩ :=
    hR Γ(V, W.1) y0.asIdeal (V.presheaf.stalk z) m x fW Bq σ' hxq hspan hdim hfnzd' hfq hpf hσ' hcol hcl hBZ hZB'
  letI : Algebra Γ(V, W.1) (S ⧸ Ideal.span {C.equation p}) := ψ.toAlgebra
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ)) :=
    IsOpenImmersion.of_isLocalization (R := Γ(V, W.1)) (S := S ⧸ Ideal.span {C.equation p}) h
  let c : Spec (CommRingCat.of (S ⧸ Ideal.span {C.equation p})) ⟶ V := Spec.map (CommRingCat.ofHom ψ) ≫ hW.fromSpec
  let χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p := ⟨n, S, C, c, inferInstance⟩
  let w : χ.Domain := (⟨P, hPp⟩ : PrimeSpectrum (S ⧸ Ideal.span {C.equation p}))
  have hcb : ∀ w' : χ.Domain, χ.c.base w' = hW.fromSpec (PrimeSpectrum.comap ψ w') := fun w' => rfl
  refine ⟨χ, L, w, inferInstanceAs (IsOpenImmersion c), ?_, ?_, hft, ?_⟩
  · rw [hcb]
    have : PrimeSpectrum.comap ψ (⟨P, hPp⟩ : PrimeSpectrum _) = y0 := PrimeSpectrum.ext hPc
    rw [this, hfy0]
  · rintro _ ⟨w', rfl⟩
    rw [hcb]
    exact hWU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.fromSpec_mem hW _)
  · refine ⟨o1, o2, ?_, fun n' => ?_, o5, o6⟩
    · obtain ⟨I1, hI1, hI1m⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_globalIdealOfSpec_comap_eq W c (RingHom.id _) ψ (by simp [c]) π
      rw [Ideal.map_id, hIW, Ideal.map_span, Set.image_singleton] at hI1m
      show Ideal.map _ (Ideal.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap c))) = _
      rw [hI1, Ideal.span_eq, hI1m]
      exact o3
    · obtain ⟨hL, hcolL⟩ := o4 n'
      refine ⟨hL, fun w' hw' => ?_⟩
      have hle : w'.asIdeal ≤ P := (PrimeSpectrum.le_iff_specializes w' ⟨P, hPp⟩).2 hw'
      rw [hcb]
      have hz' : ∀ l, w' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.chartCoordinateZeroLocus χ l ↔ Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l) ∈ w'.asIdeal := fun l =>
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff _ w'
      simp only [hz']
      exact hcolL w' hle

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermChartsFromRingCharts
