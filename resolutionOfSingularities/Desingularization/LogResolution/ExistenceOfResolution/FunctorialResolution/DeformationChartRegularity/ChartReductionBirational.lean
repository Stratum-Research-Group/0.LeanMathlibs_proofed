import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.SupportAndMonomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.LocalRingHomSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.ChartReductionBirational
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.chartReductionMapBirational (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.ChartReductionMapBirational.{u} p := by
  intro sB Bs s X ρ hO χ L γ hχ hχo χB LB γB hχB hχBo f hf2
  obtain ⟨-, hπ, ⟨U, hU, hiso⟩, -⟩ := hO
  have : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hχ.2.1
  have : IsDomain (χB.S ⧸ Ideal.span {χB.C.equation p}) := hχB.2.1
  have := hχo
  have := hχBo
  have := hiso
  set h : χB.S ⧸ Ideal.span {χB.C.equation p} := Ideal.Quotient.mk _ (∏ i, χB.C.coord i ^ χB.C.α i) with hh
  have hkey := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.mem_support_iff_monomial_mem Bs.X.π χB hχB.2.2.2.2.1
  have hρ : ∀ y : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})),
      ρ (χ.c y) = χB.c (Spec.map (CommRingCat.ofHom f) y) := by
    intro y
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hf2]
  have hZV : ∀ y : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})),
      χ.c y ∈ X.π.support ↔ f h ∈ y.asIdeal := by
    intro y
    have e : χ.c y ∈ X.π.support ↔ ρ (χ.c y) ∈ Bs.X.π.support := by
      rw [hπ, Scheme.IdealSheafData.support_comap]; rfl
    rw [e, hρ, hkey]
    rfl
  have hfh : f h ≠ 0 := by
    intro h0
    have hsub : Set.range χ.c ⊆ (X.π.support : Set X.V) := by
      rintro _ ⟨y, rfl⟩
      exact (hZV y).2 (by rw [h0]; exact zero_mem _)
    have hopen : IsOpen (Set.range χ.c) := χ.c.isOpenEmbedding.isOpen_range
    have hnd := X.crs.2.2.2.2.2.2.1
    have hin := interior_maximal (hsub.trans subset_closure) hopen
    rw [hnd] at hin
    exact hin ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p})), rfl⟩
  have hh0 : h ≠ 0 := fun e => hfh (by rw [e, map_zero])
  have hMB := powers_le_nonZeroDivisors_of_noZeroDivisors hh0
  have hMA := powers_le_nonZeroDivisors_of_noZeroDivisors hfh
  have : IsDomain (Localization.Away h) := IsLocalization.isDomain_localization hMB
  have : IsDomain (Localization.Away (f h)) := IsLocalization.isDomain_localization hMA
  set fl := Localization.awayMap f h
  have hcommR : fl.comp (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) (Localization.Away h)) =
      (algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) (Localization.Away (f h))).comp f :=
    IsLocalization.map_comp _
  have hφ : ∀ b, fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ b) =
      algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) _ (f b) := fun b => RingHom.congr_fun hcommR b
  have hoi : IsOpenImmersion (Spec.map (CommRingCat.ofHom fl)) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.isOpenImmersion_of_off_support ρ X.π Bs.X.π hπ U hU
      (Spec.map (CommRingCat.ofHom (algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) (Localization.Away (f h)))) ≫ χ.c)
      (Spec.map (CommRingCat.ofHom (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) (Localization.Away h))) ≫ χB.c) _ ?_ ?_
    · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcommR, CommRingCat.ofHom_comp,
        Spec.map_comp, Category.assoc, hf2, Category.assoc]
    · intro x hx
      rw [Scheme.Hom.comp_apply, hZV] at hx
      have hu : IsUnit (algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) (Localization.Away (f h)) (f h)) :=
        IsLocalization.Away.algebraMap_isUnit (f h)
      exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (by exact hu))
  obtain ⟨hinjl, hfrl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.injective_and_fraction_of_openImmersion fl
  have hinjA : Function.Injective (algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) (Localization.Away (f h))) :=
    IsLocalization.injective _ hMA
  have hinjB : Function.Injective (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) (Localization.Away h)) :=
    IsLocalization.injective _ hMB
  refine ⟨fun a b hab => hinjB (hinjl (by rw [hφ, hφ, hab])), fun x => ?_⟩
  obtain ⟨a, c, hc, he⟩ := hfrl (algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) _ x)
  obtain ⟨⟨a₀, sa⟩, ha⟩ := IsLocalization.surj (Submonoid.powers h) a
  obtain ⟨⟨c₀, sc⟩, hcc⟩ := IsLocalization.surj (Submonoid.powers h) c
  simp only at ha hcc
  have hsa : (sa : (χB.S ⧸ Ideal.span {χB.C.equation p})) ≠ 0 := nonZeroDivisors.ne_zero (hMB sa.2)
  have hsc : (sc : (χB.S ⧸ Ideal.span {χB.C.equation p})) ≠ 0 := nonZeroDivisors.ne_zero (hMB sc.2)
  have hc₀ : c₀ ≠ 0 := by
    intro e
    rw [e, map_zero] at hcc
    rcases mul_eq_zero.1 hcc with h1 | h1
    · exact hc h1
    · exact hsc (hinjB (by rw [h1, map_zero]))
  refine ⟨a₀ * sc, c₀ * sa, mul_ne_zero hc₀ hsa, hinjA ?_⟩
  rw [map_mul, map_mul, map_mul, map_mul, map_mul, ← hφ, ← hφ, ← hφ, ← hφ, ← hcc, ← ha, map_mul, map_mul]
  calc fl c * fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sc) *
        fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sa) * algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) _ x
      = fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sc) *
          fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sa) *
          (fl c * algebraMap (χ.S ⧸ Ideal.span {χ.C.equation p}) _ x) := by ring
    _ = fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sc) *
          fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sa) * fl a := by rw [he]
    _ = fl a * fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sa) *
          fl (algebraMap (χB.S ⧸ Ideal.span {χB.C.equation p}) _ sc) := by ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.ChartReductionBirational
