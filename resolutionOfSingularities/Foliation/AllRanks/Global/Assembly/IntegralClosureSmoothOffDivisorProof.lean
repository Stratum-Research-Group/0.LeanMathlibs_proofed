import Foliation.AllRanks.Global.Assembly.LocalizationAwaySubalgebra

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open Assembly

theorem integralClosureSmoothOffDivisor : IntegralClosureSmoothOffDivisor.{u} := by
  intro k E _ _ _ _ _ _ K _hK F sX s1 AX π A1 hTop hDom hIso A f L hTC hf Pr hPr hfPr
  haveI := perfectBaseField_of_charZero' k
  obtain ⟨hchA, hspec, hfA, _hf0, hpull, hKL, -, -, -, -, -, hEt, -⟩ := hTC
  have hTC' : Statement.mapToExtension K A ≤ integralClosureInField K A L := fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.1 hx
    exact mem_integralClosureInField_of_mem hKL ha
  let φA : A →+* integralClosureInField K A L :=
    { toFun := fun a => ⟨((a : K) : E), mem_integralClosureInField_of_mem hKL a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  haveI hPA : (Pr.comap φA).IsPrime := Ideal.comap_isPrime φA Pr
  have hRA : Desingularization.LogRegularModels.localizationAt A (Pr.comap φA) ∈ spec A := ⟨_, hPA, rfl⟩
  have hfPA : (⟨f, hfA⟩ : A) ∉ Pr.comap φA := fun h => hfPr h
  have hRAloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA)) := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hPA
  have hfU : IsUnitIn (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA)) f := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hPA ⟨f, hfA⟩).2 hfPA
  obtain ⟨R₁, hR₁X, hR₁dom⟩ := hDom _ (hspec hRA)
  rw [ringDominates_iff_dominates] at hR₁dom
  have hXv : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hTop.2.1 hTop.2.2.1
  have hXo : IsOpenSubspace (spaceOfAffineCharts AX) (spaceOfAffineCharts AX) := isOpenIn_spaceOfAffineCharts_of_smooth hTop.2.1 hTop.2.2.1
  have hπ : IsCoherentIdeal (spaceOfAffineCharts AX) π := hTop.2.2.2.2.1
  have h1s : (1 : K) ∈ spanIn (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA)) {(f : K)} := one_mem_spanIn_of_isUnitIn hfU
  rw [← hpull _ hRA, (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_at hXv hR₁X hRAloc hR₁dom] at h1s
  have h1 : (1 : K) ∈ π R₁ := by
    by_contra h1'
    obtain ⟨hsub, hspan, -⟩ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).at_pt hXo hπ hR₁X
    have hnon : π R₁ ⊆ nonUnits (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA)) := by
      intro x hx
      refine hR₁dom.2 ⟨hsub hx, fun hxu => h1' ?_⟩
      rw [← hspan]
      show (1 : K) ∈ (Submodule.span R₁ (π R₁) : Set K)
      rw [SetLike.mem_coe]
      have e : (1 : K) = (⟨x⁻¹, hxu.2.2⟩ : R₁) • x := by
        rw [Subalgebra.smul_def]
        exact (inv_mul_cancel₀ hxu.2.1).symm
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have hsp : spanIn (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA)) (π R₁) ⊆ nonUnits (Desingularization.LogRegularModels.localizationAt A (Pr.comap φA)) := by
      intro y hy
      rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hRAloc]
      exact (Submodule.span_mono hnon) hy
    exact (hsp h1s).2 (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isUnitIn_one _)
  have hEq : Desingularization.LogRegularModels.localizationAt A (Pr.comap φA) = R₁ :=
    hIso.2 _ R₁ (hspec hRA) hR₁X h1 (ringDominates_iff_dominates.2 hR₁dom)
  obtain ⟨j, hj⟩ := (mem_spaceOfAffineCharts_iff AX R₁).1 hR₁X
  have hcj : IsAffineChart (AX j) := isChart_of_isSmoothModel hTop.2.1.1 hTop.2.2.1 j
  obtain ⟨a₀, ha₀, b, hb, ha₀U, hbU, hab⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_away_eq_away_of_mem_spec k hchA hcj hRA (hEq ▸ hj)
  have ha0 : a₀ ≠ 0 := ha₀U.2.1
  have hb0 : b ≠ 0 := hbU.2.1
  haveI := hTop.2.2.2.1 j

  have hsmK : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k A a₀) := by
    rw [Curves.GaloisCharts.awaySubalgebra_eq_away, hab, ← Curves.GaloisCharts.awaySubalgebra_eq_away]
    exact Curves.GaloisCharts.smooth_awaySubalgebra_of_smooth hb hb0
  obtain ⟨a, ha_def⟩ : ∃ a : E, a = ((a₀ : K) : E) := ⟨_, rfl⟩
  have ha0E : a ≠ 0 := by
    rw [ha_def]
    intro h
    exact ha0 (Subtype.ext h)
  have haT : a ∈ Statement.mapToExtension K A := by rw [ha_def]; exact Subalgebra.mem_map.2 ⟨a₀, ha₀, rfl⟩
  have haC : a ∈ integralClosureInField K A L := hTC' haT
  have hsmE : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) a) := by
    have e1 : Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) a = (Curves.GaloisCharts.awaySubalgebra k A a₀).map K.val := by
      rw [awaySubalgebra_map, ha_def]; rfl
    rw [e1]
    exact Algebra.Smooth.of_equiv (Subalgebra.equivMapOfInjective _ K.val Subtype.val_injective)

  haveI hP' : (Pr.comap (Subalgebra.inclusion hTC').toRingHom).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨g, hgP, hle, hgEt⟩ := hEt _ hP' (fun x hx hmem => hfPr (by
    have e : (Subalgebra.inclusion hTC').toRingHom x = ⟨_, hf⟩ := Subtype.ext hx
    rw [← e]; exact hmem))
  have hg0 : ((g : Statement.mapToExtension K A) : E) ≠ 0 := fun h0 => hgP (by
    have : g = 0 := Subtype.ext h0
    rw [this]; exact Ideal.zero_mem _)
  obtain ⟨gC, hgCdef⟩ : ∃ gC : integralClosureInField K A L, (Subalgebra.inclusion hle).toRingHom g = gC := ⟨_, rfl⟩
  have hxy : ((g : Statement.mapToExtension K A) : E) = (gC : E) := by rw [← hgCdef]; rfl
  have hgC0 : (gC : E) ≠ 0 := hxy ▸ hg0
  have haTg : a ∈ Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E) := Curves.GaloisCharts.le_awaySubalgebra k _ _ haT
  have haCg : a ∈ Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E) := Curves.GaloisCharts.le_awaySubalgebra k _ _ haC

  have h1e := etale_awaySubalgebra_incl' hle g gC hgCdef hxy hg0 hgEt
  have h2e := etale_le_awaySubalgebra (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) haCg ha0E
  have h3e := etale_le_awaySubalgebra (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) haTg ha0E
  have hle4 := awaySubalgebra_mono (awaySubalgebra_mono' hle hxy) a
  letI : Algebra (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) :=
    (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)).toRingHom.toAlgebra
  letI : Algebra (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    (Subalgebra.inclusion hle4).toRingHom.toAlgebra
  letI : Algebra (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    ((Subalgebra.inclusion hle4).toRingHom.comp
      (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)).toRingHom).toAlgebra
  haveI : IsScalarTower (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) := RingHom.etale_algebraMap.1 h3e
  haveI : Algebra.Etale (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) := by
    apply RingHom.etale_algebraMap.1
    have e : algebraMap (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E))
        (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) =
        (Subalgebra.inclusion (Curves.GaloisCharts.le_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a)).toRingHom.comp
          (Subalgebra.inclusion (awaySubalgebra_mono' hle hxy)).toRingHom := by
      ext; rfl
    rw [e]
    exact RingHom.Etale.stableUnderComposition _ _ h1e h2e
  haveI : Algebra.Etale (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    Algebra.Etale.of_restrictScalars (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) _ _
  haveI : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) := by
    rw [← awaySubalgebra_mul _ haT g.2 ha0E hg0, mul_comm, awaySubalgebra_mul _ g.2 haT hg0 ha0E]
    exact Curves.GaloisCharts.smooth_awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) a) hsmE
      ⟨((g : Statement.mapToExtension K A) : E), Curves.GaloisCharts.le_awaySubalgebra k _ a g.2⟩ hg0
  haveI : IsScalarTower k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a)
      (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsmC : Algebra.Smooth k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (integralClosureInField K A L) (gC : E)) a) :=
    Algebra.Smooth.comp k (Curves.GaloisCharts.awaySubalgebra k (Curves.GaloisCharts.awaySubalgebra k (Statement.mapToExtension K A) (g : E)) a) _

  have ha₀P : φA ⟨a₀, ha₀⟩ ∉ Pr := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hPA ⟨a₀, ha₀⟩).1 ha₀U
  have hgCP : gC ∉ Pr := by rw [← hgCdef]; exact hgP
  refine ⟨φA ⟨a₀, ha₀⟩ * gC, fun hm => (hPr.mem_or_mem hm).elim ha₀P hgCP, ?_⟩
  have ecoe : ((φA ⟨a₀, ha₀⟩ * gC : integralClosureInField K A L) : E) = a * (gC : E) := by
    rw [ha_def]; rfl
  rw [ecoe, awaySubalgebra_mul _ haC gC.2 ha0E hgC0]
  exact hsmC

end Foliation.AllRanks.Global.Assembly
