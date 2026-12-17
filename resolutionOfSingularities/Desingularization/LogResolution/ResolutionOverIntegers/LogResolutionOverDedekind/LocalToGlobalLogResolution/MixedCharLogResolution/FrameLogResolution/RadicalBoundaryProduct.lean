import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResiduePointRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RestrictResidueMap Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapLift Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.CompositeValuationRing
open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop IsLocalRing

universe u

noncomputable section

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def BoundarySubsetRadicalProd : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h), (1 : K) ∉ pullback h.F.X h.F.π d.R → d.residuePoint ∈ h.FH.X →
    pullback h.FH.X h.FH.π d.residuePoint = spanIn d.residuePoint {d.residueBoundaryGenerator} →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint ⊆ radicalIn d.residuePoint {∏ k, d.residueOtherBoundaryEquation k}

variable {p}

namespace TraceLocalData

variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  {h : ComponentSetting p K} [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (d : TraceLocalData h)

theorem boundaryEquation_mem_nonUnitsIn_component : d.C.boundaryEquation d.i ∈ nonUnitsIn h.O :=
  (d.hiff _ (d.boundaryEquation_mem d.i)).2 (Submodule.subset_span rfl)

theorem prod_residueBoundaryEquation_mem_radical (hgen : pullback h.FH.X h.FH.π d.residuePoint = spanIn d.residuePoint {d.residueBoundaryGenerator}) :
    ∏ k, d.residueOtherBoundaryEquation k ∈ radicalIn d.residuePoint (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint) := by
  have hgU := isUnitIn_component_of_pullback_eq_span h d.hRW d.hRO d.hg
  have hgπ : d.g ∈ pullback h.F.X h.F.π d.R := by rw [d.hg]; exact Submodule.subset_span rfl
  have hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D d.R ⊆ radicalIn d.R {d.g} := by
    intro z hz
    refine ⟨MonomialBlowupCenter.boundaryIdealWithDivisors_subset h.F h.D d.R hz, 1, ?_⟩
    rw [pow_one]
    have hsub : {f | ∃ a ∈ pullback h.F.X h.F.π d.R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal h.D d.R, f = a * b} ⊆
        spanIn d.R {d.g} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [d.hg] at ha
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 ha
      exact mem_spanIn_singleton_iff.2 ⟨r * b, d.R.mul_mem hr hb.1, by ring⟩
    exact Submodule.span_le.2 hsub hz
  obtain ⟨a, haQ, u, huU, hgeq⟩ := d.C.mono d.g d.boundaryGenerator_mem_point hgU.2.1 hbd
  have hann := (d.hS a).1 haQ
  obtain ⟨bn, hab⟩ : ∃ bn : Fin d.C.r → ℕ, a = fun l => ((bn l : ℕ) : ℤ) :=
    ⟨fun l => (a l).toNat, funext fun l => (Int.toNat_of_nonneg (hann l)).symm⟩
  subst hab
  beta_reduce at hgeq
  rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_prod_chartUnits_zpow] at hgeq
  have hbi : bn d.i = 0 := by
    by_contra hne
    have hxp : d.C.boundaryEquation d.i ^ bn d.i ∈ nonUnitsIn h.O := by
      obtain ⟨k', hk'⟩ : ∃ k', bn d.i = k' + 1 := ⟨bn d.i - 1, by omega⟩
      rw [hk', pow_succ, mul_comm]
      exact AdmissibleIdealPullback.mul_mem_nonUnitsIn d.boundaryEquation_mem_nonUnitsIn_component (h.O.pow_mem (d.hRO (d.boundaryEquation_mem d.i)) _)
    have hrest : ∏ l ∈ Finset.univ.erase d.i, d.C.boundaryEquation l ^ bn l ∈ h.O :=
      Subalgebra.prod_mem _ (fun l _ => h.O.pow_mem (d.hRO (d.boundaryEquation_mem l)) _)
    have e : d.g = d.C.boundaryEquation d.i ^ bn d.i * ((∏ l ∈ Finset.univ.erase d.i, d.C.boundaryEquation l ^ bn l) * u) := by
      rw [hgeq]; unfold monomial
      rw [← Finset.mul_prod_erase Finset.univ (fun l => d.C.boundaryEquation l ^ bn l) (Finset.mem_univ d.i)]; ring
    have hgn : d.g ∈ nonUnitsIn h.O := by
      rw [e]; exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hxp (h.O.mul_mem hrest (d.hRO huU.1))
    exact hgn.2 hgU
  set xB : Fin d.C.r → d.R := fun l => d.regularParameters (Sum.inl l) with hxB
  set uB : d.R := ⟨u, huU.1⟩ with huBdef
  have huB : IsUnit uB := (NormalAffineChart.isUnitIn_iff_isUnit uB).1 huU
  have hgB : d.g = ((uB * ∏ l, xB l ^ bn l : d.R) : K) := by
    rw [hgeq]; simp [uB, xB, monomial, TraceLocalData.regularParameters, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators, LogCoordinates.boundaryEquation]
  set φ := d.residueRingHom with hφ
  set bS : d.residuePoint := ∏ l ∈ Finset.univ.erase d.i, φ (xB l) with hbS
  have hbID : (bS : h.KH) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (traceDivisors h.F h.D h.O h.ρ) d.residuePoint := by
    show (bS : h.KH) ∈ d.residuePoint ∧ ∀ T ∈ ⋃ j, traceDivisors h.F h.D h.O h.ρ j, d.residuePoint ≤ T → (bS : h.KH) ∈ nonUnitsIn T
    refine ⟨bS.2, fun T hT hST => ?_⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hT
    obtain ⟨l, hli, hxO, hlT⟩ := exists_boundaryEquation_mem_nonUnits_of_traceDivisors h d.hRW d.hRO d.C d.hS rfl d.i d.hiff d.hcen hj hST
    have hlm : l ∈ Finset.univ.erase d.i := Finset.mem_erase.2 ⟨hli, Finset.mem_univ l⟩
    have e := (Finset.mul_prod_erase (Finset.univ.erase d.i) (fun l => φ (xB l)) hlm).symm
    rw [show bS = _ from e, MulMemClass.coe_mul]
    exact AdmissibleIdealPullback.mul_mem_nonUnitsIn hlT (hST (SetLike.coe_mem _))
  have hρg : d.residueBoundaryGenerator ∈ pullback h.FH.X h.FH.π d.residuePoint := by rw [hgen]; exact Submodule.subset_span rfl
  have ht : d.residueBoundaryGenerator * (bS : h.KH) ∈
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint :=
    Submodule.subset_span ⟨_, hρg, _, hbID, rfl⟩
  have hρgc : d.residueBoundaryGenerator = ((φ (uB * ∏ l, xB l ^ bn l) : d.residuePoint) : h.KH) := by
    show h.ρ ⟨d.g, d.boundaryGenerator_mem_component⟩ = h.ρ ⟨_, _⟩; congr 1; exact Subtype.ext hgB
  set tS : d.residuePoint := φ uB * (∏ l, φ (xB l) ^ bn l) * bS with htS
  have htc : (tS : h.KH) = d.residueBoundaryGenerator * (bS : h.KH) := by
    rw [hρgc, htS, map_mul, map_prod]; simp only [map_pow]; rfl
  have hP := prod_erase_mem_radical_of_pow_mem d.i (fun l => φ (xB l)) bn hbi (φ uB) tS (huB.map φ) 1
    (by rw [pow_one]; exact Ideal.mem_span_singleton_self _)
  obtain ⟨n, hn⟩ := hP
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hprod : ∏ k, d.residueOtherBoundaryEquation k = ((∏ l ∈ Finset.univ.erase d.i, φ (xB l) : d.residuePoint) : h.KH) := by
    rw [prod_erase_eq_prod_equiv d.i d.otherIndexEquiv]
    exact (map_prod (Subalgebra.val d.residuePoint) (fun k => φ (xB (d.otherIndexEquiv k))) Finset.univ).symm
  refine ⟨by rw [hprod]; exact SetLike.coe_mem _, n, ?_⟩
  rw [hprod, ← SubmonoidClass.coe_pow, ← hc, MulMemClass.coe_mul, htc]
  exact mem_spanIn_singleton_iff.2 ⟨c, c.2, rfl⟩ |> fun hm => Submodule.span_mono (Set.singleton_subset_iff.2 ht) hm

end TraceLocalData

variable (p)

theorem radicalBoundaryEqRadicalProd_of_boundarySubsetRadicalProd (hLe : BoundarySubsetRadicalProd.{u} p) : RadicalBoundaryEqRadicalProd.{u} p := by
  intro K _ _ _ h _ d hZ hSX hgen
  have hge := d.prod_residueBoundaryEquation_mem_radical hgen
  have hle := hLe K h d hZ hSX hgen
  have hsp : spanIn d.residuePoint (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint) =
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint :=
    ResidueMapLift.spanIn_spanIn d.residuePoint _
  ext f
  constructor
  · rintro ⟨hf, n, hn⟩
    rw [hsp] at hn
    obtain ⟨-, m, hm⟩ := hle hn
    exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩
  · rintro ⟨hf, n, hn⟩
    obtain ⟨-, m, hm⟩ := hge
    obtain ⟨c, hc, e⟩ := mem_spanIn_singleton_iff.1 hn
    refine ⟨hf, n * m, ?_⟩
    rw [pow_mul, e, mul_pow]
    have := Submodule.smul_mem
      (Submodule.span d.residuePoint (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ) d.residuePoint))
      (⟨c ^ m, d.residuePoint.pow_mem hc m⟩ : d.residuePoint) hm
    exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.TraceSnc

end
