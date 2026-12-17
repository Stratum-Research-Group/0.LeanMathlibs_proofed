import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open scoped Pointwise

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ContractionMaxIdealEqSpanMonomial : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), R ∈ h.Wa → R ≤ h.O → h.OffOtherComponents R →
    (1 : K) ∉ pullback h.F.X h.F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R →
    ∃ y ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R, ∀ x : K, (x ∈ R ∧ x ∈ nonUnitsIn h.O) ↔ x ∈ spanIn R {y}

def BoundaryMonomialLifts : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (R : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), R ∈ h.Wa → R ≤ h.O → h.OffOtherComponents R →
    (1 : K) ∉ pullback h.F.X h.F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback h.F.X h.F.π) h.D R → IsPrincipalAt (pullback h.F.X h.F.π) R →
    ∀ mb ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ)) (residueSubalgebra h.O h.ρ R),
      ∃ m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R, ∃ hm : m ∈ h.O, h.ρ ⟨m, hm⟩ = mb

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

noncomputable def productSpanOverNormalization (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :
    Submodule (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) h.KH :=
  Submodule.span (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization S) {x | ∃ a ∈ h.boundaryIdealOnClosure S, ∃ c ∈ conductor S, ∃ y ∈ normalizationPushforward h.FH.X MM S, x = a * c * y}

theorem blowupCenterIdeal_eq_productSpanOverNormalization (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :
    h.blowupCenterIdeal MM S = (productSpanOverNormalization h MM S : Set h.KH) := rfl

theorem spanIn_blowupCenterIdeal_subset (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :
    spanIn S (h.blowupCenterIdeal MM S) ⊆ h.blowupCenterIdeal MM S := by
  rw [blowupCenterIdeal_eq_productSpanOverNormalization]; exact spanIn_spanIn_normalization_subset S _

theorem zero_mem_blowupCenterIdeal (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) :
    (0 : h.KH) ∈ h.blowupCenterIdeal MM S := by
  rw [blowupCenterIdeal_eq_productSpanOverNormalization]; exact zero_mem _

theorem add_mem_blowupCenterIdeal (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) {a b : h.KH}
    (ha : a ∈ h.blowupCenterIdeal MM S) (hb : b ∈ h.blowupCenterIdeal MM S) : a + b ∈ h.blowupCenterIdeal MM S := by
  rw [blowupCenterIdeal_eq_productSpanOverNormalization] at *; exact add_mem ha hb

theorem mul_mem_blowupCenterIdeal (h : ComponentSetting p K) (MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (S : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) {s v : h.KH}
    (hs : s ∈ S) (hv : v ∈ h.blowupCenterIdeal MM S) : s * v ∈ h.blowupCenterIdeal MM S := by
  apply spanIn_blowupCenterIdeal_subset
  have := Submodule.smul_mem (Submodule.span S (h.blowupCenterIdeal MM S)) (⟨s, hs⟩ : S) (Submodule.subset_span hv)
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonomialBlowupCenter

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

theorem monomialComponentIdealOfMonomialTrace_of_boundaryMonomialLifts (hK : ContractionMaxIdealEqSpanMonomial.{u} p) (hL : BoundaryMonomialLifts.{u} p) : MonomialComponentIdealOfMonomialTrace.{u} p := by
  intro K _ _ _ h _ MM JJ N e hN hsnc hprin hJJ hmono hcos1 _hcos2 R hRN hoff
  have hRW : R ∈ h.Wa := hN.1 hRN
  have h1 : (1 : K) ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R := one_mem_boundaryMonoid (boundaryIdealWithDivisors_subset h.F h.D R)
  have hKK := idealMul_powAddDivisorIdeal_eq JJ (h.D 0) e R
  have hmemJJ : ∀ x : K, x ∈ JJ R ↔
      ∃ hx : x ∈ R, ∀ hO : R ≤ h.O, h.ρ ⟨x, hO hx⟩ ∈ h.blowupCenterIdeal MM (residueSubalgebra h.O h.ρ R) := by
    intro x; rw [hJJ R hRW hoff]; rfl
  have hone : Submodule.span R (R : Set K) = 1 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (fun x hx => Submodule.mem_one.2 ⟨⟨x, hx⟩, rfl⟩)
    · rw [Submodule.one_eq_span]; exact Submodule.span_mono (by simp)
  have hIDle : Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R) ≤ 1 :=
    Submodule.span_le.2 (fun x hx => Submodule.mem_one.2 ⟨⟨x, hx.1⟩, rfl⟩)
  have caseA : JJ R = (R : Set K) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsMonomialAt (pullback h.F.X h.F.π) h.D (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e)) R ∧
      pullback h.F.X h.F.π R ⊆ radicalIn R (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R) := by
    intro hA
    have hM : idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R = ((1 : Submodule R K) : Set K) := by
      rw [hKK, hA, hone, one_pow, sup_eq_left.2 hIDle, one_mul]
    refine ⟨isMonomialIdealAt_of_isMonomiallyGenerated (IsMonomiallyGenerated.one h1) hM, fun f hf => ⟨pullback_boundaryIdeal_subset h.F R hf, 1, ?_⟩⟩
    rw [pow_one, hM]
    exact Submodule.subset_span (Submodule.mem_one.2 ⟨⟨f, pullback_boundaryIdeal_subset h.F R hf⟩, rfl⟩)
  by_cases hRO : R ≤ h.O
  swap
  · apply caseA
    ext x; rw [hmemJJ]
    exact ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, fun hO => absurd hO hRO⟩⟩
  set S := residueSubalgebra h.O h.ρ R with hS
  have hSHa : S ∈ h.closure := residueSubalgebra_mem_closure h hN hRN hRO
  have hρS : ∀ x (hx : x ∈ R), h.ρ ⟨x, hRO hx⟩ ∈ S := fun x hx =>
    Subalgebra.mem_map.2 ⟨⟨x, hRO hx⟩, hx, rfl⟩
  have hpow : ∀ f ∈ pullback h.F.X h.F.π R, ∃ n, f ^ n ∈ JJ R := by
    intro f hf
    have hfR := pullback_boundaryIdeal_subset h.F R hf
    obtain ⟨-, n, hn⟩ := hcos1 S hSHa (residueMap_mem_boundaryIdealOnClosure h hRW hRO hf (hRO hfR))
    refine ⟨n, (hmemJJ _).2 ⟨R.pow_mem hfR n, fun hO => ?_⟩⟩
    have e1 : (⟨f ^ n, hO (R.pow_mem hfR n)⟩ : h.O) = (⟨f, hRO hfR⟩ : h.O) ^ n := Subtype.ext (by simp)
    rw [e1, map_pow]; exact spanIn_blowupCenterIdeal_subset h MM S hn
  have hrad : pullback h.F.X h.F.π R ⊆ radicalIn R (idealMul JJ (powAddDivisorIdeal JJ (h.D 0) e) R) := by
    intro f hf
    obtain ⟨n, hn⟩ := hpow f hf
    refine ⟨pullback_boundaryIdeal_subset h.F R hf, n + n * e, ?_⟩
    rw [hKK]
    apply Submodule.subset_span
    rw [pow_add, pow_mul]
    exact Submodule.mul_mem_mul (Submodule.subset_span hn)
      (Submodule.mem_sup_left (Submodule.pow_mem_pow _ (Submodule.subset_span hn) e))
  by_cases hZ : (1 : K) ∈ pullback h.F.X h.F.π R
  · apply caseA
    obtain ⟨n, hn⟩ := hpow 1 hZ
    rw [one_pow] at hn
    obtain ⟨_hx1, hn1⟩ := (hmemJJ 1).1 hn
    have hj1 : h.ρ 1 ∈ h.blowupCenterIdeal MM S := hn1 hRO
    rw [map_one] at hj1
    ext x; rw [hmemJJ]
    refine ⟨fun ⟨hx, _⟩ => hx, fun hx => ⟨hx, fun hO => ?_⟩⟩
    have := mul_mem_blowupCenterIdeal h MM S (hρS x hx) hj1
    rw [mul_one] at this
    exact this
  have hsncR := hsnc R hRN hZ
  obtain ⟨y, hyM, hy⟩ := hK K h R hRW hRO hoff hZ hsncR
  have hlift := hL K h R hRW hRO hoff hZ hsncR (hprin R hRN)
  have hyR : y ∈ R := hyM.1
  have hker0 : ∀ x (hx : x ∈ R), h.ρ ⟨x, hRO hx⟩ = 0 ↔ x ∈ spanIn R {y} := by
    intro x hx
    rw [h.res.2 ⟨x, hRO hx⟩, ← hy x]
    exact ⟨fun hn => ⟨hx, show x ∈ h.O ∧ ¬ IsUnitIn h.O x from ⟨hRO hx, hn⟩⟩,
      fun hh => (show x ∈ h.O ∧ ¬ IsUnitIn h.O x from hh.2).2⟩
  have hy0 : h.ρ ⟨y, hRO hyR⟩ = 0 := (hker0 y hyR).2 (Submodule.subset_span rfl)
  let G : Set K := {m | m ∈ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R ∧
    ∃ hm : m ∈ h.O, h.ρ ⟨m, hm⟩ ∈ h.blowupCenterIdeal MM S}
  have hInsertSubsetBoundary : insert y G ⊆ boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R :=
    Set.insert_subset hyM (fun m hm => hm.1)
  have hJJspan : ∀ T ⊆ JJ R, spanIn R T ⊆ JJ R := by
    intro T hT z hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hT hx
    | zero =>
      refine (hmemJJ 0).2 ⟨R.zero_mem, fun hO => ?_⟩
      have : h.ρ 0 ∈ h.blowupCenterIdeal MM S := by rw [map_zero]; exact zero_mem_blowupCenterIdeal h MM S
      exact this
    | add x z _ _ hx hz =>
      obtain ⟨hxR, hxj⟩ := (hmemJJ x).1 hx
      obtain ⟨hzR, hzj⟩ := (hmemJJ z).1 hz
      refine (hmemJJ _).2 ⟨R.add_mem hxR hzR, fun hO => ?_⟩
      have : h.ρ (⟨x, hO hxR⟩ + ⟨z, hO hzR⟩) ∈ h.blowupCenterIdeal MM S := by
        rw [map_add]; exact add_mem_blowupCenterIdeal h MM S (hxj hO) (hzj hO)
      exact this
    | smul r x _ hx =>
      obtain ⟨hxR, hxj⟩ := (hmemJJ x).1 hx
      refine (hmemJJ _).2 ⟨R.mul_mem r.2 hxR, fun hO => ?_⟩
      have : h.ρ (⟨r, hO r.2⟩ * ⟨x, hO hxR⟩) ∈ h.blowupCenterIdeal MM S := by
        rw [map_mul]; exact mul_mem_blowupCenterIdeal h MM S (hρS r r.2) (hxj hO)
      exact this
  have hGJ : insert y G ⊆ JJ R := by
    intro x hx
    rcases hx with hx | ⟨hxM, hxO, hxj⟩
    · rw [hx]
      refine (hmemJJ _).2 ⟨hyR, fun hO => ?_⟩
      have : h.ρ ⟨y, hO hyR⟩ = 0 := hy0
      rw [this]; exact zero_mem_blowupCenterIdeal h MM S
    · exact (hmemJJ _).2 ⟨hxM.1, fun hO => hxj⟩
  have hlift2 : ∀ z ∈ spanIn S (h.blowupCenterIdeal MM S ∩
      boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ)) S),
      ∃ x ∈ spanIn R G, ∃ hx : x ∈ h.O, h.ρ ⟨x, hx⟩ = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, hmM, hmO, hmz⟩ := hlift z hz.2
      exact ⟨m, Submodule.subset_span ⟨hmM, hmO, hmz ▸ hz.1⟩, hmO, hmz⟩
    | zero => exact ⟨0, zero_mem _, h.O.zero_mem, map_zero h.ρ⟩
    | add z w _ _ hz hw =>
      obtain ⟨x, hx, hxO, rfl⟩ := hz
      obtain ⟨x', hx', hxO', rfl⟩ := hw
      exact ⟨x + x', add_mem hx hx', h.O.add_mem hxO hxO', map_add h.ρ ⟨x, hxO⟩ ⟨x', hxO'⟩⟩
    | smul s z _ hz =>
      obtain ⟨x, hx, hxO, rfl⟩ := hz
      obtain ⟨r, hr, hrs⟩ := Subalgebra.mem_map.1 s.2
      refine ⟨(r : K) * x, ?_, h.O.mul_mem r.2 hxO, ?_⟩
      · have := Submodule.smul_mem (Submodule.span R G) (⟨(r : K), hr⟩ : R) hx
        exact this
      · show h.ρ (r * ⟨x, hxO⟩) = (s : h.KH) * h.ρ ⟨x, hxO⟩
        rw [map_mul, hrs]
  have hmS : h.blowupCenterIdeal MM S = spanIn S (h.blowupCenterIdeal MM S ∩
      boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.FH.X h.FH.π) (traceDivisors h.F h.D h.O h.ρ)) S) := hmono S ⟨R, hRN, hRO, rfl⟩
  have hJeq : JJ R = ((Submodule.span R (insert y G) : Submodule R K) : Set K) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨hxR, hxj⟩ := (hmemJJ x).1 hx
      have hz := hxj hRO
      rw [hmS] at hz
      obtain ⟨x', hx', hx'O, hx'z⟩ := hlift2 _ hz
      have hx'R : x' ∈ R := spanIn_subset (by intro m hm; exact hm.1.1) hx'
      have hd : x - x' ∈ spanIn R {y} := (hker0 (x - x') (R.sub_mem hxR hx'R)).1 (by
        have : h.ρ (⟨x, hRO hxR⟩ - ⟨x', hRO hx'R⟩) = 0 := by rw [map_sub, hx'z, sub_self]
        exact this)
      have e2 : x = x' + (x - x') := by ring
      rw [e2]
      exact add_mem (Submodule.span_mono (Set.subset_insert _ _) hx')
        (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) hd)
    · exact hJJspan _ hGJ
  have hIDiv : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R = spanIn R {y} := by
    ext x
    rw [← hy x]
    constructor
    · intro hx; exact ⟨hx.1, hx.2 h.O h.hO hRO⟩
    · rintro ⟨hxR, hxO⟩
      refine ⟨hxR, fun O' hO' hRO' => ?_⟩
      by_cases hne : O' = h.O
      · rw [hne]; exact hxO
      · exact absurd hRO' (hoff O' hO' hne)
  have hX : IsMonomiallyGenerated (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R (Submodule.span R (JJ R)) :=
    ⟨insert y G, hInsertSubsetBoundary, by rw [hJeq, Submodule.span_eq]⟩
  have hY : IsMonomiallyGenerated (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback h.F.X h.F.π) h.D) R (Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (h.D 0) R)) :=
    ⟨{y}, Set.singleton_subset_iff.2 hyM, by rw [hIDiv]; exact Submodule.span_eq _⟩
  exact ⟨isMonomialIdealAt_of_isMonomiallyGenerated (hX.mul ((hX.pow h1 e).sup hY)) hKK, hrad⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.NormalizedBlowupProperties
