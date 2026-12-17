import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialCoordinatesOfBoundaryDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

def IsLabelledSncCoordinates {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH] (T : Subalgebra k KH) [IsLocalRing T]
    {m : ℕ} (πT : T) (fT : Fin m → T) {r : ℕ} (e : Fin r → T) (τ : Fin r → Option (Fin m)) : Prop :=
  IsRegularLocalRing T ∧ IsPartOfRegularSystemOfParameters T e ∧ (∀ k k' i, τ k = some i → τ k' = some i → k = k') ∧
    πT ≠ 0 ∧ (∀ k, τ k = none → e k ∣ πT) ∧
    (∏ k ∈ Finset.univ.filter (fun k => τ k = none), e k) ∈ (Ideal.span {πT}).radical ∧
    ∀ i, fT i ≠ 0 ∧
      (∏ k ∈ Finset.univ.filter (fun k => τ k = none ∨ τ k = some i), e k) ∈ (Ideal.span {fT i}).radical ∧
      ∀ k, τ k = some i → e k ∣ fT i ∧ ¬ e k ^ 2 ∣ fT i

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularParameterSystemExtension

set_option maxHeartbeats 1000000 in
theorem exists_isBoundaryCoordinateDatum_of_isLabelledSncCoordinates {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH] (T : Subalgebra k KH)
    [IsLocalRing T] {m : ℕ} (πT : T) (fT : Fin m → T) {r : ℕ} (e : Fin r → T) (τ : Fin r → Option (Fin m))
    (hS : IsLabelledSncCoordinates T πT fT e τ) :
    ∃ (r' s : ℕ) (x : Fin r' → T) (y : Fin m → T) (σ : Fin s ↪ Fin m), IsBoundaryCoordinateDatum T πT fT x y σ := by
  classical
  obtain ⟨hreg, he, huniq, hπ0, heπ, hrad, hf⟩ := hS
  let Z := {k // τ k = none}
  let D := {k // (τ k).isSome}
  let eZ : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let idx : D → Fin m := fun d => (τ d.1).get d.2
  have hidx : ∀ d : D, τ d.1 = some (idx d) := fun d => (Option.some_get d.2).symm
  have hidx_inj : Function.Injective idx := fun d d' hdd => Subtype.ext (huniq _ _ _ (hidx d) (hdd ▸ hidx d'))
  let σ : Fin (Fintype.card D) ↪ Fin m := ⟨fun j => idx (eD.symm j), hidx_inj.comp eD.symm.injective⟩
  let x : Fin (Fintype.card Z) → T := fun l => e (eZ.symm l).1
  let y : Fin m → T := fun i => if hi : ∃ k, τ k = some i then e hi.choose else 1
  have hy_of : ∀ k i, τ k = some i → y i = e k := by
    intro k i hk
    have hi : ∃ k, τ k = some i := ⟨k, hk⟩
    simp only [y, dif_pos hi]
    rw [huniq _ _ _ hi.choose_spec hk]
  have hy_none : ∀ i, (¬ ∃ k, τ k = some i) → y i = 1 := fun i hi => by simp only [y, dif_neg hi]
  have hσ : ∀ j, y (σ j) = e (eD.symm j).1 := fun j => hy_of _ _ (hidx (eD.symm j))
  have hprodZ : ∏ l, x l = ∏ k ∈ Finset.univ.filter (fun k => τ k = none), e k := by
    rw [Finset.prod_subtype (p := fun k => τ k = none) (Finset.univ.filter (fun k => τ k = none))
      (fun k => by simp) (fun k => e k)]
    exact Equiv.prod_comp eZ.symm (fun z : Z => e z.1)
  have hcard : Fintype.card Z + Fintype.card D = r := by
    have h1 : Fintype.card D = Fintype.card {k // ¬ τ k = none} :=
      Fintype.card_congr (Equiv.subtypeEquivRight (fun k => by cases τ k <;> simp))
    have h2 := Fintype.card_subtype_compl (fun k => τ k = none)
    have h3 : Fintype.card {k // τ k = none} ≤ Fintype.card (Fin r) := Fintype.card_subtype_le _
    simp only [Fintype.card_fin] at h2 h3
    change Fintype.card {k // τ k = none} + Fintype.card D = r
    omega
  refine ⟨Fintype.card Z, Fintype.card D, x, y, σ, ?_, hreg, ?_, hπ0, fun l => heπ _ (eZ.symm l).2,
    hprodZ ▸ hrad, fun i => ?_⟩
  · intro i hi
    apply hy_none
    rintro ⟨k, hk⟩
    apply hi
    let d : D := ⟨k, by simp [hk]⟩
    refine ⟨eD d, ?_⟩
    show idx (eD.symm (eD d)) = i
    rw [eD.symm_apply_apply]
    have := hidx d
    rw [hk] at this
    exact (Option.some_injective _ this).symm
  · obtain ⟨n, t, ht⟩ := he
    refine ⟨n, t, isRegularParameterSystem_of_range_eq ht ?_ (by omega)⟩
    rw [range_append, range_append, range_append]
    congr 1
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : τ k = none
      · exact Or.inl ⟨eZ ⟨k, hk⟩, by simp [x]⟩
      · have hks : (τ k).isSome := by cases h : τ k <;> simp_all
        refine Or.inr ⟨eD ⟨k, hks⟩, ?_⟩
        simp only [Function.comp, hσ, Equiv.symm_apply_apply]
    · rintro (⟨l, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, (hσ j).symm⟩
  · obtain ⟨hf0, hfr, hfd⟩ := hf i
    have hfilt : ∏ k ∈ Finset.univ.filter (fun k => τ k = none ∨ τ k = some i), e k = (∏ l, x l) * y i := by
      rw [hprodZ]
      by_cases hi : ∃ k, τ k = some i
      · obtain ⟨k0, hk0⟩ := hi
        have hs : Finset.univ.filter (fun k => τ k = none ∨ τ k = some i) =
            insert k0 (Finset.univ.filter (fun k => τ k = none)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro (h | h)
            · exact Or.inr h
            · exact Or.inl (huniq _ _ _ h hk0)
          · rintro (rfl | h)
            · exact Or.inr hk0
            · exact Or.inl h
        have hk0n : k0 ∉ Finset.univ.filter (fun k => τ k = none) := by simp [hk0]
        rw [hs, Finset.prod_insert hk0n, hy_of k0 i hk0, mul_comm]
      · have hs : Finset.univ.filter (fun k => τ k = none ∨ τ k = some i) =
            Finset.univ.filter (fun k => τ k = none) :=
          Finset.filter_congr (fun k _ => ⟨fun h => h.resolve_right (fun h' => hi ⟨k, h'⟩), Or.inl⟩)
        rw [hs, hy_none i hi, mul_one]
    refine ⟨hf0, hfilt ▸ hfr, ?_, ?_⟩
    · by_cases hi : ∃ k, τ k = some i
      · obtain ⟨k0, hk0⟩ := hi
        rw [hy_of k0 i hk0]
        exact (hfd k0 hk0).1
      · rw [hy_none i hi]
        exact one_dvd _
    · rintro ⟨j, rfl⟩
      rw [hσ j]
      exact (hfd _ (hidx (eD.symm j))).2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

def ExistsLabelledSncCoordinates (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (h : ComponentSetting p K)
    [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH] (j0 MM : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) h.KH) (JJ : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K),
    BlowupHypotheses h j0 MM JJ → (∀ i j : Fin h.m, i ≠ j → Disjoint (h.D i.succ) (h.D j.succ)) →
    ∀ (c : ChartDatum p K h.m) (hc : IsAdaptedChartDatum h MM c), ∀ T ∈ normalizedBlowup h.FH.X j0,
      (1 : h.KH) ∉ pullback h.FH.X h.FH.π T → c.fractionChart ≤ h.O → IsLocalizationOf (residueSubalgebra h.O h.ρ c.fractionChart) T →
      ∀ [IsLocalRing T] (gT πT : T) (fT : Fin h.m → T),
      (gT : h.KH) = h.ρ ⟨c.g, hc.leO hc.unitGenerator_mem_chartRing⟩ → (πT : h.KH) = h.ρ ⟨c.π₀, hc.leO hc.πA⟩ →
      (∀ i, (fT i : h.KH) = h.ρ ⟨c.fs i, hc.leO (hc.fsA i)⟩) →
      pullback h.FH.X h.FH.π T = spanIn T {h.ρ ⟨c.π₀, hc.leO hc.πA⟩} → πT ≠ 0 → (∀ i, fT i ≠ 0) →
      ∃ (r : ℕ) (e : Fin r → T) (τ : Fin r → Option (Fin h.m)), IsLabelledSncCoordinates T πT fT e τ

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
