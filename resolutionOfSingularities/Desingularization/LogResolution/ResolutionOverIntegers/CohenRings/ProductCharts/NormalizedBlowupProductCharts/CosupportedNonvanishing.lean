import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupCenterExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.NonUnitsIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.LocalSubalgebras
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace NormalizedBlowupClosedUnitBall
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spec_of_le {X : PointSpace k K} (hX : IsNormalVariety X) {A : Subalgebra k K} (hAX : spec A ⊆ X)
    {R' : Subalgebra k K} (hR' : R' ∈ X) (hAR : A ≤ R') : R' ∈ spec A := by
  obtain ⟨⟨s, -, -, -, hXs⟩, hsep⟩ := hX
  have hR'2 := hR'
  rw [hXs] at hR'2
  simp only [Set.mem_iUnion] at hR'2
  obtain ⟨A₁, -, q₁, hq₁, rfl⟩ := hR'2
  have := LiftConstOnBlowupTransfer.nonUnitsIdeal_isPrime hq₁
  let q : Ideal A := (LiftConstOnBlowupTransfer.nonUnitsIdeal hq₁).comap (Subalgebra.inclusion hAR)
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hqmem : ∀ a : A, a ∈ q ↔ (a : K) ∈ nonUnitsIn (localizationAt A₁ q₁) := fun a => Iff.rfl
  have hU : ∀ b : A, b ∉ q → IsUnitIn (localizationAt A₁ q₁) (b : K) := fun b hb =>
    LiftConstOnBlowupTransfer.isUnitIn_of_not_mem_nonUnitsIn (hAR b.2) (by rw [← hqmem]; exact hb)
  have hle : localizationAt A q ≤ localizationAt A₁ q₁ := by
    rw [localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAR hx
    · exact (hU b hb).2.2
  obtain ⟨O, hOv, dO⟩ := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.exists_valuation_dominates (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.isLocalSubalgebra_localizationAt hq₁)
  have dO' : Dominates O (localizationAt A q) := by
    refine ⟨hle.trans dO.1, ?_⟩
    rintro f ⟨hf, hfu⟩
    apply dO.2
    refine ⟨hle hf, fun hu => hfu ?_⟩
    obtain ⟨a, b, hb, rfl⟩ := (HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.mem_localizationAt_iff hq).1 hf
    have hb0 : (b : K) ≠ 0 := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.coe_ne_zero_of_notMem hb
    have hau : IsUnitIn (localizationAt A₁ q₁) (a : K) := by
      have := LiftConstOnBlowupTransfer.isUnitIn_mul hu (hU b hb)
      rwa [div_mul_cancel₀ _ hb0] at this
    have ha : a ∉ q := by rw [hqmem]; exact fun h => h.2 hau
    exact HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.isUnitIn_localizationAt_div hq ha hb
  have e := hsep (localizationAt A q) (hAX ⟨q, hq, rfl⟩) (localizationAt A₁ q₁) hR' O hOv dO' dO
  exact ⟨q, hq, e.symm⟩

lemma toFun_eq_zero_of_mem_spanIn (w : LocalSeminorm k K) {R : Subalgebra k K} (hR : R ≤ w.R) {S : Set K} (hS : S ⊆ w.R)
    (h0 : ∀ s ∈ S, w.v s = 0) {f : K} (hf : f ∈ spanIn R S) : f ∈ w.R ∧ w.v f = 0 := by
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, h0 x hx⟩
  | zero => exact ⟨w.R.zero_mem, toFun_zero w⟩
  | add x y _ _ hx hy =>
    refine ⟨w.R.add_mem hx.1 hy.1, le_antisymm ?_ (w.nonneg _)⟩
    have := w.add x hx.1 y hy.1
    rw [hx.2, hy.2, max_self] at this; exact this
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e]
    refine ⟨w.R.mul_mem (hR r.2) hx.1, ?_⟩
    rw [w.mul _ (hR r.2) _ hx.1, hx.2, mul_zero]

theorem exists_toFun_ne_zero_of_isCosupportedIn {j : ℕ} (F : EquivariantBoundaryVariety k K j) {V : PointSpace k K} {J I : IdealSheaf k K} (hVW : V ⊆ normalizedBlowup F.X J)
    (hcos : IsCosupportedIn V I (pullback F.X F.π)) (w : LocalSeminorm k K) (hwX : w.R ∈ F.X) (hw1 : (1 : K) ∈ F.π w.R)
    {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (hc : w.IsCentredAt R₀) {S : Set K} (hSR : S ⊆ R₀)
    (hI : I R₀ = spanIn R₀ S) : ∃ s ∈ S, w.v s ≠ 0 := by
  obtain ⟨R, hRX, -, -, -, -, -, -, dR⟩ := hVW hR₀
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := F.var
  have hRX' := hRX
  rw [hXs] at hRX'
  simp only [Set.mem_iUnion] at hRX'
  obtain ⟨A, hAs, hRA⟩ := hRX'
  have hAX : spec A ⊆ F.X := by
    rw [hXs]; intro x hx; simp only [Set.mem_iUnion]; exact ⟨A, hAs, hx⟩
  obtain ⟨T, -, hTA, -, hπT⟩ := F.idl A (hch A hAs) hAX
  obtain ⟨q, hq, rfl⟩ := hRA
  have hAR : A ≤ localizationAt A q := HasUntiltCenterOfBlowupPointOfFrobeniusLiftBase.le_localizationAt A q
  have hAw : A ≤ w.R := hAR.trans (dR.1.trans hc.1)
  have hwA : w.R ∈ spec A := mem_spec_of_le F.var hAX hwX hAw
  have h1 := hw1
  rw [hπT _ hwA] at h1
  have ht : ∃ t ∈ T, w.v t ≠ 0 := by
    by_contra hno
    push Not at hno
    have := (toFun_eq_zero_of_mem_spanIn w le_rfl (fun t ht => hAw (hTA ht)) hno h1).2
    rw [w.one] at this; norm_num at this
  obtain ⟨t, htT, htv⟩ := ht
  have htπ : t ∈ pullback F.X F.π R₀ := by
    unfold pullback spanIn
    refine Submodule.subset_span ⟨localizationAt A q, hRX, dR, ?_⟩
    rw [hπT _ ⟨q, hq, rfl⟩]; exact Submodule.subset_span htT
  obtain ⟨-, n, hn⟩ := hcos R₀ hR₀ htπ
  by_contra hno
  push Not at hno
  have hSw : S ⊆ w.R := fun s hs => hc.1 (hSR hs)
  have hIw : ∀ f ∈ I R₀, f ∈ w.R ∧ w.v f = 0 := fun f hf => by
    rw [hI] at hf; exact toFun_eq_zero_of_mem_spanIn w hc.1 hSw hno hf
  have h2 := (toFun_eq_zero_of_mem_spanIn w hc.1 (fun f hf => (hIw f hf).1) (fun f hf => (hIw f hf).2) hn).2
  rw [toFun_pow w (hAw (hTA htT))] at h2
  exact htv (pow_eq_zero_iff'.mp h2).1

end NormalizedBlowupClosedUnitBall
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
