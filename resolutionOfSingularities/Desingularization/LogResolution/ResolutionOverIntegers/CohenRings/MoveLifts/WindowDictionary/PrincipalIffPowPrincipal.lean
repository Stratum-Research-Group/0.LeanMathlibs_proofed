import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrincipalityConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialAfterLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace PrincipalRadical
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def spanIdeal (R : Subalgebra k K) (m : K) : Ideal R := (Submodule.span R {m}).comap (Algebra.linearMap R K)

theorem mem_principalIdeal_iff {R : Subalgebra k K} {m : K} (x : R) : x ∈ spanIdeal R m ↔ (x : K) ∈ spanIn R {m} := Iff.rfl

theorem mem_rad_singleton_iff {R : Subalgebra k K} {m f : K} : f ∈ radicalIn R {m} ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (spanIdeal R m).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_principalIdeal_iff]; simpa using hn⟩
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_principalIdeal_iff] at hn; simpa using hn⟩

theorem spanIn_rad_singleton_subset (R : Subalgebra k K) (m : K) : spanIn R (radicalIn R {m}) ⊆ radicalIn R {m} := by
  intro f hf
  change f ∈ Submodule.span R (radicalIn R {m}) at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact mem_rad_singleton_iff.2 ⟨R.zero_mem, by
      have : ((⟨0, R.zero_mem⟩ : R)) = 0 := rfl
      rw [this]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
      obtain ⟨hx', hx''⟩ := mem_rad_singleton_iff.1 hx
      obtain ⟨hy', hy''⟩ := mem_rad_singleton_iff.1 hy
      exact mem_rad_singleton_iff.2 ⟨R.add_mem hx' hy', by
        have : (⟨x + y, R.add_mem hx' hy'⟩ : R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [this]; exact Ideal.add_mem _ hx'' hy''⟩
  | smul a x _ hx =>
      obtain ⟨hx', hx''⟩ := mem_rad_singleton_iff.1 hx
      have hm : a • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx'
      exact mem_rad_singleton_iff.2 ⟨hm, by
        have : (⟨a • x, hm⟩ : R) = a * ⟨x, hx'⟩ := by ext; simp [Subalgebra.smul_def]
        rw [this]; exact Ideal.mul_mem_left _ _ hx''⟩

end PrincipalRadical

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
theorem principal_of_valuativeCriterion (k : Type u) [CommRing k] (hV : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hv : ValuativeCriterion k) :
    PrincipalOfNormPowEq k := by
  intro K _ _ _ W J R m D hWv hJ hRW hmR hm0 hD hnorm
  have hPR : IsChartPoint R := isChartPoint_of_mem hV hWv hRW
  have hWW : IsOpenSubspace W W := isOpenSubspace_self hV hWv
  obtain ⟨hJR, hJspan, T0, hT0fin, ⟨f0, hf0T, hf0⟩, hT0⟩ := hi.at_pt hWW hJ hRW
  have hT0R : T0 ⊆ R := fun x hx => hJR (hT0 ▸ subset_spanIn T0 hx)
  have hT0n : T0.Nonempty := ⟨f0, hf0T⟩
  have hN : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → ∀ f ∈ J R, w.v f ^ D ≤ w.v m := by
    intro w hw hc f hf
    rw [← hnorm w hw hc]
    exact pow_le_pow_left₀ (w.nonneg f) ((idealNorm_eq_toFun_and_le hp hWv subset_rfl hRW hc hT0fin hT0n hT0R hT0).2 f hf) D
  have hB : ∀ g ∈ J R, g ^ D / m ∈ R := by
    intro g hg
    rw [hv.mem hPR]
    intro w hw hc
    rw [toFun_div w hw _ hm0, toFun_pow w hw, div_le_one (toFun_pos w hw hm0)]
    exact hN w hw hc g hg
  obtain ⟨w0, hw0, hc0⟩ := hv.ex hPR
  obtain ⟨g, hgT, hg⟩ := (idealNorm_eq_toFun_and_le hp hWv subset_rfl hRW hc0 hT0fin hT0n hT0R hT0).1
  have hgJ : g ∈ J R := hT0 ▸ subset_spanIn T0 hgT
  have hgm := hB g hgJ
  have hvg : w0.v g ^ D = w0.v m := by rw [← hg]; exact hnorm w0 hw0 hc0
  have hu : IsUnitIn R (g ^ D / m) := by
    by_contra hnu
    have h2 : w0.v (g ^ D / m) < 1 := ((hc0.2 _ hgm).2).2 hnu
    rw [toFun_div w0 hw0 _ hm0, toFun_pow w0 hw0, hvg, div_self (toFun_ne_zero w0 hw0 hm0)] at h2
    exact lt_irrefl _ h2
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hu.2.1
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hD), zero_div]
  have hgv : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → w.v g ^ D = w.v m := by
    intro w hw hc
    have h1 : w.v (g ^ D / m) = 1 := by
      obtain ⟨hle, hlt⟩ := hc.2 _ hu.1
      exact le_antisymm hle (not_lt.mp fun h => hlt.mp h hu)
    rw [toFun_div w hw _ hm0, toFun_pow w hw, div_eq_one_iff_eq (toFun_ne_zero w hw hm0)] at h1
    exact h1
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · intro h hh
    rw [mem_spanIn_singleton]
    refine ⟨h / g, ?_, (div_mul_cancel₀ h hg0).symm⟩
    rw [hv.mem hPR]
    intro w hw hc
    rw [toFun_div w hw _ hg0, div_le_one (toFun_pos w hw hg0)]
    have h3 := hN w hw hc h hh
    rw [← hgv w hw hc] at h3
    exact (pow_le_pow_iff_left₀ (w.nonneg h) (w.nonneg g) (Nat.pos_iff_ne_zero.mp hD)).mp h3
  · rw [← hJspan]
    exact spanIn_mono (Set.singleton_subset_iff.mpr hgJ)

end

namespace NormalizedBlowupLocality
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isOpenSubspace_self {X : PointSpace k K} (h : IsNormalVariety X) : IsOpenSubspace X X := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := h
  refine ⟨le_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨B, hB, hRB⟩ := hR'
  refine ⟨B, hch B hB, hRB, ?_⟩
  rw [hX]; exact Set.subset_biUnion_of_mem hB

theorem isLocalSubalgebra_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) : IsLocalSubalgebra R := by
  obtain ⟨_, _, _, _, _, A, _, ⟨p, hp, rfl⟩, _⟩ := h
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hp

theorem isLocalSubalgebra_of_isNormalVariety {W : PointSpace k K} (h : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨⟨s, -, -, -, hW⟩, -⟩ := h
  rw [hW] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, -, p, hp, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hp

theorem exists_dominates_of_mem_normalizedBlowup {W : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup W J) :
    ∃ R₁ ∈ W, Dominates R R₁ := by
  obtain ⟨R₁, h1, _, _, _, _, _, _, hd⟩ := h
  exact ⟨R₁, h1, hd⟩

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (g : K) : g ∈ spanIn R {g} :=
  Submodule.subset_span (Set.mem_singleton g)

end NormalizedBlowupLocality

theorem normPullback_of_idealSheafProperties (k : Type u) [CommRing k] (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) : IdealNormPullbackEq k := by
  intro K _ _ _ O' J L R hO hJ hL hR
  have hv := hN.var hO hJ
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup O' J) O' := hv.2.1.1
  refine ⟨⟨(hI.pull_idl hO (NormalizedBlowupLocality.isOpenSubspace_self hv.1) hOv hL).1, hv.1⟩, fun w hw => ?_⟩
  exact hP.norm_pull hO hv.1 hOv hL ⟨R, hR, hw⟩

theorem normGenerated_of_idealSheafProperties (k : Type u) [CommRing k] (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) : IdealNormEqGeneratorNorm k := by
  intro K _ _ _ O' J L R g w hO hJ hL hR hg hw
  obtain ⟨⟨hpl, hnv⟩, hn⟩ := normPullback_of_idealSheafProperties k hI hN hP K O' J L R hO hJ hL hR
  rw [← hn w hw]
  have hsub := (hI.at_pt (NormalizedBlowupLocality.isOpenSubspace_self hnv) hpl hR).1
  have hgR : g ∈ R := hsub (by rw [hg]; exact NormalizedBlowupLocality.mem_spanIn_singleton_self R g)
  obtain ⟨⟨g', hg', he⟩, -⟩ := hP.norm hnv hR hw (Set.finite_singleton g) (Set.singleton_nonempty g)
    (Set.singleton_subset_iff.2 hgR) hg
  rw [Set.mem_singleton_iff] at hg'
  rw [he, hg']

theorem cosupportGenerated_of_varietyProperties (k : Type u) [CommRing k] (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) :
    GeneratorRadicalContainsBoundary k := by
  intro K _ _ _ X O' J L π R g hX hOX hJ hL hR hc hg
  obtain ⟨R₁, hR₁, hd⟩ := NormalizedBlowupLocality.exists_dominates_of_mem_normalizedBlowup hR
  have hO : IsNormalVariety O' := hV.openVar K O' X hX hOX ⟨R₁, hR₁⟩
  obtain ⟨⟨hpl, hnv⟩, -⟩ := normPullback_of_idealSheafProperties k hI hN hP K O' J L R hO hJ hL hR
  have hlocR := NormalizedBlowupLocality.isLocalSubalgebra_of_mem_normalizedBlowup hR
  have hpa : pullback O' L R = spanIn R (L R₁) := hI.pull_at hO hR₁ hlocR hd
  have hsub := (hI.at_pt (NormalizedBlowupLocality.isOpenSubspace_self hnv) hpl hR).1
  have hgR : g ∈ R := hsub (by rw [hg]; exact NormalizedBlowupLocality.mem_spanIn_singleton_self R g)
  refine ⟨hgR, ?_, ?_⟩
  · rintro rfl
    obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt (NormalizedBlowupLocality.isOpenSubspace_self hO) hL hR₁
    have hf : f ∈ L R₁ := by rw [hT]; exact Submodule.subset_span hfT
    have h2 : f ∈ pullback O' L R := by rw [hpa]; exact Submodule.subset_span hf
    rw [hg] at h2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
    exact hf0 (by rw [← ha, smul_zero])
  · have hR₁X : R₁ ∈ X := hOX.1 hR₁
    have hlocR₁ : IsLocalSubalgebra R₁ := NormalizedBlowupLocality.isLocalSubalgebra_of_isNormalVariety hO hR₁
    have hpX : pullback X π R = spanIn R (π R₁) := hI.pull_at hX hR₁X hlocR hd
    have hpX1 : pullback X π R₁ = spanIn R₁ (π R₁) := hI.pull_at hX hR₁X hlocR₁ ⟨le_rfl, fun _ h => h⟩
    have hπ : π R₁ ⊆ radicalIn R {g} := by
      intro f hf
      have h1 : f ∈ radicalIn R₁ (L R₁) := hc R₁ hR₁ (by rw [hpX1]; exact Submodule.subset_span hf)
      obtain ⟨hfR, n, hn⟩ := h1
      refine ⟨hd.1 hfR, n, ?_⟩
      rw [← hg, hpa]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.spanIn_mono hd.1 subset_rfl hn
    rw [hpX]
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor.spanIn_mono le_rfl hπ).trans (PrincipalRadical.spanIn_rad_singleton_subset R g)

namespace PrincipalPowers
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem span_span_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (X : Set K) :
    Submodule.span R (Submodule.span R₀ X : Set K) = Submodule.span R X := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact (Submodule.span R X).zero_mem
    | add y z _ _ hy hz => exact (Submodule.span R X).add_mem hy hz
    | smul a y _ hy =>
      have e : a • y = (⟨(a : K), h a.2⟩ : R) • y := rfl
      rw [e]; exact (Submodule.span R X).smul_mem _ hy
  · exact Submodule.span_mono Submodule.subset_span

theorem span_pow_span_of_le {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (X : Set K) (D : ℕ) :
    Submodule.span R (((Submodule.span R₀ X) ^ D : Submodule R₀ K) : Set K) = (Submodule.span R X) ^ D := by
  rw [Submodule.span_pow, span_span_of_le h, Submodule.span_pow]

theorem exists_eq_spanIn_singleton_iff_pow [FaithfulSMul k K] (hB : ChartAxioms k) {R : Subalgebra k K} (hloc : IsLocalSubalgebra R) (I : Submodule R K)
    {D : ℕ} (hD : 1 ≤ D) :
    (∃ g, (I : Set K) = spanIn R {g}) ↔ ∃ g, ((I ^ D : Submodule R K) : Set K) = spanIn R {g} := by
  constructor
  · rintro ⟨g, hg⟩
    have hI : I = Submodule.span R {g} := SetLike.coe_injective hg
    refine ⟨g ^ D, ?_⟩
    show _ = ((Submodule.span R {g ^ D} : Submodule R K) : Set K)
    rw [hI, Submodule.span_pow, Set.singleton_pow]
  · rintro ⟨h, hh⟩
    have hh' : I ^ D = Submodule.span R {h} := SetLike.coe_injective hh
    by_cases h0 : h = 0
    · refine ⟨0, ?_⟩
      show _ = ((Submodule.span R {(0 : K)} : Submodule R K) : Set K)
      rw [Submodule.span_singleton_eq_bot.mpr rfl]
      congr 1
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      by_contra hne
      have hp := Submodule.pow_mem_pow I hx D
      rw [hh', h0, Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hp
      exact pow_ne_zero _ hne hp
    · have hm : I * I ^ (D - 1) = Submodule.span R {h} := by
        rw [← pow_succ', Nat.sub_add_cancel hD, hh']
      obtain ⟨a, _, ha⟩ := hB.princ_factor hloc h0 hm
      exact ⟨a, by rw [ha]; rfl⟩

theorem exists_pullback_eq_and_pullback_idealPow_eq [FaithfulSMul k K] (hV : VarietyProperties k) {O' : PointSpace k K} (L : IdealSheaf k K) {R : Subalgebra k K} (D : ℕ)
    (hO' : IsNormalVariety O') (hloc : IsLocalSubalgebra R) (hD : 1 ≤ D) :
    ∃ I : Submodule R K, pullback O' L R = (I : Set K) ∧
      pullback O' (idealPow L D) R = ((I ^ D : Submodule R K) : Set K) := by
  by_cases hex : ∃ R₀ ∈ O', Dominates R R₀
  · obtain ⟨R₀, h0, hd0⟩ := hex
    have key : ∀ M : IdealSheaf k K, {f | ∃ R₁ ∈ O', Dominates R R₁ ∧ f ∈ M R₁} = M R₀ := by
      intro M; ext f; constructor
      · rintro ⟨R₁, h1, hd1, hf⟩
        have e := hV.dom_eq hO' h1 h0 hloc hd1 hd0
        rwa [e] at hf
      · intro hf; exact ⟨R₀, h0, hd0, hf⟩
    refine ⟨Submodule.span R (L R₀), ?_, ?_⟩
    · show spanIn R _ = _
      rw [key]; rfl
    · show spanIn R _ = _
      rw [key]
      show ((Submodule.span R ((Submodule.span R₀ (L R₀) ^ D : Submodule R₀ K) : Set K)) : Set K) = _
      rw [span_pow_span_of_le hd0.1]
  · have key : ∀ M : IdealSheaf k K, {f | ∃ R₁ ∈ O', Dominates R R₁ ∧ f ∈ M R₁} = ∅ := by
      intro M; ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₁, h1, hd1, _⟩; exact hex ⟨R₁, h1, hd1⟩
    refine ⟨⊥, ?_, ?_⟩
    · show spanIn R _ = _
      rw [key]; unfold spanIn; rw [Submodule.span_empty]
    · show spanIn R _ = _
      rw [key]; unfold spanIn
      rw [Submodule.span_empty, ← Submodule.zero_eq_bot, zero_pow (by omega)]

end PrincipalPowers

theorem principalIffPowPrincipal_of_chartAxioms (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) : PrincipalIffPowPrincipal k := by
  intro K _ _ _ O' J L R D hO' _ _ hR hD
  have hloc : IsLocalSubalgebra R := by
    obtain ⟨_, _, _, _, _, A, _, hRA, _⟩ := hR
    exact (hB.spec_iff.mp hRA).1
  obtain ⟨I, h1, h2⟩ := PrincipalPowers.exists_pullback_eq_and_pullback_idealPow_eq hV L D hO' hloc hD
  unfold IsPrincipalAt
  rw [h1, h2]
  exact PrincipalPowers.exists_eq_spanIn_singleton_iff_pow hB hloc I hD

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.PrincipalityTransfer
