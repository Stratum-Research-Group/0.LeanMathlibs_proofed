import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartProductExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.ValuationLtOneIdeal
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb : Type u} [Field kb]

theorem isLocalRing_support {K : Type u} [Field K] [Algebra kb K] (ζ : TiltPoint Vp kb K) : IsLocalRing ζ.R := by
  have hu : ∀ x : ζ.R, IsUnit x ↔ IsUnitIn ζ.R (x : K) := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : ((u : ζ.R) : K) * ((u⁻¹ : ζ.Rˣ) : ζ.R) = 1 := congrArg Subtype.val u.mul_inv
      refine ⟨(u : ζ.R).2, fun h => ?_, ?_⟩
      · rw [h, zero_mul] at h1; exact zero_ne_one h1
      · rw [show ((u : ζ.R) : K)⁻¹ = ((u⁻¹ : ζ.Rˣ) : ζ.R) from inv_eq_of_mul_eq_one_right h1]
        exact Subtype.prop _
    · rintro ⟨-, h0, hi⟩
      exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : ζ.R) (Subtype.ext (mul_inv_cancel₀ h0))
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  have ha' : ζ.η a = 0 := (ζ.ker a).2 (fun h => ha ((hu a).2 h))
  have hb' : ζ.η b = 0 := (ζ.ker b).2 (fun h => hb ((hu b).2 h))
  have hab : ζ.η (a + b) = 0 := by rw [map_add, ha', hb', add_zero]
  exact fun h => (ζ.ker (a + b)).1 hab ((hu _).1 h)

theorem inv_mem_of_isUnit {K : Type u} [Field K] {S : Subring K} {a : S} (h : IsUnit a) : (a : K)⁻¹ ∈ S := by
  obtain ⟨u, rfl⟩ := h
  have h1 : ((u : S) : K) * ((u⁻¹ : Sˣ) : S) = 1 := congrArg Subtype.val u.mul_inv
  rw [inv_eq_of_mul_eq_one_right h1]
  exact Subtype.prop _

theorem eq_of_dominates_of_mem {K : Type u} [Field K] [Algebra kb K] {W : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace kb K} (hW : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsNormalSeparatedVariety W)
    {S : Subalgebra kb K} [IsLocalRing S] {R R' : Subalgebra kb K}
    (hR : R ∈ W) (hR' : R' ∈ W) (d : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates S R) (d' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates S R') : R = R' := by
  let L : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hle, hloc⟩ := L.exists_le_valuationSubring
  let O' : Subalgebra kb K := { B.toSubring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  have dO : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates O' S := by
    refine ⟨fun x hx => hle hx, ?_⟩
    rintro x ⟨hxS, hxu⟩
    refine ⟨hle hxS, fun hu => hxu ?_⟩
    have hunit : IsUnit (Subring.inclusion hle ⟨x, hxS⟩) :=
      IsUnit.of_mul_eq_one (⟨x⁻¹, hu.2.2⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hu.2.1))
    exact ⟨hxS, hu.2.1, inv_mem_of_isUnit (hloc.map_nonunit _ hunit)⟩
  exact hW.2 R hR R' hR' O' (fun x => B.mem_or_inv_mem x) ⟨d.1.trans dO.1, d.2.trans dO.2⟩
    ⟨d'.1.trans dO.1, d'.2.trans dO.2⟩

theorem support_mem_spec_of_le {K : Type u} [Field K] [Algebra kb K] (ζ : TiltPoint Vp kb K) {W : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace kb K}
    (hW : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsNormalSeparatedVariety W) (hζW : ζ.R ∈ W) {A : Subalgebra kb K} (hAW : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A ⊆ W) (hAP : A ≤ ζ.R) :
    ζ.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  let φ : A →+* FractionRing O := ζ.η.comp (Subalgebra.inclusion hAP).toRingHom
  let q : Ideal A := RingHom.ker φ
  have hq : q.IsPrime := RingHom.ker_isPrime φ
  have hmem : ∀ a : A, a ∈ q ↔ ¬ IsUnitIn ζ.R (a : K) := fun a => ζ.ker ⟨a, hAP a.2⟩
  have hle : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q ≤ ζ.R := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt; rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hAP hx
    · exact (not_not.1 (mt (hmem b).2 hb)).2.2
  have hdom : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates ζ.R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) := by
    refine ⟨hle, ?_⟩
    rintro x ⟨hx, hnu⟩
    refine ⟨hle hx, fun hu => hnu ?_⟩
    obtain ⟨a, b, hb, e0⟩ := (mem_localizationAt hq).1 hx
    have e : x * (b : K) = a := by rw [e0, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    have hbu : IsUnitIn ζ.R (b : K) := not_not.1 (mt (hmem b).2 hb)
    have hau : IsUnitIn ζ.R (a : K) := by
      rw [← e]
      exact ⟨mul_mem hu.1 hbu.1, mul_ne_zero hu.2.1 hbu.2.1, by rw [mul_inv]; exact mul_mem hu.2.2 hbu.2.2⟩
    have ha : a ∉ q := fun h => (hmem a).1 h hau
    refine ⟨hx, hu.2.1, ?_⟩
    have ex : x⁻¹ = (b : K) * (a : K)⁻¹ := by
      rw [← e, mul_inv, mul_comm x⁻¹, ← mul_assoc, mul_inv_cancel₀ hbu.2.1, one_mul]
    rw [ex]
    exact mul_mem (Algebra.subset_adjoin (Or.inl b.2)) (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩))
  have := isLocalRing_support ζ
  have e := eq_of_dominates_of_mem hW hζW (hAW ⟨q, hq, rfl⟩) ⟨le_rfl, subset_rfl⟩ hdom
  exact ⟨q, hq, e⟩

end TiltDictionary

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb : Type u} [Field kb]

theorem seminorm_eq_of_hasValue {K : Type u} [Field K] [Algebra kb K] (ζ : TiltPoint Vp kb K) {f : K} {c : O} (h : HasValue Vp ζ f c) :
    ζ.seminorm f = (Vp.v c : ℝ) := by
  obtain ⟨hf, he⟩ := h
  unfold TiltPoint.seminorm
  rw [dif_pos hf, he, NormFunctionTransfer.fractionNorm_algebraMap]

theorem subalgebra_le_of_mem_spec {K : Type u} [Field K] [Algebra kb K] {A R : Subalgebra kb K} (h : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A) :
    A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem boundaryIdeal_subset_of_mem (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) {R : Subalgebra kb A.K} (hR : R ∈ A.F.X) :
    A.F.π R ⊆ R := by
  obtain ⟨l, hl⟩ := D.cover R hR
  obtain ⟨S, -, hSA, -, hS⟩ := A.F.idl (D.A l) (D.chart l).1 (D.chart l).2
  rw [hS R hl]
  intro x hx
  have hSR : S ⊆ R := fun y hy => subalgebra_le_of_mem_spec hl (hSA hy)
  refine Submodule.span_induction (p := fun y _ => y ∈ R) (fun y hy => hSR hy) (zero_mem _)
    (fun _ _ _ _ ha hb => add_mem ha hb) (fun a y _ hy => ?_) hx
  rw [Subalgebra.smul_def]
  exact mul_mem a.2 hy

end TiltDictionary

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb : Type u} [Field kb]

theorem one_mem_span_of_isUnitIn {K : Type u} [Field K] [Algebra kb K] {R : Subalgebra kb K} {S : Set K} {t : K}
    (ht : t ∈ Submodule.span R S) (hu : IsUnitIn R t) : (1 : K) ∈ Submodule.span R S := by
  obtain ⟨-, h0, hinv⟩ := hu
  have h := Submodule.smul_mem (Submodule.span R S) (⟨t⁻¹, hinv⟩ : R) ht
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  rwa [show ((⟨t⁻¹, hinv⟩ : R) : K) * t = 1 from inv_mul_cancel₀ h0] at h

theorem mem_spec_and_uniformizer_lt_one_of_tubePoint (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι) (ζ : TubeTiltPoint Vp A)
    (hval : ∀ a : D.A i, ∃ c : O, HasValue Vp ζ.1 a c) :
    ζ.1.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (D.A i) ∧ ∃ c : O, HasValue Vp ζ.1 ((uniformizerOnChart D i : D.A i) : A.K) c ∧ c ≠ 0 ∧ Vp.v c < 1 := by
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  obtain ⟨w, ⟨hwX, hw1, R', ⟨hR'X, hpull⟩, hcent⟩, hwR, hwv⟩ := ζ.2
  have hA : D.A i ≤ ζ.1.R := fun x hx => (hval ⟨x, hx⟩).elim fun _ h => h.1
  have hζX : ζ.1.R ∈ A.F.X := hwR ▸ hwX
  refine ⟨support_mem_spec_of_le ζ.1 A.F.var hζX (D.chart i).2 hA, ?_⟩
  obtain ⟨c, hc⟩ := hval (uniformizerOnChart D i)
  have hTe : ((uniformizerOnChart D i : D.A i) : A.K) = D.T ^ D.r₀ := by simp [uniformizerOnChart]
  refine ⟨c, hc, ?_, ?_⟩
  · intro hc0
    obtain ⟨hf, he⟩ := hc
    have h0 : ζ.1.η ⟨_, hf⟩ = 0 := by rw [he, hc0, map_zero]
    apply (ζ.1.ker _).1 h0
    have h1 : (1 : A.K) ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn w.R {D.T ^ D.r₀} := (D.π_eq w.R hwX).2 hw1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h1
    have hr' : (r : A.K) * D.T ^ D.r₀ = 1 := hr
    have hT0 : D.T ^ D.r₀ ≠ 0 := pow_ne_zero _ D.T_ne
    refine ⟨hf, by rw [hTe]; exact hT0, ?_⟩
    rw [hTe, show (D.T ^ D.r₀)⁻¹ = (r : A.K) from (eq_inv_of_mul_eq_one_left hr').symm]
    rw [← hwR]; exact r.2
  · have hTmem : D.T ^ D.r₀ ∈ A.F.π R' := (D.π_eq R' hR'X).1
    have hTR' : D.T ^ D.r₀ ∈ R' := boundaryIdeal_subset_of_mem A D hR'X hTmem
    have hnu : ¬ IsUnitIn R' (D.T ^ D.r₀) := by
      intro hu
      apply hpull
      have ht : D.T ^ D.r₀ ∈ Submodule.span R'
          {f | ∃ R₀ ∈ A.F.X, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.Dominates R' R₀ ∧ f ∈ A.F.π R₀} :=
        Submodule.subset_span ⟨R', hR'X, ⟨le_rfl, subset_rfl⟩, hTmem⟩
      exact one_mem_span_of_isUnitIn ht hu
    have hlt := ((hcent.2 _ hTR').2).2 hnu
    rw [hwv, ← hTe, seminorm_eq_of_hasValue ζ.1 hc] at hlt
    exact_mod_cast hlt

end TiltDictionary

namespace TiltDictionary

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {kb : Type u} [Field kb]

theorem exists_tube_point_of_mem_spec (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (i : D.ι) (ζ : TiltPoint Vp kb A.K)
    (hs : ζ.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (D.A i)) (hval : ∀ a : D.A i, ∃ c : O, HasValue Vp ζ a c)
    (hT : ∃ c : O, HasValue Vp ζ ((uniformizerOnChart D i : D.A i) : A.K) c ∧ c ≠ 0 ∧ Vp.v c < 1) :
    ∃ w ∈ A.F.tube {R | R ∈ A.F.X ∧ (1 : A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R}, LiesOverSeminormPoint ζ w := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hA : D.A i ≤ ζ.R := fun x hx => (hval ⟨x, hx⟩).elim fun _ h => h.1
  have hO : ∀ x : D.A i, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c :=
    fun x => (hval x).elim fun c h => ⟨c, h.2⟩
  let φ := integralResidueMap Vp (D.A i) ζ hA hO
  have hespec : ∀ x : D.A i, algebraMap O (FractionRing O) (φ x) = ζ.η ⟨x, hA x.2⟩ :=
    algebraMap_integralResidueMap Vp (D.A i) ζ hA hO
  have hkb : ∀ c : kb, ζ.seminorm (algebraMap kb A.K c) ≤ 1 := fun c => by
    obtain ⟨c', hc'⟩ := hval (algebraMap kb (D.A i) c)
    rw [show algebraMap kb A.K c = ((algebraMap kb (D.A i) c : D.A i) : A.K) from rfl, seminorm_eq_of_hasValue ζ hc']
    exact_mod_cast Vp.le_one _
  obtain ⟨w0, hw0⟩ := NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp ζ hkb
  let w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb A.K :=
    ⟨w0.R, w0.v, w0.junk, w0.nonneg, w0.one, w0.mul, w0.add, w0.triv, w0.supp⟩
  have hwR : w.R = ζ.R := hw0.1
  have hwv : ∀ f, w.v f = ζ.seminorm f := hw0.2
  have hwA : ∀ x : D.A i, w.v x = (Vp.v (φ x) : ℝ) := fun x =>
    (hwv _).trans (seminorm_eq_of_hasValue ζ ⟨hA x.2, (hespec x).symm⟩)
  have hmem : ∀ x ∈ ζ.R, x ∈ w.R := fun x hx => by rw [hwR]; exact hx
  have hTA : D.T ∈ D.A i := D.T_mem i
  obtain ⟨c, hc, hc0, hc1⟩ := hT
  have hφT : φ (uniformizerOnChart D i) = c := by
    apply IsFractionRing.injective O (FractionRing O)
    rw [hespec]; exact hc.2
  have hunit : ∀ b : D.A i, φ b ≠ 0 → IsUnitIn ζ.R (b : A.K) := by
    intro b hb
    by_contra hn
    apply hb
    apply IsFractionRing.injective O (FractionRing O)
    rw [hespec, map_zero]
    exact (ζ.ker _).2 hn
  have hTu : IsUnitIn ζ.R (D.T ^ D.r₀) := by
    have := hunit (uniformizerOnChart D i) (by rw [hφT]; exact hc0)
    simpa [uniformizerOnChart] using this
  have hwX : w.R ∈ A.F.X := by rw [hwR]; exact (D.chart i).2 hs
  have hw1 : (1 : A.K) ∈ A.F.π w.R := by
    rw [hwR]
    obtain ⟨S, -, -, -, hS⟩ := A.F.idl (D.A i) (D.chart i).1 (D.chart i).2
    have h1 := (D.π_eq _ ((D.chart i).2 hs)).1
    rw [hS _ hs] at h1 ⊢
    exact one_mem_span_of_isUnitIn h1 hTu
  have := valuationLtOneIdeal_isPrime Vp
  let P₀ : Ideal (D.A i) := (valuationLtOneIdeal Vp).comap φ
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime φ (valuationLtOneIdeal Vp)
  let R₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (D.A i) P₀
  have hR₀X : R₀ ∈ A.F.X := (D.chart i).2 ⟨P₀, hP₀, rfl⟩
  have hR₀le : R₀ ≤ ζ.R := by
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hA hx) ?_)
    rintro x ⟨b, hb, rfl⟩
    refine (hunit b (fun h => hb ?_)).2.2
    show Vp.v (φ b) < 1
    rw [h, map_zero]; exact zero_lt_one
  have hvf : ∀ f ∈ R₀, ∃ a b : D.A i, b ∉ P₀ ∧ f = a / b ∧ w.v f = (Vp.v (φ a) : ℝ) := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP₀).1 hf
    refine ⟨a, b, hb, rfl, ?_⟩
    have hb1 : Vp.v (φ b) = 1 := (lt_or_eq_of_le (Vp.le_one _)).resolve_left hb
    have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hA b.2))
    rw [div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb), hwA, hwA, hb1, NNReal.coe_one, mul_one] at hm
    exact hm.symm
  have hle1 : ∀ f ∈ R₀, w.v f ≤ 1 := by
    intro f hf; obtain ⟨a, -, -, -, h⟩ := hvf f hf; rw [h]; exact_mod_cast Vp.le_one _
  have hcent : w.HasCenterOn R₀ := by
    refine ⟨fun x hx => hmem _ (hR₀le hx), fun f hf => ⟨hle1 f hf, ⟨fun hlt hU => ?_, fun hn => ?_⟩⟩⟩
    · obtain ⟨-, hne, hinv⟩ := hU
      have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hR₀le hinv))
      rw [mul_inv_cancel₀ hne, w.one] at hm
      have := mul_le_mul_of_nonneg_left (hle1 _ hinv) (w.nonneg f)
      rw [← hm, mul_one] at this
      linarith
    · by_contra hge
      obtain ⟨a, b, hb, rfl, h⟩ := hvf f hf
      rw [h] at hge
      have ha : a ∉ P₀ := fun ha => hge (by exact_mod_cast (show Vp.v (φ a) < 1 from ha))
      apply hn
      refine ⟨hf, div_ne_zero (coe_ne_zero_of_not_mem ha) (coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]; exact (mem_localizationAt hP₀).2 ⟨b, a, ha, rfl⟩
  have hpull : (1 : A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R₀ := by
    intro h1
    have hsub : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback A.F.X A.F.π R₀ ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R₀ {D.T ^ D.r₀} := by
      refine Submodule.span_le.2 ?_
      rintro f ⟨R, hRX, hdom, hf⟩
      have hf' : f ∈ Submodule.span R {D.T ^ D.r₀} := (D.π_eq R hRX).2 hf
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hf'
      exact Submodule.mem_span_singleton.2 ⟨⟨r, hdom.1 r.2⟩, hr⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    have hr' : (r : A.K) * D.T ^ D.r₀ = 1 := hr
    have hTw : w.v (D.T ^ D.r₀) < 1 := by
      have h := hwA (uniformizerOnChart D i)
      rw [hφT] at h
      rw [show D.T ^ D.r₀ = ((uniformizerOnChart D i : D.A i) : A.K) by simp [uniformizerOnChart], h]
      exact_mod_cast hc1
    have hm := w.mul _ (hmem _ (hR₀le r.2)) _ (hmem (D.T ^ D.r₀) (hA (pow_mem hTA D.r₀)))
    rw [hr', w.one] at hm
    have := mul_le_mul_of_nonneg_right (hle1 _ r.2) (w.nonneg (D.T ^ D.r₀))
    rw [← hm, one_mul] at this
    linarith
  exact ⟨w, ⟨hwX, hw1, R₀, ⟨hR₀X, hpull⟩, hcent⟩, hw0⟩

end TiltDictionary

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
