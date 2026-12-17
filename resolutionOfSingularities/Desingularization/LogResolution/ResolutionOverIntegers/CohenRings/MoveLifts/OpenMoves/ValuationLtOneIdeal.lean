import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoveSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem exists_tiltPoint_of_ringHom (V : PerfectCompleteValuation p O) (A : Subalgebra kb K) (φ : A →+* O) :
    ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb K, ζ'.R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A (RingHom.ker φ) ∧
      ∀ (f : A) (h : (f : K) ∈ ζ'.R), ζ'.η ⟨f, h⟩ = algebraMap O (FractionRing O) (φ f) := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  let P := RingHom.ker φ
  have hP : P.IsPrime := RingHom.ker_isPrime φ
  let R' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P
  let _ : Algebra A R' := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  have : IsLocalization P.primeCompl R' := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩⟩
    · have hy : (y : A) ∉ P := y.2
      have hinv : ((y : A) : K)⁻¹ ∈ R' := Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by
        show ((y : A) : K) * ((y : A) : K)⁻¹ = 1; exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem hy)))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hP).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show x = y from Subtype.ext (congrArg Subtype.val h :)]
  let g : A →+* FractionRing O := (algebraMap O (FractionRing O)).comp φ
  have hg0 : ∀ b : A, b ∉ P → g b ≠ 0 := fun b hb h => hb (by
    rw [RingHom.mem_ker]; exact IsFractionRing.injective O (FractionRing O) (by rw [map_zero]; exact h))
  have hg : ∀ y : P.primeCompl, IsUnit (g y) := fun y => isUnit_iff_ne_zero.mpr (hg0 y y.2)
  let η' : R' →+* FractionRing O := IsLocalization.lift hg
  have hη'A : ∀ x : A, η' (algebraMap A R' x) = g x := IsLocalization.lift_eq hg
  have hfrac : ∀ z : R', ∃ a b : A, b ∉ P ∧ (z : K) * b = a := fun z => by
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hP).1 z.2
    exact ⟨a, b, hb, by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]⟩
  have hη'z : ∀ (z : R') (a b : A), (z : K) * b = a → η' z * g b = g a := by
    intro z a b e
    rw [← hη'A, ← hη'A, ← map_mul]; congr 1; exact Subtype.ext e
  have ker : ∀ z : R', η' z = 0 ↔ ¬ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' (z : K) := by
    intro z
    obtain ⟨a, b, hb, e⟩ := hfrac z
    have hz := hη'z z a b e
    constructor
    · intro h0 hU
      have hga : g a = 0 := by rw [← hz, h0, zero_mul]
      obtain ⟨-, hne, hinv⟩ := hU
      obtain ⟨c, d, hd, e2⟩ := hfrac ⟨_, hinv⟩
      have e2' : (z : K)⁻¹ * d = c := e2
      have hK : ((a * c : A) : K) = ((b * d : A) : K) := by
        have hzz := mul_inv_cancel₀ hne
        push_cast; rw [← e, ← e2']; linear_combination ((b : K) * d) * hzz
      have hac : a * c = b * d := Subtype.ext hK
      have : g (b * d) = 0 := by rw [← hac, map_mul, hga, zero_mul]
      rw [map_mul] at this
      exact (mul_ne_zero (hg0 b hb) (hg0 d hd)) this
    · intro hn
      by_contra h0
      apply hn
      have hga : g a ≠ 0 := fun h => h0 (by
        have : η' z * g b = 0 := by rw [hz, h]
        exact (mul_eq_zero.mp this).resolve_right (hg0 b hb))
      have haP : a ∉ P := fun h => hga (by
        rw [RingHom.mem_ker] at h; show algebraMap O (FractionRing O) (φ a) = 0; rw [h, map_zero])
      have hz' : (z : K) = a / b := by rw [← e, mul_div_cancel_right₀ _ (coe_ne_zero_of_not_mem hb)]
      refine ⟨z.2, ?_, ?_⟩
      · rw [hz']; exact div_ne_zero (coe_ne_zero_of_not_mem haP) (coe_ne_zero_of_not_mem hb)
      · rw [hz', inv_div]; exact (mem_localizationAt hP).2 ⟨b, a, haP, rfl⟩
  exact ⟨⟨R', η', ker⟩, rfl, fun f _ => hη'A f⟩

def valuationLtOneIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {y | V.v y < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by show V.v 0 < 1; rw [map_zero]; exact zero_lt_one
  smul_mem' := fun c x hx => by
    show V.v (c * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one c)) hx

theorem mem_valuationLtOneIdeal (V : PerfectCompleteValuation p O) (y : O) : y ∈ valuationLtOneIdeal V ↔ V.v y < 1 := Iff.rfl

theorem valuationLtOneIdeal_isPrime (V : PerfectCompleteValuation p O) : (valuationLtOneIdeal V).IsPrime where
  ne_top' := fun h => by
    have : (1 : O) ∈ valuationLtOneIdeal V := h ▸ Submodule.mem_top
    rw [mem_valuationLtOneIdeal, map_one] at this; exact lt_irrefl _ this
  mem_or_mem' := fun {x y} h => by
    rw [mem_valuationLtOneIdeal, map_mul] at h
    rcases lt_or_eq_of_le (V.le_one x) with hx | hx
    · exact Or.inl hx
    · right; rw [mem_valuationLtOneIdeal]; rwa [hx, one_mul] at h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.ValuationLtOneIdeal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem existsOpenMove (Vp : PerfectCompleteValuation p O) : ExistsOpenMove Vp := by
  intro kb _ A D i q ζ a ψ hval hco hT hTv ha hψ
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hA : D.A i ≤ ζ.1.R := fun x hx => (hval x hx).elim fun _ h => h.1
  have hO : ∀ x : D.A i, ∃ c : O, ζ.1.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c :=
    fun x => (hval x x.2).elim fun c h => ⟨c, h.2⟩
  let e := integralResidueMap Vp (D.A i) ζ.1 hA hO
  have hespec : ∀ x : D.A i, algebraMap O (FractionRing O) (e x) = ζ.1.η ⟨x, hA x.2⟩ :=
    algebraMap_integralResidueMap Vp (D.A i) ζ.1 hA hO
  let φ : D.A i →+* O := ψ.comp ((MvPowerSeries.map e).comp (expansionIn (D.A i) q hco))
  obtain ⟨ζ', hR, hη⟩ := exists_tiltPoint_of_ringHom Vp (D.A i) φ
  have hAR : D.A i ≤ ζ'.R := fun x hx => hR ▸ le_localizationAt _ _ hx
  have hφC : ∀ f : D.A i, q.τ (f : A.K) = C (f : A.K) → φ f = e f := by
    intro f hf
    have he : MvPowerSeries.map e (expansionIn (D.A i) q hco f) = C (e f) := by
      ext d
      rw [coeff_map, coeff_C]
      have h1 := coeff_expansionIn (D.A i) q hco f d
      rw [hf, coeff_C] at h1
      split_ifs with hd
      · rw [show coeff d (expansionIn (D.A i) q hco f) = f from Subtype.ext (by rw [h1, if_pos hd])]
      · rw [show coeff d (expansionIn (D.A i) q hco f) = 0 from Subtype.ext (by rw [h1, if_neg hd]; rfl), map_zero]
    show ψ (MvPowerSeries.map e (expansionIn (D.A i) q hco f)) = e f
    rw [he]; exact hψ.2.1 _
  have hv : ∀ x : D.A i, ζ'.seminorm x = (Vp.v (φ x) : ℝ) := by
    intro x
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hAR x.2), hη x (hAR x.2), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
  have hkb : ∀ c : kb, ζ'.seminorm (algebraMap kb A.K c) ≤ 1 := fun c => by
    have h := hv (algebraMap kb (D.A i) c)
    rw [show ((algebraMap kb (D.A i) c : D.A i) : A.K) = algebraMap kb A.K c from rfl] at h
    rw [h]; exact_mod_cast Vp.le_one _
  obtain ⟨w0, hw0⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one Vp ζ' hkb
  let w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb A.K :=
    ⟨w0.R, w0.v, w0.junk, w0.nonneg, w0.one, w0.mul, w0.add, w0.triv, w0.supp⟩
  have hwR : w.R = ζ'.R := hw0.1
  have hwv : ∀ f, w.v f = ζ'.seminorm f := hw0.2
  have hwA : ∀ x : D.A i, w.v x = (Vp.v (φ x) : ℝ) := fun x => (hwv _).trans (hv x)
  have hmem : ∀ x ∈ ζ'.R, x ∈ w.R := fun x hx => by rw [hwR]; exact hx
  have hTA : D.T ∈ D.A i := D.T_mem i
  have hqT : q.τ D.T = C D.T := hT ▸ q.apply_radius
  have hφT : φ ⟨D.T, hTA⟩ ≠ 0 ∧ Vp.v (φ ⟨D.T, hTA⟩) < 1 := by
    rw [hφC ⟨D.T, hTA⟩ hqT]
    exact hTv _ ⟨hA hTA, (hespec ⟨D.T, hTA⟩).symm⟩
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hRs : ζ'.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (D.A i) := ⟨RingHom.ker φ, hP, hR⟩
  have hwX : w.R ∈ A.F.X := by rw [hwR]; exact (D.chart i).2 hRs
  have hTinv : D.T⁻¹ ∈ ζ'.R := by
    rw [hR]
    exact Algebra.subset_adjoin (Or.inr ⟨⟨D.T, hTA⟩, fun h => hφT.1 (RingHom.mem_ker.1 h), rfl⟩)
  have hw1 : (1 : A.K) ∈ A.F.π w.R := by
    rw [hwR]
    obtain ⟨S, -, -, -, hS⟩ := A.F.idl (D.A i) (D.chart i).1 (D.chart i).2
    have h1 := (D.π_eq _ ((D.chart i).2 hRs)).1
    rw [hS _ hRs] at h1 ⊢
    have h1' : D.T ^ D.r₀ ∈ Submodule.span ζ'.R S := h1
    have h2 := Submodule.smul_mem (Submodule.span ζ'.R S) (⟨D.T⁻¹ ^ D.r₀, pow_mem hTinv _⟩ : ζ'.R) h1'
    have h3 : (⟨D.T⁻¹ ^ D.r₀, pow_mem hTinv _⟩ : ζ'.R) • D.T ^ D.r₀ = 1 := by
      show D.T⁻¹ ^ D.r₀ * D.T ^ D.r₀ = 1
      rw [← mul_pow, inv_mul_cancel₀ D.T_ne, one_pow]
    rw [h3] at h2
    exact h2
  have := valuationLtOneIdeal_isPrime Vp
  let P₀ : Ideal (D.A i) := (valuationLtOneIdeal Vp).comap φ
  have hP₀ : P₀.IsPrime := Ideal.comap_isPrime φ (valuationLtOneIdeal Vp)
  let R₀ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (D.A i) P₀
  have hR₀X : R₀ ∈ A.F.X := (D.chart i).2 ⟨P₀, hP₀, rfl⟩
  have hR₀le : R₀ ≤ ζ'.R := by
    rw [hR]
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => le_localizationAt _ _ hx) ?_)
    rintro x ⟨b, hb, rfl⟩
    refine Algebra.subset_adjoin (Or.inr ⟨b, fun h => hb ?_, rfl⟩)
    show Vp.v (φ b) < 1
    rw [RingHom.mem_ker.1 h, map_zero]; exact zero_lt_one
  have hvf : ∀ f ∈ R₀, ∃ a b : D.A i, b ∉ P₀ ∧ f = a / b ∧ w.v f = (Vp.v (φ a) : ℝ) := by
    intro f hf
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hP₀).1 hf
    refine ⟨a, b, hb, rfl, ?_⟩
    have hb1 : Vp.v (φ b) = 1 := (lt_or_eq_of_le (Vp.le_one _)).resolve_left hb
    have hm := w.mul _ (hmem _ (hR₀le hf)) _ (hmem _ (hAR b.2))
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
  have hTw : w.v (D.T ^ D.r₀) < 1 := by
    have h := hwA (⟨D.T, hTA⟩ ^ D.r₀)
    rw [map_pow, map_pow] at h
    rw [show D.T ^ D.r₀ = ((⟨D.T, hTA⟩ ^ D.r₀ : D.A i) : A.K) from rfl, h]
    exact_mod_cast pow_lt_one₀ (by positivity) hφT.2 (Nat.pos_iff_ne_zero.1 D.r₀_pos)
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
    have hm := w.mul _ (hmem _ (hR₀le r.2)) _ (hmem (D.T ^ D.r₀) (hAR (pow_mem hTA D.r₀)))
    rw [hr', w.one] at hm
    have := mul_le_mul_of_nonneg_right (hle1 _ r.2) (w.nonneg (D.T ^ D.r₀))
    rw [← hm, one_mul] at this
    linarith
  have hmove : IsOpenMove Vp (D.A i) q ζ.1 ζ' :=
    ⟨hA, hAR, hco, a, ψ, ha, hψ, fun f hf => ⟨expansionSeries Vp (D.A i) q ζ.1 hA hO hco ⟨f, hf⟩,
      fun d hd => (coeff_expansionSeries Vp (D.A i) q ζ.1 hA hO hco ⟨f, hf⟩ d hd).symm, fun hf' => hη ⟨f, hf⟩ hf'⟩⟩
  refine ⟨⟨ζ', w, ⟨hwX, hw1, R₀, ⟨hR₀X, hpull⟩, hcent⟩, hw0⟩, hmove, ?_⟩
  intro f hf F hF
  have hFc : F = expansionSeries Vp (D.A i) q ζ.1 hA hO hco ⟨f, hf⟩ := by
    ext d
    have hd : coeff d (q.τ f) ∈ ζ.1.R := hA (hco f hf d)
    apply IsFractionRing.injective O (FractionRing O)
    rw [← hF d hd, coeff_expansionSeries]
  exact ⟨hAR hf, (hη ⟨f, hf⟩ (hAR hf)).trans (by rw [hFc]; rfl)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
