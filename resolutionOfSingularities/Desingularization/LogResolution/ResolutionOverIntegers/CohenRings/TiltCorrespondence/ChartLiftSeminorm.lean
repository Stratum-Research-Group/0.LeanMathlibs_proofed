import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.untiltNorm_congr_span (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'})
    (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  have : ∀ c : O, Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ'} : Set (WittVector p O)) := fun c => by
    rw [Ideal.span_insert, Ideal.span_insert, h]
  simp_rw [this]

private theorem untiltNorm_prod (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {ι : Type*}
    (s : Finset ι) (f : ι → WittVector p O) :
    untiltNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, untiltNorm V ξ (f i) := by
  classical
  obtain ⟨-, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  induction s using Finset.induction_on with
  | empty => simp [hunit 1 isUnit_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hmul, ih]

private theorem untiltNorm_pow (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O)
    (n : ℕ) :
    untiltNorm V ξ (x ^ n) = untiltNorm V ξ x ^ n := by
  have := untiltNorm_prod V hξ (Finset.range n) (fun _ => x)
  simpa using this

section
variable {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
variable {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_eq_untiltNorm_of_isChartLift (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLift V P j) (x : D.R) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) :
    P.seminorm (x : K) = (untiltNorm V (j (D.C.definingEquation p)) (j s) : ℝ) := by
  obtain ⟨hR, -, -, hspan, hη⟩ := h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos (hR x), hη x s hs, h6, h1, untiltNorm_congr_span V hspan]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLift V P j) :
    P.seminorm ((D.πR : D.R) : K) = (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ∧
    0 < (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) ∧
    (untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) : ℝ) < 1 := by
  have hv := seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j h D.πR (∏ i, D.C.coord i ^ D.C.α i) D.hπ.symm
  refine ⟨hv, ?_⟩
  obtain ⟨-, ⟨τ₀, hw, hne, hlt⟩, hd, -, -⟩ := h
  have key : untiltNorm V (j (D.C.definingEquation p)) (j (∏ i, D.C.coord i ^ D.C.α i)) = V.v (∏ i, τ₀ i ^ D.C.α i) := by
    obtain ⟨hT, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
    rw [map_prod, untiltNorm_prod V hd, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, untiltNorm_pow V hd, map_pow]
    by_cases hi : i ∈ D.C.xs
    · obtain ⟨w, hwu, hjw⟩ := hw i hi
      rw [hjw, hmul, hT, hunit w hwu, mul_one]
    · rw [D.C.α_zero i hi, pow_zero, pow_zero]
  rw [key]
  have hne' : V.v (∏ i, τ₀ i ^ D.C.α i) ≠ 0 := fun h0 => hne (V.eq_zero _ h0)
  refine ⟨NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne'), ?_⟩
  exact_mod_cast hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLift V P j) (x : D.R) : P.seminorm (x : K) ≤ 1 := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  rw [seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j h x s hs]
  obtain ⟨-, -, hd, -, -⟩ := h
  obtain ⟨-, -, -, -, -, h6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd
  exact_mod_cast h6 (j s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_support_mem_spec (V : PerfectCompleteValuation p O) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (P : UntiltPoint V Λ K t)
    (j : D.S →+* WittVector p O)
    (h : D.IsChartLift V P j) : ∃ P' : UntiltPoint V Λ K t, D.IsChartLift V P' j ∧ P'.R ∈ spec D.R := by
  classical
  obtain ⟨hR, hB, hd, hsp, hη⟩ := h
  have : IsDomain (UntiltRing V P.ξ) := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.1
  have hle : D.R ≤ P.R := fun x hx => hR ⟨x, hx⟩
  let g : D.R →+* UntiltField V P.ξ := P.η.comp (Subalgebra.inclusion hle).toRingHom
  let q : Ideal D.R := RingHom.ker g
  have hq : q.IsPrime := RingHom.ker_isPrime g
  have hgq : ∀ b : D.R, b ∉ q ↔ IsUnitIn P.R (b : K) := by
    intro b
    rw [RingHom.mem_ker]
    have := P.ker (Subalgebra.inclusion hle b)
    constructor
    · intro hb; by_contra hu; exact hb (this.2 hu)
    · intro hu hb; exact (this.1 hb) hu
  have hR0 : localizationAt D.R q ≤ P.R := by
    unfold localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hle hx
    · exact ((hgq b).1 hb).2.2
  let η' : localizationAt D.R q →+* UntiltField V P.ξ := P.η.comp (Subalgebra.inclusion hR0).toRingHom
  have hker : ∀ x : localizationAt D.R q, η' x = 0 ↔ ¬ IsUnitIn (localizationAt D.R q) (x : K) := by
    intro x
    constructor
    · intro h0 hu
      have h1 := (P.ker (Subalgebra.inclusion hR0 x)).1 h0
      exact h1 ⟨hR0 hu.1, hu.2.1, hR0 hu.2.2⟩
    · intro hnu
      by_contra h0
      apply hnu
      obtain ⟨a, b, hb, hab⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.exists_mul_eq_of_mem_localizationAt D.R q hq x x.2
      have hmul : Subalgebra.inclusion hR0 x * Subalgebra.inclusion hle b = Subalgebra.inclusion hle a :=
        Subtype.ext (by simpa using hab)
      have hga : η' x * g b = g a := by
        have e : η' x * g b = P.η (Subalgebra.inclusion hR0 x * Subalgebra.inclusion hle b) :=
          (map_mul P.η _ _).symm
        rw [e, hmul]; rfl
      have hgb : g b ≠ 0 := hb
      have ha : a ∉ q := fun ha' => (mul_ne_zero h0 hgb) (hga.trans ha')
      have hx0 : (x : K) ≠ 0 := by
        intro hx0
        apply h0
        have : x = 0 := Subtype.ext hx0
        rw [this, map_zero]
      have ha0 : (a : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem ha
      have hinv : (x : K)⁻¹ = (b : K) * (a : K)⁻¹ := by
        have hb0 : (b : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.coe_ne_zero_of_notMem hb
        rw [← hab]; field_simp
      refine ⟨x.2, hx0, ?_⟩
      rw [hinv]
      exact Subalgebra.mul_mem _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt D.R q b.2)
        (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.inv_mem_localizationAt D.R q ha)
  have hkey : ∀ c : Λ, η' (algebraMap Λ (localizationAt D.R q) c) = P.η (algebraMap Λ P.R c) := fun c => by
    simp only [η', RingHom.comp_apply]
    congr 1
  have hadm : ∀ i, untiltFieldNorm V P.ξ (η' (algebraMap Λ (localizationAt D.R q) (t i))) < 1 := fun i => by
    rw [hkey]; exact P.adm i
  have hbdd : ∀ c : Λ, untiltFieldNorm V P.ξ (η' (algebraMap Λ (localizationAt D.R q) c)) ≤ 1 := fun c => by
    rw [hkey]; exact P.bdd c
  let P' : UntiltPoint V Λ K t :=
    { ξ := P.ξ, dist := P.dist, R := localizationAt D.R q, η := η', ker := hker, adm := hadm, bdd := hbdd }
  refine ⟨P', ⟨fun x => Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift.le_localizationAt D.R q x.2, hB, hd, hsp, ?_⟩, ⟨q, hq, rfl⟩⟩
  intro x s hs
  exact hη x s hs

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
