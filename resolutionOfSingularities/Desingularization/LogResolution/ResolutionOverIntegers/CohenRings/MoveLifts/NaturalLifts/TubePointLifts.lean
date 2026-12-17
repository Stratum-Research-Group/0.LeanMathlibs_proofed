import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MonomialChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas 
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity NNReal
universe u

namespace LiftSpecialization
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_coordinate_monomial_eq (hC : UntiltFieldIsValued Vp) {π : IdealSheaf k K} {U : PointSpace k K} {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} {P : UntiltPoint Vp k K t}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ) :
    P.seminorm (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  have e1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.seminorm_eq_untiltNorm_lift hC hL (∏ i, c.xA i ^ c.C.α i) (∏ i, c.C.coord i ^ c.C.α i)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  have e2 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_map_prod_coord_pow_exponent Vp c.C P.dist j τ
    (fun i hi => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.untiltNorm_lift_coord Vp hL.2.1 P.dist i hi)
  rw [← e2, ← e1]; rfl

set_option synthInstance.maxHeartbeats 400000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.exists_isCenter_isChartLift_of_mem_untiltTube (hAC : MonicPolynomialsHaveRoots Vp) {l : ℕ} (F : EquivariantBoundaryVariety k K l) (V : PointSpace k K)
    (hM : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace V W) (P : UntiltPoint Vp k K t) (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F V) :
    ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ (1 : K) ∉ pullback F.X F.π R ∧
      ∀ c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) V, R ∈ spec c.A →
        ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id k K) P j τ ∧
          (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback F.X F.π) P := by
  have hC : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp
  obtain ⟨hPX, hP1, ⟨R, hRV, hcR⟩, hlt⟩ := hP
  obtain ⟨W, ⟨J, -, hWJ⟩, hVW⟩ := hM
  subst hWJ
  obtain ⟨R₀, hR₀, hd₀⟩ := exists_dominates_of_mem_normalizedBlowup (hVW.1 hRV)
  have hc₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := isCenter_of_dominates P hcR hd₀
  have hbdd : BddAbove {y | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ F.π R, y = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro y ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
    exact (hc₁.2 f (subset_of_isCoherentIdeal F.var F.idl hR₁ hf)).1
  have hleX : ∀ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ f ∈ F.π R₁, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
    fun R₁ hR₁ hc₁ f hf => le_csSup hbdd ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
  have hb0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P :=
    (seminorm_nonneg hC P _).trans (hleX R₀ hR₀ hc₀ _ (F.pπ R₀ hR₀))
  have hgen : ∀ R' : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R' →
      {f | ∃ R₁ ∈ F.X, Dominates R' R₁ ∧ f ∈ F.π R₁} ⊆ P.R ∧
      ∀ f ∈ {f | ∃ R₁ ∈ F.X, Dominates R' R₁ ∧ f ∈ F.π R₁}, ∃ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ ∧ f ∈ F.π R₁ := by
    intro R' hc'
    refine ⟨?_, ?_⟩
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact hc'.1 (hd.1 (subset_of_isCoherentIdeal F.var F.idl hR₁ hf))
    · rintro f ⟨R₁, hR₁, hd, hf⟩
      exact ⟨R₁, hR₁, isCenter_of_dominates P hc' hd, hf⟩
  have hpullX : ∀ f ∈ pullback F.X F.π R, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    refine seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (hgen R hcR).1 hb0 ?_
    intro t ht
    obtain ⟨R₁, hR₁, hc₁, ht⟩ := (hgen R hcR).2 t ht
    exact hleX R₁ hR₁ hc₁ t ht
  have h1R : (1 : K) ∉ pullback F.X F.π R := fun h => by
    have := hpullX 1 h
    rw [seminorm_one hC P] at this
    linarith
  refine ⟨R, hRV, hcR, h1R, fun c hRc => ?_⟩
  set mm : c.A := ∏ i, c.xA i ^ c.C.α i with hmm
  set g : K := (mm : K) with hg
  have hpi : pullback F.X F.π R = spanIn R {g} := c.pi R hRc
  have hgmem : g ∈ pullback F.X F.π R := by rw [hpi]; exact Submodule.subset_span rfl
  have hgR : g ∈ R := le_of_mem_spec hRc mm.2
  have ha : ∀ R₁ ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ f ∈ F.π R₁, P.seminorm f ≤ P.seminorm g := by
    intro R₁ hR₁ hc₁ f hf
    have e := eq_of_isCenter_of_isCenter hC F.var P hR₁ hR₀ hc₁ hc₀
    subst e
    have hfm : f ∈ pullback F.X F.π R := Submodule.subset_span ⟨R₁, hR₁, hd₀, hf⟩
    rw [hpi] at hfm
    exact seminorm_le_of_mem_spanIn hC P hcR.1 (fun f hf => (hcR.2 f hf).1) (Set.singleton_subset_iff.2 (hcR.1 hgR))
      (seminorm_nonneg hC P g) (fun t ht => by rw [ht]) f hfm
  have hpos : 0 < P.seminorm g := by
    obtain ⟨A₀, hA₀c, hR₀A, hA₀X⟩ := exists_isNormalAffineChart_mem_spec F.var hR₀
    have hsp : P.R ∈ spec A₀ :=
      support_mem_spec_of_le hC F.var P hPX hA₀X ((le_of_mem_spec hR₀A).trans (hd₀.1.trans hcR.1))
    obtain ⟨S₀, -, hS₀, -, eS⟩ := F.idl A₀ hA₀c hA₀X
    have hS₀P : S₀ ⊆ P.R := fun s hs => le_of_mem_spec hsp (hS₀ hs)
    have h1 : (1 : K) ∈ spanIn P.R S₀ := by rw [← eS P.R hsp]; exact hP1
    obtain ⟨s, hs, hs0⟩ : ∃ s ∈ S₀, P.seminorm s ≠ 0 := by
      by_contra h
      push Not at h
      have := seminorm_eq_zero_of_mem_spanIn hC P hS₀P h 1 h1
      rw [seminorm_one hC P] at this
      exact one_ne_zero this
    have hsπ : s ∈ F.π R₀ := by rw [eS R₀ hR₀A]; exact Submodule.subset_span hs
    exact lt_of_lt_of_le ((seminorm_nonneg hC P s).lt_of_ne (Ne.symm hs0)) (ha R₀ hR₀ hc₀ s hsπ)
  have hglt : P.seminorm g < 1 := lt_of_le_of_lt (hpullX g hgmem) hlt
  have hA : ∀ a ∈ c.A, a ∈ P.R ∧ P.seminorm a ≤ 1 := fun a ha' =>
    ⟨hcR.1 (le_of_mem_spec hRc ha'), (hcR.2 a (le_of_mem_spec hRc ha')).1⟩
  have hxi : ∀ i ∈ c.C.xs, 0 < P.seminorm ((c.xA i : c.A) : K) := by
    intro i hi
    obtain ⟨w, hw⟩ : c.xA i ∣ mm := (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (c.C.α_pos i hi))).trans
      (Finset.dvd_prod_of_mem (fun i => c.xA i ^ c.C.α i) (Finset.mem_univ i))
    refine (seminorm_nonneg hC P _).lt_of_ne fun h0 => ?_
    have e : g = ((c.xA i : c.A) : K) * (w : K) := by rw [hg, hw]; rfl
    rw [e, seminorm_mul hC P (hA _ (c.xA i).2).1 (hA _ w.2).1, ← h0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨j, τ, hL⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.exists_isChartLift_of_seminorm_monomial_lt_one Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.chartExtension hAC hC c P hA hxi hglt
  refine ⟨j, τ, hL, ?_⟩
  have hPg : P.seminorm g = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := seminorm_coordinate_monomial_eq hC hL
  rw [← hPg]
  have hG : IsGreatest {y | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ pullback F.X F.π R, y = P.seminorm f} (P.seminorm g) := by
    refine ⟨⟨R, hRV, hcR, g, hgmem, rfl⟩, ?_⟩
    rintro y ⟨R', -, hc', f, hf, rfl⟩
    exact seminorm_le_of_mem_spanIn hC P hc'.1 (fun f hf => (hc'.2 f hf).1) (hgen R' hc').1 (seminorm_nonneg hC P g)
      (fun t ht => by obtain ⟨R₁, hR₁, hc₁, ht⟩ := (hgen R' hc').2 t ht; exact ha R₁ hR₁ hc₁ t ht) f hf
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  exact hG.csSup_eq.symm

end
end LiftSpecialization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
