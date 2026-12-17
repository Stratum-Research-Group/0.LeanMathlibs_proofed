import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift (bddAbove_toFun_boundaryIdeal toFun_le_idealNorm one_not_mem_boundaryIdeal_of_idealNorm_lt_one isOpenSubspace_self isCosupportedIn_pullback_boundaryIdeal toFun_generator_pos_of_isCentredAt)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_isChartLift_of_isCentredAt (hM : ModelProperties k) (hX : ChartPointExtendsAlongChartMap.{u}) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V) (F₀ : EquivariantBoundaryVariety k K 0)
    (c : ZariskiChart p F₀.π F₀.X) (P : UntiltPoint V k K' t) (w : LocalSeminorm k K) (hwR : w.R = comapBase P.R)
    (hwv : ∀ f : K, w.v f = P.seminorm (algebraMap K K' f)) (hw : w ∈ F₀.tube F₀.X) (hlt : idealNorm F₀.X F₀.π w < 1)
    (R₀ : Subalgebra k K) (hR₀ : R₀ ∈ F₀.X) (hc : w.IsCentredAt R₀) (hc₀ : R₀ ∈ spec c.A) :
    ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ := by
  set ι := IsScalarTower.toAlgHom k K K'
  have hAR : ∀ a ∈ c.A, a ∈ R₀ := by
    obtain ⟨q, -, e⟩ := hc₀
    intro a ha
    rw [e]
    exact Algebra.subset_adjoin (Or.inl ha)
  have hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1 := by
    intro a ha
    have h1 : a ∈ w.R := hc.1 (hAR a ha)
    rw [hwR] at h1
    refine ⟨h1, ?_⟩
    have := (hc.2 a (hAR a ha)).1
    rw [hwv] at this
    exact this
  obtain ⟨hN1, hdom, -, -, hN0, hN6, hN7⟩ := hCy P.ξ P.dist
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  let ψ : c.A →+* P.R :=
    RingHom.codRestrict ((ι : K →+* K').comp c.A.val.toRingHom) P.R (fun a => (hA a a.2).1)
  let g : c.A →+* UntiltField V P.ξ := (P.η : P.R →+* UntiltField V P.ξ).comp ψ
  have hv : ∀ a : c.A, (untiltFieldNorm V P.ξ (g a) : ℝ) = P.seminorm (ι ((a : c.A) : K)) := by
    intro a
    unfold UntiltPoint.seminorm
    rw [dif_pos (hA _ a.2).1]
    rfl
  have hrange : ∀ a, g a ∈ (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range := by
    intro a
    have h1 : (untiltFieldNorm V P.ξ (g a) : ℝ) ≤ 1 := by
      rw [hv]
      exact (hA _ a.2).2
    obtain ⟨x, hx⟩ := (hN7 (g a)).1 (by exact_mod_cast h1)
    exact ⟨x, hx⟩
  let e := RingEquiv.ofBijective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  let g₀ : c.A →+* UntiltRing V P.ξ := e.symm.toRingHom.comp (g.codRestrict _ hrange)
  have hg₀ : ∀ a, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (g₀ a) = g a := by
    intro a
    have h2 := congrArg Subtype.val (e.apply_symm_apply ⟨g a, hrange a⟩)
    change ((e (g₀ a) : (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range) : UntiltField V P.ξ) = g a
    exact h2
  set mA : c.A := ∏ i, c.xA i ^ c.C.α i
  set mm : c.S := ∏ i, c.C.coord i ^ c.C.α i
  have hpi := c.pi R₀ hc₀
  have hmR : ((mA : c.A) : K) ∈ R₀ := hAR _ mA.2
  have hpos := toFun_generator_pos_of_isCentredAt hM F₀ hw hR₀ hc hmR hpi
  have hle := toFun_le_idealNorm F₀ hR₀ hc (f := ((mA : c.A) : K)) (by rw [hpi]; exact Submodule.subset_span rfl)
  have hgm : (untiltFieldNorm V P.ξ (g mA) : ℝ) = w.v ((mA : c.A) : K) := by
    rw [hv, hwv]
    rfl
  have hgm0 : g mA ≠ 0 := by
    intro h0
    rw [h0, (hN0 0).2 rfl] at hgm
    push_cast at hgm
    linarith
  have hlt₀ : untiltRingNorm V P.ξ (g₀ mA) < 1 := by
    rw [← hN6, hg₀]
    have : (untiltFieldNorm V P.ξ (g mA) : ℝ) < 1 := by
      rw [hgm]
      linarith
    exact_mod_cast this
  obtain ⟨η, hηg⟩ := hX p F₀.π F₀.X c O V hAC hCy P.ξ P.dist g₀ hlt₀
  have hFF : η (c.C.definingEquation p) = 0 := by
    rw [hηg 0 (c.C.definingEquation p) (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl), map_zero]
  have hmm : η mm = g₀ mA := hηg mA mm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm
  have hti : ∀ i ∈ c.C.xs, η (c.C.coord i) ≠ 0 := by
    intro i hi h0
    apply hgm0
    have hti' : η (c.C.coord i) = g₀ (c.xA i) := hηg (c.xA i) (c.C.coord i) (c.hx i).symm
    have hg0 : g (c.xA i) = 0 := by rw [← hg₀, ← hti', h0, map_zero]
    simp only [mA, map_prod, map_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hg0]; exact zero_pow (by have := c.C.α_pos i hi; omega))
  have hlt' : untiltRingNorm V P.ξ (η mm) < 1 := by
    rw [hmm]
    exact hlt₀
  obtain ⟨j, τ, hlift, hmk, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.existsLiftOfPoint V c.n c.S hAC c.C P.ξ η P.dist hFF hti hlt'
  refine ⟨j, τ, hA, hlift, fun a s hs => ⟨(hA _ a.2).1, ?_⟩⟩
  rw [hmk s, hηg a s hs, hg₀]
  rfl

end

theorem existsChartLiftOfUntiltPoint (k : Type u) [CommRing k] [IsLocalRing k] (hM : ModelProperties k) (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ExistsStrictChartWithDimension k)
    (hX : ChartPointExtendsAlongChartMap.{u}) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.ExistsChartLiftOfUntiltPoint k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ hW hAC hCy F₀ hsnc P w hwR hwv hw hlt
  obtain ⟨R₀, hR₀, hc⟩ := hw.2.2
  have h1 := one_not_mem_boundaryIdeal_of_idealNorm_lt_one F₀.toEquivariantBoundaryVariety hR₀ hc hlt
  have hpull := StrictNormalCrossingsStructure.pullback_space_eq F₀.toEquivariantBoundaryVariety F₀.idl hR₀
  obtain ⟨c₀, hc₀, -⟩ := hZ p κ red e mt s t φ hW K 0 F₀ F₀.X F₀.X R₀ (hM.self F₀.toEquivariantBoundaryVariety).1
    (isOpenSubspace_self F₀.toEquivariantBoundaryVariety) hR₀
    (StrictNormalCrossingsStructure.isStrictNormalCrossingsPrincipal_congr hpull.symm (hsnc R₀ hR₀)) (by rw [hpull]; exact h1)
  let c : ZariskiChart p F₀.π F₀.X :=
    { c₀ with pi := fun R hR => by rw [← StrictNormalCrossingsStructure.pullback_space_eq F₀.toEquivariantBoundaryVariety F₀.idl (c₀.sub hR)]; exact c₀.pi R hR }
  obtain ⟨j, τ, h⟩ := exists_isChartLift_of_isCentredAt hM hX hAC hCy F₀.toEquivariantBoundaryVariety c P w hwR hwv hw hlt R₀ hR₀ hc hc₀
  exact ⟨c, j, τ, h⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift
