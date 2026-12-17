import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ChartPackageData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ProductChartFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.AwayEquivProductChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.RationalFunctionFieldCounterexample
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartEtaleSeparable
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartCoordinateCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace PBasisOfProductChart

def reindexEquiv (r m e0 n : ℕ) : Fin r ⊕ Fin m ⊕ Fin (e0 + n) ≃ (Fin r ⊕ Fin m ⊕ Fin e0) ⊕ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm).trans
    (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumAssoc _ _ _).symm

theorem sumElim_append_eq_comp {K : Type*} {r m e0 n : ℕ} (X : Fin r → K) (θ : Fin m → K) (φ : Fin e0 → K) (γ : Fin n → K) :
    Sum.elim X (Sum.elim θ (Fin.append φ γ)) = Sum.elim (Sum.elim X (Sum.elim θ φ)) γ ∘ reindexEquiv r m e0 n := by
  funext x
  rcases x with k | i | j
  · simp [reindexEquiv]
  · simp [reindexEquiv]
  · induction j using Fin.addCases with
    | left a => simp [reindexEquiv]
    | right b => simp [reindexEquiv]

theorem isPBasisRing_append_matrix_mul_X (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {d N : ℕ} {c : Fin d → R} (hc : IsPBasisOfRing p c)
    (G : Matrix (Fin N) (Fin N) R) (hG : IsUnit G.det) : IsPBasisOfRing p (Fin.append
      (fun i => (MvPolynomial.C (c i) : MvPolynomial (Fin N) R)) fun b => ∑ b', MvPolynomial.C (G b b') * MvPolynomial.X b') := by
  let f : Matrix (Fin N) (Fin N) R → MvPolynomial (Fin N) R →ₐ[R] MvPolynomial (Fin N) R := fun M =>
    MvPolynomial.aeval fun b => ∑ b', MvPolynomial.C (M b b') * MvPolynomial.X b'
  have hf : ∀ M M' : Matrix (Fin N) (Fin N) R, M * M' = 1 → (f M').comp (f M) = AlgHom.id _ _ := fun M M' h => by
    refine MvPolynomial.algHom_ext fun b => ?_
    have h1 : ∀ b', f M' (MvPolynomial.C (M b b') * MvPolynomial.X b') =
        ∑ c, MvPolynomial.C (M b b' * M' b' c) * MvPolynomial.X c := fun b' => by
      rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      simp only [f, MvPolynomial.aeval_X, Finset.mul_sum, MvPolynomial.C_mul, mul_assoc]
    have h2 : f M (MvPolynomial.X b) = ∑ b', MvPolynomial.C (M b b') * MvPolynomial.X b' := MvPolynomial.aeval_X _ _
    rw [AlgHom.comp_apply, h2, map_sum, Finset.sum_congr rfl fun b' _ => h1 b', Finset.sum_comm, AlgHom.id_apply,
      Finset.sum_eq_single b]
    · rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h, Matrix.one_apply_eq, map_one, one_mul]
    · intro c _ hc
      rw [← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h, Matrix.one_apply_ne hc.symm, map_zero, zero_mul]
    · simp
  let e := AlgEquiv.ofAlgHom (f G) (f G⁻¹) (hf _ _ (Matrix.nonsing_inv_mul G hG)) (hf _ _ (Matrix.mul_nonsing_inv G hG))
  have := (isPBasisOfRing_map_ringEquiv_iff (p := p) e.toRingEquiv _).2 (PBasisPair.isPBasisOfRing_mvPolynomial (N := N) hc)
  convert this using 1
  funext i
  induction i using Fin.addCases with
  | left i => simp [e, f]
  | right i => simp [e, f]

set_option synthInstance.maxHeartbeats 80000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_isPBasisRing_prodChart (p : ℕ) [Fact p.Prime] {kb Kb KY : Type u} [Field kb] [CharP kb p] [Field Kb] [Field KY] [Algebra kb Kb]
    [Algebra kb KY] (ib : Kb →ₐ[kb] KY) (Rb : Subalgebra kb Kb) {d N : ℕ} (β : Fin N → KY) {c : Fin d → Rb}
    (hc : IsPBasisOfRing p c) (G : Matrix (Fin N) (Fin N) Rb) (hG : IsUnit G.det) (h : MvPolynomial (Fin N) Rb)
    (hind : AlgebraicIndependent ib.fieldRange β) (hh : h ≠ 0) :
    ∃ z : Fin (d + N) → productChart ib β Rb (MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) h)),
      IsPBasisOfRing p z ∧ ∀ i, (z i : KY) = Fin.append (fun i => ib (c i)) (fun b => ∑ b', ib (G b b' : Kb) * β b') i := by
  haveI : CharP Rb p := charP_of_injective_algebraMap (algebraMap kb _).injective _
  obtain ⟨e, he⟩ := WeightedHomogeneity.awayEquivProductChart kb Kb KY N ib β Rb h hind hh
  haveI := charP_of_injective_algebraMap (algebraMap kb (productChart ib β Rb
    (MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp Rb.val.toRingHom) h)))).injective p
  haveI : CharP (Localization.Away h) p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  refine ⟨_, (isPBasisOfRing_map_ringEquiv_iff (p := p) e _).2 (CompletedCoordinateChart.PBasisLocalization.isPBasisOfRing_localization (S := Localization.Away h)
    p (Submonoid.powers h) (isPBasisRing_append_matrix_mul_X p hc G hG)), fun i => ?_⟩
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact he.1 _
  | right i =>
    simp only [Fin.append_right]
    have hs := map_sum (((Subalgebra.val _).toRingHom.comp e.toRingHom).comp (algebraMap (MvPolynomial (Fin N) Rb) _))
      (fun b' => MvPolynomial.C (G i b') * MvPolynomial.X b') Finset.univ
    refine hs.trans (Finset.sum_congr rfl fun b' _ => (RingHom.map_mul _ _ _).trans ?_)
    exact congrArg₂ (· * ·) (he.1 _) (he.2 _)

end PBasisOfProductChart

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem exists_pBasis_prodChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] :
    ChartCoordsArePBasis Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L KY _ _ ib N1 β G h hind htop hh hdet
  obtain ⟨⟨hm, hpb⟩, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.tiltChartEtaleSeparable Vp Λ kb red t FV TD ek L.doubleChart
  have hX := (tiltChartCoordinatesCompatible Vp Λ kb red t FV TD ek L.doubleChart).1
  have hq : ringExpChar kb = p := by haveI : ExpChar kb p := ExpChar.prime Fact.out; exact ringExpChar.eq kb p
  rw [hq] at hpb
  haveI : CharP KY p := charP_of_injective_algebraMap (algebraMap kb _).injective _
  obtain ⟨z, h1, hz⟩ := PBasisOfProductChart.exists_isPBasisRing_prodChart p ib L.doubleChart.D.Rb β hpb G hdet h hind hh
  let σ : ∀ r m n : ℕ, Fin (r + (m + n)) ≃ Fin r ⊕ Fin m ⊕ Fin n := fun r m n =>
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let E := (σ _ _ _).trans ((PBasisOfProductChart.reindexEquiv TD.r L.doubleChart.zc.n L.doubleChart.P.e N1).trans
    ((Equiv.sumCongr (σ _ _ _).symm (Equiv.refl _)).trans finSumFinEquiv))
  have h2 := EtaleSeparableCoordinates.isPBasisRing_comp_equiv E h1
  have hv : ∀ i, (z (E i) : KY) = (mixedCoordinates L ib β G (fun i => ib (L.doubleChart.radiusCoord i))).finCoords i := fun i => by
    refine (hz (E i)).trans ?_
    obtain ⟨x, rfl⟩ := (σ _ _ _).symm.surjective i
    have hall : ∀ {r} (C : MixedCoordinates KY r) x, C.finCoords ((σ _ _ _).symm x) = C.allCoords x := fun C x =>
      congrArg C.allCoords ((σ _ _ _).apply_symm_apply x)
    have hall' : ∀ x, L.doubleChart.mixedCoord.finCoords ((σ _ _ _).symm x) = L.doubleChart.mixedCoord.allCoords x := fun x =>
      congrArg L.doubleChart.mixedCoord.allCoords ((σ _ _ _).apply_symm_apply x)
    refine Eq.trans ?_ (hall (mixedCoordinates L ib β G (fun i => ib (L.doubleChart.radiusCoord i))) x).symm
    have hE : ∀ x, E ((σ _ _ _).symm x) = finSumFinEquiv (Sum.map (σ _ _ _).symm id (PBasisOfProductChart.reindexEquiv _ _ _ _ x)) := fun x => by
      simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
    have hl : ∀ y, Fin.append (fun i => ib (L.doubleChart.mixedCoord.finCoords i)) (fun b => ∑ b', ib (G b b' : TD.Kb) * β b')
        (finSumFinEquiv (Sum.map (σ _ _ _).symm id y)) =
        Sum.elim (fun y => ib (L.doubleChart.mixedCoord.allCoords y)) (fun b => ∑ b', ib (G b b' : TD.Kb) * β b') y := by
      rintro (y | y)
      · exact (Fin.append_left _ _ _).trans (congrArg ib (hall' y))
      · exact Fin.append_right _ _ _
    refine (congrArg _ (hE x)).trans ((hl _).trans ?_)
    have h1 : (fun y => ib (L.doubleChart.mixedCoord.allCoords y)) = Sum.elim (fun k => ib (TD.tiltCoord k))
        (Sum.elim (fun i => ib (L.doubleChart.radiusCoord i)) (fun k => ib (L.doubleChart.unitCoord k))) := by
      funext y
      rcases y with k | i | k
      exacts [congrArg ib (hX k), rfl, rfl]
    rw [h1]
    exact (congrFun (PBasisOfProductChart.sumElim_append_eq_comp _ _ _ _) x).symm
  have hfr := (productChartIsFGWithFractionField kb TD.Kb KY N1 ib β L.doubleChart.D.Rb (L.evalAt ib β h) (tiltAffineRing_fg_and_exists_eq_div L.doubleChart).1 (tiltAffineRing_fg_and_exists_eq_div L.doubleChart).2 htop).2
  have hF : IsFractionRing (productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h)) KY := IsFractionRing.of_field _ KY fun x => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  have hm' : ∀ i, (mixedCoordinates L ib β G (fun i => ib (L.doubleChart.radiusCoord i))).finCoords i ∈ productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h) :=
    fun i => hv i ▸ (z (E i)).2
  have h3 : IsPBasisOfRing p (fun i => (⟨_, hm' i⟩ : productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h))) :=
    (funext fun i => Subtype.ext (hv i) : (fun i => z (E i)) = fun i => ⟨_, hm' i⟩) ▸ h2
  refine ⟨?_, hm', hq.symm ▸ h3⟩
  unfold MixedCoordsIsPBasis; rw [hq]
  exact PBasisExamples.isPBasisOfRing_algebraMap_fractionRing (K := KY) h3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
