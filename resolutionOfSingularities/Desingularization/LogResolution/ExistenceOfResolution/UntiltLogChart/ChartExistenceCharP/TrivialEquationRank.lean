import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.AlgebraicAdjoin
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.ChartOverFiniteTypeIntAlgebra
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.IndependenceOfKernel
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.TrivialEquationRank
section

open MvPolynomial

universe u

section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.isNoetherianRing_ulift_zmod (p : ℕ) [Fact p.Prime] : IsNoetherianRing (ULift.{u} (ZMod p)) :=
  isNoetherianRing_of_ringEquiv (ZMod p) ULift.ringEquiv.symm

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.finiteType_ulift_zmod (p : ℕ) : Algebra.FiniteType ℤ (ULift.{u} (ZMod p)) := by
  refine Algebra.FiniteType.of_surjective (Algebra.ofId ℤ _) ?_
  intro y
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective y.down
  exact ⟨z, ULift.ext (by simpa using hz)⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.finiteType_zmod (p : ℕ) : Algebra.FiniteType ℤ (ZMod p) := by
  refine Algebra.FiniteType.of_surjective (Algebra.ofId ℤ _) ?_
  intro y
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective y
  exact ⟨z, by simpa using hz⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.trdeg_eq_rank_of_trivialEquation (kb : Type u) [CommRing kb] [IsNoetherianRing kb]
    (hsurj : Function.Surjective (Int.castRingHom kb))
    (K : Type u) [Field K] [Algebra kb K] [FaithfulSMul kb K] (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb K)
    (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (hg : c.C.g = 0) : Algebra.trdeg kb K = c.n := by
  classical
  have hFF : c.C.equation p = (p : c.S) := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, hg]
  have hker : RingHom.ker c.σ = Ideal.span {(p : c.S)} := by rw [c.ker, hFF]
  have hP : (Ideal.span {(p : c.S)}).IsPrime := hker ▸ RingHom.ker_isPrime c.σ
  have hpA : c.σ (p : c.S) = 0 := (RingHom.mem_ker).1 (hker ▸ Ideal.subset_span rfl)
  have hpK : (p : K) = 0 := by
    have := congrArg (fun a : c.A => (a : K)) hpA
    simpa using this
  have hpkb : (p : kb) = 0 := by
    apply (FaithfulSMul.algebraMap_injective kb K)
    rw [map_natCast, map_zero]; exact hpK
  have hkb : ∀ z : ℤ, (z : ZMod p) = 0 → (z : kb) = 0 := by
    intro z hz
    obtain ⟨w, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).1 hz
    push_cast; rw [hpkb, zero_mul]
  have : Nontrivial kb := (algebraMap kb K).domain_nontrivial
  letI : Algebra (MvPolynomial (Fin c.n) ℤ) c.S := c.C.τ.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin c.n) ℤ) c.S := c.C.etale
  have : Algebra.EssFiniteType (MvPolynomial (Fin c.n) ℤ) c.S := c.C.eft
  letI : Algebra c.S c.A := c.σ.toAlgebra
  letI : Algebra (MvPolynomial (Fin c.n) ℤ) c.A := (c.σ.comp c.C.τ).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin c.n) ℤ) c.S c.A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallyUnramified (MvPolynomial (Fin c.n) ℤ) c.A :=
    Algebra.FormallyUnramified.of_surjective (IsScalarTower.toAlgHom (MvPolynomial (Fin c.n) ℤ) c.S c.A) c.surj
  have : Algebra.EssFiniteType (MvPolynomial (Fin c.n) ℤ) c.A :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom (MvPolynomial (Fin c.n) ℤ) c.S c.A) c.surj
  have : IsFractionRing c.A K := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isNoetherianRing_and_isIntegrallyClosed_of_isNormalAffineChart c.chart).2.1
  have : Algebra.FormallyEtale c.A K := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors c.A)
  have : Algebra.EssFiniteType c.A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors c.A)
  set ρ : MvPolynomial (Fin c.n) ℤ →+* K := (algebraMap c.A K).comp (c.σ.comp c.C.τ) with hρ
  letI : Algebra (MvPolynomial (Fin c.n) ℤ) K := ρ.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin c.n) ℤ) c.A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hU : Algebra.FormallyUnramified (MvPolynomial (Fin c.n) ℤ) K :=
    Algebra.FormallyUnramified.comp (MvPolynomial (Fin c.n) ℤ) c.A K
  have hE : Algebra.EssFiniteType (MvPolynomial (Fin c.n) ℤ) K :=
    Algebra.EssFiniteType.comp (MvPolynomial (Fin c.n) ℤ) c.A K
  have hρ0 : ∀ f, ρ f = 0 → MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0 := by
    intro f hf
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.comap_span_p_eq (S := c.S) p hP f
    rw [← hker, RingHom.mem_ker]
    apply Subtype.val_injective
    exact hf
  have hind := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.algebraicIndependent_of_ker (n := c.n) kb p hsurj hkb ρ hρ0
  have halg := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.isAlgebraic_adjoin (n := c.n) kb ρ hU hE
  have hb : IsTranscendenceBasis kb (fun i => ρ (X i)) := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at this
  rw [← this]

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.TrivialEquationRank
