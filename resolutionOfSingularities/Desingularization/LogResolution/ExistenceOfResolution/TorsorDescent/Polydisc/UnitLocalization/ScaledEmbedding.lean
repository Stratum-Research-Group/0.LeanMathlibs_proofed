import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowTruncation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
open scoped BigOperators
open NNReal
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.hasSubst_scaledEmbedding (n₀ l : ℕ) (ρ : O) :
    MvPowerSeries.HasSubst (fun i : Fin n₀ => (algebraMap (WittVector p O) (MvPowerSeries (Fin (n₀ + l))
      (WittVector p O)) (WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i))) :=
  ⟨fun s => by simp, fun d => Set.toFinite _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding (n₀ l : ℕ) (ρ : O) :
    MvPowerSeries (Fin n₀) (WittVector p O) →ₐ[WittVector p O] MvPowerSeries (Fin (n₀ + l)) (WittVector p O) :=
  MvPowerSeries.substAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.hasSubst_scaledEmbedding n₀ l ρ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding_X (n₀ l : ℕ) (ρ : O) (i : Fin n₀) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding n₀ l ρ (MvPowerSeries.X i) = algebraMap (WittVector p O) (MvPowerSeries (Fin (n₀ + l))
      (WittVector p O)) (WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i) :=
  MvPowerSeries.substAlgHom_X _ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding_distinguishedPowerSeries (n₀ l : ℕ) (ρ π₀ : O) (h : MvPowerSeries (Fin n₀) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding n₀ l ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding n₀ l ρ h) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries
  rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.oneAddVarXUnit (n₀ l : ℕ) (j : Fin l) : (MvPowerSeries (Fin (n₀ + l)) (WittVector p O))ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + MvPowerSeries.X (Fin.natAdd n₀ j) : MvPowerSeries (Fin (n₀ + l)) (WittVector p O))).unit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.coe_oneAddVarXUnit (n₀ l : ℕ) (j : Fin l) : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.oneAddVarXUnit (p := p) (O := O) n₀ l j : MvPowerSeries (Fin (n₀ + l))
    (WittVector p O))) = 1 + MvPowerSeries.X (Fin.natAdd n₀ j) := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion (n₀ l : ℕ) (ρ : O) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n₀ l) : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) :=
  F.sum fun J g => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding n₀ l ρ g * ((∏ j, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.oneAddVarXUnit n₀ l j) ^ (J j) : (MvPowerSeries (Fin (n₀ + l)) (WittVector p O))ˣ) :
    MvPowerSeries (Fin (n₀ + l)) (WittVector p O))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.map_coe_prod_zpow_eq_of_map_eq {ι M M' R : Type*} [Fintype ι] [CommMonoid M] [CommMonoid M'] [CommMonoid R]
    (f : M →* R) (g : M' →* R) (a : ι → Mˣ) (b : ι → M'ˣ) (hab : ∀ i, f (a i) = g (b i)) (J : ι → ℤ) :
    f ((∏ i, a i ^ J i : Mˣ) : M) = g ((∏ i, b i ^ J i : M'ˣ) : M') := by
  rw [← Units.coe_map f, ← Units.coe_map g, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, map_zpow]
  congr 1
  exact Units.ext (by simpa using hab i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.mk_laurentValue_eq_mk_laurentExpansion (n₀ l : ℕ) (ρ : O) (ψ' : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) →ₐ[WittVector p O]
    WittVector p O) (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O n₀ l) (hq : ∀ g, ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.scaledEmbedding n₀ l ρ g) = q.2.1 g) (I : Ideal (WittVector p O))
    (hγ : ∀ j, Ideal.Quotient.mk I (WittVector.teichmuller p (q.2.2 j : O)) =
      Ideal.Quotient.mk I (ψ' (1 + MvPowerSeries.X (Fin.natAdd n₀ j))))
    (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n₀ l) : Ideal.Quotient.mk I (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue F q) = Ideal.Quotient.mk I (ψ' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion n₀ l ρ F)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.laurentExpansion
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  rw [map_mul, map_mul, map_mul, hq]
  congr 1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.map_coe_prod_zpow_eq_of_map_eq (Ideal.Quotient.mk I).toMonoidHom ((Ideal.Quotient.mk I).toMonoidHom.comp
    ψ'.toRingHom.toMonoidHom) (fun i => Units.map (WittVector.teichmuller p) (q.2.2 i)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.oneAddVarXUnit n₀ l)
    (fun i => by simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.coe_oneAddVarXUnit] using hγ i) J
  simpa using this

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization.ScaledEmbedding
