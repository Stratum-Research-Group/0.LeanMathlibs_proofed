import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniquenessSupplement
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.eq_of_isEvalAt (hloc : ∃ M : Submonoid ℤ, IsLocalization M k) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (v : Fin l → K') (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O c.n l) (ξ : WittVector p O)
    (e e' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V c J vb v q ξ e) (he' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V c J vb v q ξ e') :
    e = e' := by
  obtain ⟨M, hM⟩ := hloc
  have hk : e.comp (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v)) = e'.comp (algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v)) :=
    IsLocalization.ringHom_ext M (RingHom.ext_int _ _)
  have hup : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v := fun s => by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨s, rfl⟩)))
  have hv : ∀ i, v i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v := fun i => by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hinv : ∀ x : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v, ∀ hy : (x : K')⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v, e x = e' x →
      e ⟨_, hy⟩ = e' ⟨_, hy⟩ := by
    intro x hy hx
    by_cases h0 : (x : K') = 0
    · have : (⟨_, hy⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) = 0 := Subtype.ext (by simp [h0])
      rw [this, map_zero, map_zero]
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.map_eq_map_of_mul_eq_one e e' (Subtype.ext (by simp [mul_inv_cancel₀ h0]) : x * ⟨_, hy⟩ = 1) hx
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨s, rfl⟩ | h) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact (he.1 s _).trans (he'.1 s _).symm
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hinv ⟨_, hup _⟩ _ ((he.1 _ (hup _)).trans (he'.1 _ (hup _)).symm)
    · exact (he.2 i _).trans (he'.2 i _).symm
    · exact hinv ⟨_, hv i⟩ _ ((he.2 i (hv i)).trans (he'.2 i (hv i)).symm)
  | algebraMap r => exact congrArg (fun g : k →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ => g r) hk
  | add x y hx hy ihx ihy =>
    show e (⟨x, hx⟩ + ⟨y, hy⟩) = e' (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    show e (⟨x, hx⟩ * ⟨y, hy⟩) = e' (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvalAtUniquenessSupplement
