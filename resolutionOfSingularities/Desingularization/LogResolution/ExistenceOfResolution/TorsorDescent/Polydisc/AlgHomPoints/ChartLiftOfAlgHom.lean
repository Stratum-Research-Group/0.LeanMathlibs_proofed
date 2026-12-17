import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PointOfAlgHomSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ChartLiftOfAlgHom
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (s : c.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') c s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra
  exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨s, rfl⟩)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.var_mem_laurentSubalgebra {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) :
    v i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra
  exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

variable {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (s : S.c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c s ∈ S.toricChartRing :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨_, (S.c.σ s).2, rfl⟩))

variable (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (hRL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
  [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)] (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_of_mem_laurentSubalgebra {x : K'} (hx : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R)
    (hx' : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).η ⟨x, hx⟩ = e ⟨x, hx'⟩ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_eq_of_le ξ hξ _ hRL e (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.comp_inclusion_apply hRL e) hx hx'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_support_mem_space (hfU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R S.f) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R ∈ X'.F.X :=
  S.spec_le _ ⟨_, RingHom.ker_isPrime _, rfl⟩ hfU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.one_mem_boundaryIdeal_ofAlgHom_support (hfU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R S.f)
    (hπ : e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v _⟩ ≠ 0) :
    (1 : K') ∈ X'.F.π (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R := by
  have hA : ∀ a ∈ S.c.A, algebraMap K K' a ∈ S.toricChartRing := fun a ha => by
    obtain ⟨s, hs⟩ := S.c.surj ⟨a, ha⟩
    have h : a = (S.c.σ s : K) := by rw [hs]
    rw [h]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S s
  have hqp : (RingHom.ker (e.comp (Subalgebra.inclusion hRL))).IsPrime := RingHom.ker_isPrime _
  have hπU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt (b := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S _⟩) (fun h => by
      have h' := RingHom.mem_ker.1 h
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.comp_inclusion_apply] at h'
      exact hπ h')
  rw [X'.piEq _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_support_mem_space S hRL ξ hξ e hfU)]
  have hR₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt S.c.A ((RingHom.ker (e.comp (Subalgebra.inclusion hRL))).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.mapToSubalgebra S.c.A S.toricChartRing hA)) ∈
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec S.c.A := ⟨_, Ideal.comap_isPrime _ _, rfl⟩
  have hπmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R
      ((algebraMap K K') '' {g | ∃ R ∈ F₀.X,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R) R ∧ g ∈ F₀.π R}) :=
    Submodule.subset_span ⟨_, ⟨_, S.c.sub hR₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.dominates_comapBase_localizationAt hA hqp, by
      rw [S.c.pi _ hR₀]; exact Submodule.subset_span rfl⟩, rfl⟩
  have h := Submodule.smul_mem _ (⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c))⁻¹, hπU.2.2⟩ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R) hπmem
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) ≠ 0 := hπU.2.1
  have h' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c))⁻¹ * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R
      ((algebraMap K K') '' {g | ∃ R ∈ F₀.X,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R) R ∧ g ∈ F₀.π R}) := h
  rw [inv_mul_cancel₀ hne] at h'
  exact h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isEvalAt_apply_sectionToField {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l} (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom) (s : S.c.S)
    (hs : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) :
    e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c s, hs⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (q.2.1 (S.J s))) := by
  have h := he.1 s hs
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isEvalAt_apply_var {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l} (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom) (i : Fin l)
    (hi : X'.v i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) :
    e ⟨X'.v i, hi⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (S.vb i * q.2.2 i))) := by
  have h := he.2 i hi
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_sectionToField {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l} (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom) (s : S.c.S)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField (K' := K') S.c s ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).η ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c s, h⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ ((q.2.1.toRingHom.comp S.J) s)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_of_mem_laurentSubalgebra S hRL ξ hξ e h (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_laurentSubalgebra S.c X'.v s), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isEvalAt_apply_sectionToField S ξ e he s, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.isChartLift_ofAlgHom (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l} (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom)
    (hlψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift S.c (IsScalarTower.toAlgHom k K K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL)))
      (q.2.1.toRingHom.comp S.J) S.τ := by
  obtain ⟨-, -, -, -, -, -, hle1⟩ := hCy ξ hξ
  have hRaQ : S.toricChartRing ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _
  refine ⟨fun a ha => ?_, hlψ, fun s => ⟨hRaQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S s), (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_sectionToField S hRL ξ hξ e he s _).symm⟩⟩
  obtain ⟨s, hs⟩ := S.c.surj ⟨a, ha⟩
  have h : a = (S.c.σ s : K) := by rw [hs]
  subst h
  refine ⟨hRaQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S s), ?_⟩
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom ξ hξ (e.comp (Subalgebra.inclusion hRL))).seminorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c s) ≤ 1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (hRaQ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.sectionToField_mem_toricChartRing S s)), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ofAlgHom_eval_sectionToField S hRL ξ hξ e he s]
  exact_mod_cast (hle1 _).2 ⟨_, rfl⟩
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.ChartLiftOfAlgHom
