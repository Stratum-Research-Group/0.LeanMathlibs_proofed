import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PointOfRingHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints (le_normalization mapToSubalgebra dominates_comapBase_localizationAt)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem toExtensionField_mem_laurentSubalgebra {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (a : c.A) :
    toExtensionField (K' := K') c a ∈ laurentSubalgebra (k := k) c v := by
  unfold laurentSubalgebra; exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, rfl⟩)))

theorem var_mem_laurentSubalgebra {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) {l : ℕ} (v : Fin l → K') (i : Fin l) :
    v i ∈ laurentSubalgebra (k := k) c v := by
  unfold laurentSubalgebra; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem toExtensionField_mem_chartRing (S : PolydiscData V F₀ N X' P) (a : S.c.A) : toExtensionField (K' := K') S.c a ∈ S.chartRing :=
  le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨_, a.2, rfl⟩))

variable (S : PolydiscData V F₀ N X' P) (hRL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) (ξ : WittVector p O) (hξ : IsDistinguished V ξ)
  [IsDomain (UntiltRing V ξ)] (e : laurentSubalgebra (k := k) S.c X'.v →+* UntiltField V ξ)

noncomputable def evalChartRing : S.chartRing →+* UntiltField V ξ := e.comp (Subalgebra.inclusion hRL).toRingHom

variable (hadm : ∀ i, untiltFieldNorm V ξ (evalChartRing S hRL ξ e (algebraMap k S.chartRing (t i))) < 1)
  (hbdd : ∀ c : k, untiltFieldNorm V ξ (evalChartRing S hRL ξ e (algebraMap k S.chartRing c)) ≤ 1)

noncomputable def pointOfEval : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t := pointOfRingHom ξ hξ (evalChartRing S hRL ξ e) t hadm hbdd

theorem pointOfEval_support : (pointOfEval S hRL ξ hξ e hadm hbdd).R = localizationAt S.chartRing (RingHom.ker (evalChartRing S hRL ξ e)) := rfl

theorem pointOfEval_eval_of_mem_laurentSubalgebra {x : K'} (hx : x ∈ (pointOfEval S hRL ξ hξ e hadm hbdd).R) (hx' : x ∈ laurentSubalgebra (k := k) S.c X'.v) :
    (pointOfEval S hRL ξ hξ e hadm hbdd).η ⟨x, hx⟩ = e ⟨x, hx'⟩ :=
  pointOfRingHom_eval_eq_of_extension ξ hξ _ t hadm hbdd hRL e (fun a => comp_inclusion_apply hRL e a) hx hx'

theorem pointOfEval_support_mem_space (hfU : IsUnitIn (pointOfEval S hRL ξ hξ e hadm hbdd).R S.f) : (pointOfEval S hRL ξ hξ e hadm hbdd).R ∈ X'.F.X :=
  S.spec_le _ ⟨_, RingHom.ker_isPrime _, rfl⟩ hfU

theorem one_mem_boundaryIdeal_pointOfEval_support (hfU : IsUnitIn (pointOfEval S hRL ξ hξ e hadm hbdd).R S.f)
    (hπ : e ⟨toExtensionField S.c (boundaryMonomial S.c), toExtensionField_mem_laurentSubalgebra S.c X'.v _⟩ ≠ 0) :
    (1 : K') ∈ X'.F.π (pointOfEval S hRL ξ hξ e hadm hbdd).R := by
  have hA : ∀ a ∈ S.c.A, algebraMap K K' a ∈ S.chartRing := fun a ha => toExtensionField_mem_chartRing S ⟨a, ha⟩
  have hqp : (RingHom.ker (evalChartRing S hRL ξ e)).IsPrime := RingHom.ker_isPrime _
  have hπU : IsUnitIn (pointOfEval S hRL ξ hξ e hadm hbdd).R (toExtensionField S.c (boundaryMonomial S.c)) :=
    isUnitIn_localizationAt (b := ⟨toExtensionField S.c (boundaryMonomial S.c), toExtensionField_mem_chartRing S _⟩)
      (fun h => hπ ((comp_inclusion_apply hRL e _).symm.trans (RingHom.mem_ker.1 h)))
  rw [X'.piEq _ (pointOfEval_support_mem_space S hRL ξ hξ e hadm hbdd hfU)]
  have hR₀ : localizationAt S.c.A ((RingHom.ker (evalChartRing S hRL ξ e)).comap (mapToSubalgebra S.c.A S.chartRing hA)) ∈
      spec S.c.A := ⟨_, Ideal.comap_isPrime _ _, rfl⟩
  have hπmem : toExtensionField (K' := K') S.c (boundaryMonomial S.c) ∈ Submodule.span (pointOfEval S hRL ξ hξ e hadm hbdd).R
      ((algebraMap K K') '' {g | ∃ R ∈ F₀.X,
        Dominates (comapBase (pointOfEval S hRL ξ hξ e hadm hbdd).R) R ∧ g ∈ F₀.π R}) :=
    Submodule.subset_span ⟨_, ⟨_, S.c.sub hR₀, dominates_comapBase_localizationAt hA hqp, by
      rw [S.c.pi _ hR₀]; exact Submodule.subset_span rfl⟩, rfl⟩
  have h := Submodule.smul_mem _ (⟨(toExtensionField S.c (boundaryMonomial S.c))⁻¹, hπU.2.2⟩ : (pointOfEval S hRL ξ hξ e hadm hbdd).R) hπmem
  have hne : toExtensionField (K' := K') S.c (boundaryMonomial S.c) ≠ 0 := hπU.2.1
  have h' : (toExtensionField (K' := K') S.c (boundaryMonomial S.c))⁻¹ * toExtensionField S.c (boundaryMonomial S.c) ∈ Submodule.span (pointOfEval S hRL ξ hξ e hadm hbdd).R
      ((algebraMap K K') '' {g | ∃ R ∈ F₀.X,
        Dominates (comapBase (pointOfEval S hRL ξ hξ e hadm hbdd).R) R ∧ g ∈ F₀.π R}) := h
  rw [inv_mul_cancel₀ hne] at h'
  exact h'

theorem pointOfEval_eval_toExtensionField {q : PolydiscPoint p O S.c.n l} (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e) (a : S.c.A) (s : S.c.S)
    (hs : Ideal.Quotient.mk _ s = S.c.fch.ι a) (h : toExtensionField (K' := K') S.c a ∈ (pointOfEval S hRL ξ hξ e hadm hbdd).R) :
    (pointOfEval S hRL ξ hξ e hadm hbdd).η ⟨toExtensionField S.c a, h⟩ =
      algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ ((q.2.1.toRingHom.comp S.J) s)) := by
  rw [pointOfEval_eval_of_mem_laurentSubalgebra S hRL ξ hξ e hadm hbdd h (toExtensionField_mem_laurentSubalgebra S.c X'.v a), he.1 a s hs]
  rfl

theorem isChartLift_pointOfEval (hCy : UntiltFieldIsValued V) {q : PolydiscPoint p O S.c.n l} (he : IsEvalAt V S.c S.J S.vb X'.v q ξ e)
    (hlψ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V S.c.C (q.2.1.toRingHom.comp S.J) S.τ) :
    IsChartLift S.c (IsScalarTower.toAlgHom k K K') (pointOfEval S hRL ξ hξ e hadm hbdd) (q.2.1.toRingHom.comp S.J) S.τ := by
  obtain ⟨-, -, -, -, -, -, hle1⟩ := hCy ξ hξ
  have hRaQ : S.chartRing ≤ (pointOfEval S hRL ξ hξ e hadm hbdd).R := le_localizationAt _ _
  refine ⟨fun a ha => ?_, hlψ, fun a s hs => ⟨hRaQ (toExtensionField_mem_chartRing S a), (pointOfEval_eval_toExtensionField S hRL ξ hξ e hadm hbdd he a s hs _).symm⟩⟩
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (S.c.fch.ι ⟨a, ha⟩)
  refine ⟨hRaQ (toExtensionField_mem_chartRing S ⟨a, ha⟩), ?_⟩
  show (pointOfEval S hRL ξ hξ e hadm hbdd).seminorm (toExtensionField S.c ⟨a, ha⟩) ≤ 1
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm
  rw [dif_pos (hRaQ (toExtensionField_mem_chartRing S ⟨a, ha⟩)), pointOfEval_eval_toExtensionField S hRL ξ hξ e hadm hbdd he ⟨a, ha⟩ s hs]
  exact_mod_cast (hle1 _).2 ⟨_, rfl⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.PointOfEvaluation
