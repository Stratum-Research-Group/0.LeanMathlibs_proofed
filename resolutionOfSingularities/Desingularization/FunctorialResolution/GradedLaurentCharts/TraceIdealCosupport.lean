import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.FullConstantField
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.OddIdealDivision
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCosupport
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.exists_uniform_pi_pow_clearing {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} (hπ : AddMonoidAlgebra.single nπ cπ ∈ R)
    (P : R → Prop) (h1 : ∀ t : R, P t → ∃ N : ℕ, (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∈ R) :
    ∀ T : Finset R, (∀ t ∈ T, P t) →
      ∃ N : ℕ, ∀ t ∈ T, (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * (t : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∈ R := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ => ⟨0, fun t ht => absurd ht (Finset.notMem_empty t)⟩
  | insert a T _ ih =>
    intro hT
    obtain ⟨N, hN⟩ := ih fun t ht => hT t (Finset.mem_insert_of_mem ht)
    obtain ⟨M, hM⟩ := h1 a (hT a (Finset.mem_insert_self a T))
    refine ⟨N + M, ?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with e | ht'
    · rw [e]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.pi_pow_mul_mem_mono hπ (Nat.le_add_left M N) hM
    · exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.pi_pow_mul_mem_mono hπ (Nat.le_add_right N M) (hN t ht')

end

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_pi_pow_mem_traceIdeal : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.PowerOfPiInTraceIdeal.{u} := by
  intro k K _ _ _ r R s zG cπ nπ τ Dset dG D hD hI
  have hNoeth : IsNoetherianRing R := hI.2.1
  have hc : cπ ≠ 0 := hI.2.2.2.2.2.2.2.1
  have hπ : AddMonoidAlgebra.single nπ cπ ∈ R := hI.2.2.2.2.2.2.2.2.1
  have hunits := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset := hI.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R := fun D' h => (hunits D' h).2.2.2
  have hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG := (isNoetherianRing_iff.mp hNoeth).noetherian _
  refine hfg.elim fun T hT => ?_
  have hTmem : ∀ t ∈ T, t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R := fun t ht => hT ▸ Ideal.subset_span ht
  have hcl := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.exists_uniform_pi_pow_clearing (D := D) hπ (fun t => t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R)
    (fun t ht => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.exists_pi_pow_mul_mem_of_mem_piInverted hc hπ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_mem_piInverted_of_mem_oddIdeal hD hu hroot t ht)) T hTmem
  refine hcl.elim fun N hN => ?_
  have hmul : ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R,
      (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := by
    intro x hx
    rw [← hT] at hx
    induction hx using Submodule.span_induction with
    | mem y hy => rw [mul_assoc]; exact hN y hy
    | zero => rw [ZeroMemClass.coe_zero, mul_zero]; exact R.zero_mem
    | add y z _ _ hy hz => rw [Subalgebra.coe_add, mul_add]; exact R.add_mem hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm]
      exact R.mul_mem a.2 hy
  have huR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D ∈ R := hu D hD
  have hodd : (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, huR⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R :=
    ⟨Pi.single D 1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChainStep.isHomogeneousOfDegree_single _ _, by rw [Pi.single_eq_same]; exact odd_one⟩
  have hpow : AddMonoidAlgebra.single nπ cπ ^ N ∈ R := R.pow_mem hπ N
  refine ⟨N, hpow, Ideal.subset_span ⟨⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D, huR⟩, hodd, _ ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D, fun g hg => hmul g (Ideal.subset_span hg), ?_⟩⟩
  show (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * ((AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D)
  rw [mul_left_comm, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_coordinate, mul_one]

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCosupport
