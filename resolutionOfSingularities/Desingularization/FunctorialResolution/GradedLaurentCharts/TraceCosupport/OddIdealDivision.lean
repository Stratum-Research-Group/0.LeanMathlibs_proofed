import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.OddIdealDivision
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.single_mul_monomialInverse {c : K} (hc : c ≠ 0) (n : Fin r → ℤ) :
    (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse
  rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc,
    AddMonoidAlgebra.one_def]

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate (D : Fin r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r := AddMonoidAlgebra.single (-(Pi.single D 1)) 1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_coordinate (D : Fin r) : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D = 1 := by
  unfold _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate
  rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.exists_pi_pow_mul_mem_of_mem_piInverted {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} (hc : cπ ≠ 0)
    (hπ : AddMonoidAlgebra.single nπ cπ ∈ R) :
    ∀ y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ, ∃ N : ℕ, (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * y ∈ R := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    refine hx.elim (fun hxR => ⟨0, ?_⟩) (fun hxi => ⟨1, ?_⟩)
    · rw [pow_zero, one_mul]; exact hxR
    · rw [Set.mem_singleton_iff.mp hxi, pow_one, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.single_mul_monomialInverse hc]; exact R.one_mem
  | algebraMap a => exact ⟨0, by rw [pow_zero, one_mul]; exact R.algebraMap_mem a⟩
  | add x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun M hM => ⟨N + M, ?_⟩
    rw [mul_add]
    refine R.add_mem ?_ ?_
    · rw [pow_add, mul_comm (_ ^ N) (_ ^ M), mul_assoc]
      exact R.mul_mem (R.pow_mem hπ M) hN
    · rw [pow_add, mul_assoc]
      exact R.mul_mem (R.pow_mem hπ N) hM
  | mul x y _ _ hx hy =>
    refine hx.elim fun N hN => hy.elim fun M hM => ⟨N + M, ?_⟩
    rw [pow_add, show (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _ ^ M * (x * y) =
      (_ ^ N * x) * (_ ^ M * y) by ring]
    exact R.mul_mem hN hM

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.pi_pow_mul_mem_mono {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    (hπ : AddMonoidAlgebra.single nπ cπ ∈ R) {y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} {N M : ℕ} (hNM : N ≤ M)
    (h : (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * y ∈ R) :
    (AddMonoidAlgebra.single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ M * y ∈ R := by
  rw [← Nat.sub_add_cancel hNM, pow_add, mul_assoc]
  exact R.mul_mem (R.pow_mem hπ _) h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_mem_piInverted_of_mem_oddElements {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ} {Dset : Finset (Fin r)}
    {D : Fin r}
    (hD : D ∈ Dset) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) :
    ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := by
  intro g hg
  have hsub : ∀ x ∈ R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  refine hg.elim fun n hn => ?_
  have H := hroot g g.2 n hn.1
  refine H.elim fun v hv => ?_
  refine hv.2.elim fun v' hv' => ?_
  refine hv'.2.elim fun g0 hg0 => ?_
  have he := hg0.2.2.2.2
  have h2 : Int.toNat (n D % 2) = 1 := by rw [Int.odd_iff.mp hn.2]; rfl
  rw [he, ← Finset.mul_prod_erase Dset _ hD, h2, pow_one]
  rw [show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D * (∏ x ∈ Dset.erase D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate x ^ Int.toNat (n x % 2)) * v * g0) =
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D) * (∏ x ∈ Dset.erase D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate x ^ Int.toNat (n x % 2)) * v * g0 by ring,
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_coordinate, one_mul]
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ hv.1) hg0.1
  refine Subalgebra.prod_mem _ fun x hx =>
    Subalgebra.pow_mem _ (hsub _ (hu x (Finset.mem_of_mem_erase hx))) _

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_mem_piInverted_of_mem_oddIdeal {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K} {nπ : Fin r → ℤ}
    {Dset : Finset (Fin r)} {D : Fin r}
    (hD : D ∈ Dset) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate D * (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := by
  have hsub : ∀ x ∈ R, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted R cπ nπ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.inverseCoordinate_mul_mem_piInverted_of_mem_oddElements hD hu hroot y hy
  | zero => rw [ZeroMemClass.coe_zero, mul_zero]; exact Subalgebra.zero_mem _
  | add y z _ _ hy hz => rw [Subalgebra.coe_add, mul_add]; exact Subalgebra.add_mem _ hy hz
  | smul a y _ hy =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm]
    exact Subalgebra.mul_mem _ (hsub _ a.2) hy

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceCosupport.OddIdealDivision
