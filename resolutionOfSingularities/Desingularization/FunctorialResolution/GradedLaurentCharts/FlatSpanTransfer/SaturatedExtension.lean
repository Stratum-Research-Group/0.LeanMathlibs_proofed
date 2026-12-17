import Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.AdjoinSpan
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.SaturatedExtension
section

variable {k : Type*} [Field k] {L L' : Type*} [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L']

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.flat_of_saturated_extension (Ψ : L →+* L') (R X : Subalgebra k L) (R' X' : Subalgebra k L') (s : L)
    (hsR : s ∈ R) (hsu : IsUnit s) (hRX : R ≤ X) (hX : ∀ x ∈ X, ∃ N : ℕ, s ^ N * x ∈ R)
    (hR'X' : R' ≤ X') (hspan : ∀ x' ∈ X', x' ∈ Submodule.span R' (Ψ '' (X : Set L)))
    (ψ : R →+* R') (hψ : ∀ x : R, (ψ x : L') = Ψ x) (hfl : ψ.Flat)
    (ψ' : X →+* X') (hψ' : ∀ x : X, (ψ' x : L') = Ψ x) : ψ'.Flat := by
  let _ : Algebra R R' := ψ.toAlgebra
  have : Module.Flat R R' := hfl
  let _ : Algebra X X' := ψ'.toAlgebra
  show Module.Flat X X'
  have hsm : ∀ (a : X) (y : X'), ((a • y : X') : L') = Ψ a * y := fun a y => by
    rw [Algebra.smul_def, Subalgebra.coe_mul, RingHom.algebraMap_toAlgebra, hψ']
  have hsmR : ∀ (a : R) (y : R'), ((a • y : R') : L') = Ψ a * y := fun a y => by
    rw [Algebra.smul_def, Subalgebra.coe_mul, RingHom.algebraMap_toAlgebra, hψ]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hrel => ?_
  choose n b g hx using fun i => Submodule.mem_span_set'.mp (hspan _ (x i).2)
  choose ξ hξ hξe using fun i p => (g i p).2
  choose Nf hNf using fun i => hX _ (f i).2
  choose Nξ hNξ using fun i p => hX _ (hξ i p)
  let N : ℕ := ∑ i, (Nf i + ∑ p, Nξ i p)
  have hNi : ∀ i, Nf i + ∑ p, Nξ i p ≤ N := fun i =>
    Finset.single_le_sum (f := fun i => Nf i + ∑ p, Nξ i p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hN1 : ∀ i, Nf i ≤ N := fun i => le_trans (Nat.le_add_right _ _) (hNi i)
  have hN2 : ∀ i p, Nξ i p ≤ N := fun i p => le_trans (le_trans (Finset.single_le_sum
    (f := fun p => Nξ i p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)) (Nat.le_add_left _ _)) (hNi i)
  let F : (Σ i, Fin (n i)) → R := fun σ => ⟨(s ^ N * f σ.1) * (s ^ N * ξ σ.1 σ.2),
    R.mul_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.pow_mul_mem_of_le R hsR (hNf _) (hN1 _)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.pow_mul_mem_of_le R hsR (hNξ _ _) (hN2 _ _))⟩
  let y : (Σ i, Fin (n i)) → R' := fun σ => b σ.1 σ.2
  have h0 : ∑ i, Ψ (f i : L) * (x i : L') = 0 := by
    have h1 := congrArg (fun w : X' => (w : L')) hrel
    simp only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, hsm] at h1
    exact h1
  have hrel' : ∑ σ, F σ • y σ = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero]
    calc (∑ σ, ((F σ • y σ : R') : L'))
        = ∑ i, ∑ p, Ψ s ^ N * Ψ s ^ N * (Ψ (f i) * ((b i p : L') * Ψ (ξ i p))) := by
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
          rw [hsmR]
          simp only [F, y, map_mul, map_pow]
          ring
      _ = Ψ s ^ N * Ψ s ^ N * ∑ i, Ψ (f i) * (x i : L') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hx i, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, ← hξe]
      _ = 0 := by rw [h0, mul_zero]
  have ht : Module.IsTrivialRelation F y := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel'
  refine ht.elim fun K hK => hK.elim fun a ha => ha.elim fun y' hy' => ?_
  refine ⟨K, fun i j => ∑ p, (⟨ξ i p, hξ i p⟩ : X) * Subalgebra.inclusion hRX (a ⟨i, p⟩ j),
    fun j => Subalgebra.inclusion hR'X' (y' j), fun i => ?_, fun j => ?_⟩
  · apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum, ← hx i]
    calc ∑ p, b i p • (g i p : L') = ∑ p, ∑ j, Ψ (a ⟨i, p⟩ j) * (y' j : L') * Ψ (ξ i p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have e := hy'.1 ⟨i, p⟩
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.subalgebra_smul_eq_mul, ← hξe, show b i p = y ⟨i, p⟩ from rfl, e, AddSubmonoidClass.coe_finsetSum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsmR]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsm, Subalgebra.coe_inclusion, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Subalgebra.coe_mul, Subalgebra.coe_inclusion, map_mul]
          ring
  · apply Subtype.ext
    have hz : ∑ σ, (F σ : L) * (a σ j : L) = 0 := by
      have h1 := congrArg (fun w : R => (w : L)) (hy'.2 j)
      simp only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero, Subalgebra.coe_mul] at h1
      exact h1
    have key : s ^ N * s ^ N * (∑ i, (f i : L) * ∑ p, ξ i p * (a ⟨i, p⟩ j : L)) =
        ∑ σ, (F σ : L) * (a σ j : L) := by
      rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [F]
      ring
    have hE := (IsUnit.mul_right_eq_zero ((hsu.pow N).mul (hsu.pow N))).mp (key.trans hz)
    rw [ZeroMemClass.coe_zero, ← hE, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
    congr 1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.FlatSpanTransfer.SaturatedExtension
