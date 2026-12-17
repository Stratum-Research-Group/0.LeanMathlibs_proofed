import Foliation.AllRanks.Global.Assembly.StronglyGoodAlongLocalMapAbstract
import Foliation.AllRanks.Global.Assembly.SaturationAlongFlatMap
import Foliation.AllRanks.Global.Assembly.TopLayerStatements
import Foliation.Statement.RationalCharts
import Foliation.Curves.GaloisCharts.SaturationRestrictedDerivation
import Foliation.CodimOne.PowerSeries.TranscendenceBasisDualDerivations

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing

section Basis
variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

theorem exists_coeffs_of_basis (TT : Submodule R N) {ι : Type*} [Fintype ι] (bs : Module.Basis ι R TT) :
    ∀ X ∈ TT, ∃ c : ι → R, X = ∑ l, c l • (bs l : N) := by
  intro X hX
  refine ⟨bs.repr ⟨X, hX⟩, ?_⟩
  have h2 := congrArg Subtype.val (bs.sum_repr ⟨X, hX⟩)
  rw [Submodule.coe_sum] at h2
  simpa using h2.symm

theorem basis_coeffs_eq_zero (TT : Submodule R N) {ι : Type*} [Fintype ι] (bs : Module.Basis ι R TT) :
    ∀ c : ι → R, ∑ l, c l • (bs l : N) = 0 → ∀ l, c l = 0 := by
  intro c hc
  have h : ∑ l, c l • bs l = 0 := Subtype.ext (by rw [Submodule.coe_sum]; simpa using hc)
  exact Fintype.linearIndependent_iff.1 bs.linearIndependent c h

end Basis

section DerSum
variable {k R M : Type*} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module R M] [Module k M]
  [IsScalarTower k R M]

theorem derivation_sum_smul_apply_of_module {ι : Type*} (s : Finset ι) (c : ι → R) (D : ι → Derivation k R M) (x : R) :
    (∑ l ∈ s, c l • D l) x = ∑ l ∈ s, c l • D l x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]; rfl

end DerSum

section Field
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem exists_common_denominator (A : Subalgebra k K) (hfr : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    {ι : Type*} (s : Finset ι) (v : ι → K) : ∃ Δ ∈ A, Δ ≠ 0 ∧ ∀ j ∈ s, Δ * v j ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, one_ne_zero, by simp⟩
  | insert j s hj ih =>
    obtain ⟨Δ, hΔ, hΔ0, h⟩ := ih
    obtain ⟨a, ha, b, hb, hb0, hv⟩ := hfr (v j)
    refine ⟨Δ * b, A.mul_mem hΔ hb, mul_ne_zero hΔ0 hb0, ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have e : Δ * b * v i = Δ * a := by rw [hv]; field_simp
      rw [e]; exact A.mul_mem hΔ ha
    · have e : Δ * b * v i = b * (Δ * v i) := by ring
      rw [e]; exact A.mul_mem hb (h i hi)

theorem derivation_div (D : Derivation k K K) (a b : K) (hb : b ≠ 0) : D (a / b) = b⁻¹ * (D a - a / b * D b) := by
  have h := D.leibniz b (a / b)
  have e : b * (a / b) = a := by field_simp
  rw [e, smul_eq_mul, smul_eq_mul] at h
  rw [h]; field_simp; ring

variable (A O : Subalgebra k K)

theorem derivation_mem_of_generators (hAO : A ≤ O) {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (D : Derivation k K K) (hD : ∀ i, D (x i) ∈ O) : ∀ a ∈ A, D a ∈ O := by
  intro a ha
  rw [← hx] at ha
  induction ha using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hD i
  | algebraMap c => rw [D.map_algebraMap]; exact O.zero_mem
  | add y z _ _ hy hz => rw [map_add]; exact O.add_mem hy hz
  | mul y z hy' hz' hy hz =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact O.add_mem (O.mul_mem (hAO (hx ▸ hy')) hz) (O.mul_mem (hAO (hx ▸ hz')) hy)

theorem derivation_mem_of_generators_fraction (hAO : A ≤ O) {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    (D : Derivation k K K) (hD : ∀ i, D (x i) ∈ O) : ∀ z ∈ O, D z ∈ O := by
  have hA := derivation_mem_of_generators A O hAO x hx D hD
  intro z hz
  obtain ⟨a, ha, b, hb, hb0, hbi, rfl⟩ := hO z hz
  rw [derivation_div D a b hb0]
  exact O.mul_mem hbi (O.sub_mem (hA a ha) (O.mul_mem hz (hA b hb)))

theorem derivation_eq_zero_of_generators {n : ℕ} (x : Fin n → K) (hx : Algebra.adjoin k (Set.range x) = A)
    (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    (D : Derivation k K K) (hD : ∀ i, D (x i) = 0) : ∀ z ∈ O, D z = 0 := by
  have hA : ∀ a ∈ A, D a = 0 := by
    intro a ha
    rw [← hx] at ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hD i
    | algebraMap c => exact D.map_algebraMap c
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | mul y z _ _ hy hz => rw [D.leibniz, hy, hz, smul_zero, smul_zero, add_zero]
  intro z hz
  obtain ⟨a, ha, b, hb, hb0, -, rfl⟩ := hO z hz
  rw [derivation_div D a b hb0, hA a ha, hA b hb, mul_zero, sub_zero, mul_zero]

end Field

theorem exists_common_denominator_notMem_prime {k E : Type*} [Field k] [Field E] [Algebra k E] (C : Subalgebra k E) (p : Ideal C)
    [p.IsPrime] (w : E → E) (t : Finset E) (h : ∀ c ∈ t, ∃ s : C, s ∉ p ∧ (s : E) * w c ∈ C) :
    ∃ s0 : C, s0 ∉ p ∧ ∀ c ∈ t, (s0 : E) * w c ∈ C := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1, fun h1 => (‹p.IsPrime›).ne_top ((Ideal.eq_top_iff_one _).2 h1), by simp⟩
  | insert j t hj ih =>
    obtain ⟨s0, hs0, h0⟩ := ih (fun c hc => h c (Finset.mem_insert_of_mem hc))
    obtain ⟨s, hs, hsj⟩ := h j (Finset.mem_insert_self j t)
    refine ⟨s0 * s, fun hm => ((‹p.IsPrime›).mem_or_mem hm).elim hs0 hs, ?_⟩
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((s0 * s : C) : E) * w c = (s0 : E) * ((s : E) * w c) := by push_cast; ring
      rw [e]; exact C.mul_mem s0.2 hsj
    · have e : ((s0 * s : C) : E) * w c = (s : E) * ((s0 : E) * w c) := by push_cast; ring
      rw [e]; exact C.mul_mem s.2 (h0 c hc)

end Foliation.AllRanks.Global.Assembly
