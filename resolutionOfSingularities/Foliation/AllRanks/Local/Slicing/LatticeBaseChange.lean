import Mathlib

namespace Foliation.AllRanks.Local.Slicing

open Module

variable {E : Type*} [Field E]

theorem exists_equations_of_subspace_defined_over {k : Type*} [CommRing k] [Algebra k E] (O : Subalgebra k E) (L : Subfield E)
    (hOL : ∀ z ∈ O, z ∈ L) (hL : ∀ z ∈ L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ z = a / b) {n : ℕ}
    (V : Submodule E (Fin n → E)) (hV : ∀ v ∈ V, v ∈ Submodule.span E {w | w ∈ V ∧ ∀ j, w j ∈ L}) :
    ∃ (m : ℕ) (A : Fin m → Fin n → E), (∀ i j, A i j ∈ O) ∧
      (∀ v ∈ V, ∀ i, ∑ j, A i j * v j = 0) ∧
      ∀ w : Fin n → E, (∀ j, w j ∈ L) → (∀ i, ∑ j, A i j * w j = 0) → w ∈ V := by
  classical

  let V₀ : Submodule L (Fin n → L) :=
    { carrier := {w | (fun j => ((w j : L) : E)) ∈ V}
      add_mem' := by
        intro a b ha hb
        have := V.add_mem ha hb
        simpa [Pi.add_def] using this
      zero_mem' := by
        have h0 : (fun j => (((0 : Fin n → L) j : L) : E)) = 0 := by funext j; simp
        show (fun j => (((0 : Fin n → L) j : L) : E)) ∈ V
        rw [h0]; exact V.zero_mem
      smul_mem' := by
        intro c a ha
        have := V.smul_mem (c : E) ha
        simpa [Pi.smul_def] using this }
  let W := V₀.dualAnnihilator
  let m := Module.finrank L W
  let b : Basis (Fin m) L W := Module.finBasis L W
  let a : Fin m → Fin n → L := fun i j => ((b i : Module.Dual L (Fin n → L)) (Pi.single j 1))
  have hφ : ∀ i (w : Fin n → L), (b i : Module.Dual L (Fin n → L)) w = ∑ j, w j * a i j := by
    intro i w
    conv_lhs => rw [show w = ∑ j, w j • (Pi.single j (1 : L) : Fin n → L) by
      ext j'; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, a]

  have hpq : ∀ ij : Fin m × Fin n, ∃ p ∈ O, ∃ q ∈ O, q ≠ 0 ∧ ((a ij.1 ij.2 : L) : E) = p / q :=
    fun ij => hL _ (a ij.1 ij.2).2
  choose p hp q hq hq0 hpq' using hpq
  let c : E := ∏ ij, q ij
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun ij _ => hq0 ij
  refine ⟨m, fun i j => ((a i j : L) : E) * c, fun i j => ?_, ?_, ?_⟩
  · show ((a i j : L) : E) * c ∈ O
    have e : ((a i j : L) : E) * c = p (i, j) * ∏ ij ∈ Finset.univ.erase (i, j), q ij := by
      rw [hpq' (i, j)]
      simp only [c]
      rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ (i, j))]
      field_simp [hq0 (i, j)]
    rw [e]
    exact O.mul_mem (hp _) (Subalgebra.prod_mem _ fun ij _ => hq ij)
  ·
    intro v hv i
    have key : ∀ w ∈ Submodule.span E {w | w ∈ V ∧ ∀ j, w j ∈ L},
        ∑ j, ((a i j : L) : E) * c * w j = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨hwV, hwL⟩ := hw
        let w' : Fin n → L := fun j => ⟨w j, hwL j⟩
        have hw'V : w' ∈ V₀ := by
          show (fun j => ((w' j : L) : E)) ∈ V
          simpa [w'] using hwV
        have h0 : (b i : Module.Dual L (Fin n → L)) w' = 0 :=
          (Submodule.mem_dualAnnihilator _).1 (b i).2 w' hw'V
        rw [hφ] at h0
        have h1 := congrArg (fun z : L => (z : E)) h0
        simp only [w'] at h1
        push_cast at h1
        calc ∑ j, ((a i j : L) : E) * c * w j = c * ∑ j, w j * ((a i j : L) : E) := by
              rw [Finset.mul_sum]; congr 1; funext j; ring
          _ = 0 := by rw [h1, mul_zero]
      | zero => simp
      | add x y _ _ hx hy =>
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul r x _ hx =>
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j, ((a i j : L) : E) * c * (r * x j) = r * ∑ j, ((a i j : L) : E) * c * x j := by
              rw [Finset.mul_sum]; congr 1; funext j; ring
          _ = 0 := by rw [hx, mul_zero]
    exact key v (hV v hv)
  · intro w hwL hw
    let w' : Fin n → L := fun j => ⟨w j, hwL j⟩
    have hzero : ∀ i, (b i : Module.Dual L (Fin n → L)) w' = 0 := by
      intro i
      rw [hφ]
      apply Subtype.ext
      have h1 := hw i
      simp only [w']
      push_cast
      have : c * ∑ j, w j * ((a i j : L) : E) = 0 := by
        rw [← h1, Finset.mul_sum]; congr 1; funext j; ring
      exact (mul_eq_zero.1 this).resolve_left hc0
    have hmem : w' ∈ V₀ := by
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := V₀), Submodule.mem_dualCoannihilator]
      intro φ hφW
      have := b.sum_repr (⟨φ, hφW⟩ : W)
      have e : φ = ∑ i, (b.repr ⟨φ, hφW⟩ i) • (b i : Module.Dual L (Fin n → L)) := by
        have := congrArg (fun t : W => (t : Module.Dual L (Fin n → L))) this
        simp only [Submodule.coe_sum, Submodule.coe_smul] at this
        exact this.symm
      rw [e]
      simp [hzero]
    have : (fun j => ((w' j : L) : E)) ∈ V := hmem
    simpa [w'] using this

theorem subspace_inf_lattice_flat_baseChange {k : Type*} [CommRing k] [Algebra k E] (O O' : Subalgebra k E) (hOO' : O ≤ O')
    (hflat : @Module.Flat O O' _ _ (Subalgebra.inclusion hOO').toRingHom.toAlgebra.toModule)
    (L : Subfield E) (hOL : ∀ z ∈ O, z ∈ L) (hL : ∀ z ∈ L, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ z = a / b) {n : ℕ}
    (V : Submodule E (Fin n → E)) (hV : ∀ v ∈ V, v ∈ Submodule.span E {w | w ∈ V ∧ ∀ j, w j ∈ L})
    (v : Fin n → E) (hv : v ∈ V) (hvO : ∀ j, v j ∈ O') :
    ∃ (r : ℕ) (y : Fin r → E) (w : Fin r → Fin n → E), (∀ l, y l ∈ O') ∧ (∀ l, w l ∈ V ∧ ∀ j, w l j ∈ O) ∧
      v = ∑ l, y l • w l := by
  classical
  letI : Algebra O O' := (Subalgebra.inclusion hOO').toRingHom.toAlgebra
  haveI : Module.Flat O O' := hflat
  obtain ⟨m, A, hAO, hAV, hAw⟩ := exists_equations_of_subspace_defined_over O L hOL hL V hV
  let A' : Matrix (Fin m) (Fin n) O := fun i j => ⟨A i j, hAO i j⟩
  let f : (Fin m → O) →ₗ[O] (Fin n → O) := Matrix.vecMulLinear A'
  let v' : Fin n → O' := fun j => ⟨v j, hvO j⟩
  let x : (Fin n → O) →ₗ[O] O' := Fintype.linearCombination O v'
  have hsmul : ∀ (s : O) (t : O'), ((s • t : O') : E) = (s : E) * (t : E) := fun s t => rfl
  have hxf : x ∘ₗ f = 0 := by
    apply LinearMap.ext
    intro r
    apply Subtype.ext
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, ZeroMemClass.coe_zero, x, f,
      Fintype.linearCombination_apply, Matrix.vecMulLinear_apply]
    push_cast
    simp only [hsmul, Matrix.vecMul, dotProduct, A', v']
    push_cast
    calc ∑ j, (∑ i, (r i : E) * A i j) * v j = ∑ i, (r i : E) * ∑ j, A i j * v j := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hAV v hv]
  obtain ⟨r, a, y, hxy, haf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hxf
  refine ⟨r, fun l => ((y (Finsupp.single l 1) : O') : E),
    fun l j => ((a (Pi.single j 1) l : O) : E), fun l => (y _).2, fun l => ⟨?_, fun j => (a _ l).2⟩, ?_⟩
  · apply hAw _ (fun j => hOL _ (a _ l).2)
    intro i
    have h1 := congrArg (fun g => g (Pi.single i 1)) haf
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, f] at h1
    have e : Matrix.vecMulLinear A' (Pi.single i 1) = ∑ j, A' i j • (Pi.single j 1 : Fin n → O) := by
      ext j'
      simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [e, map_sum] at h1
    have h2 := congrArg (fun g : Fin r →₀ O => ((g l : O) : E)) h1
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero, A'] at h2
    push_cast at h2
    exact h2
  · funext j
    have h1 := congrArg (fun g => g (Pi.single j 1)) hxy
    simp only [LinearMap.comp_apply, x, Fintype.linearCombination_apply_single, one_smul] at h1
    have e : a (Pi.single j 1) = ∑ l, (a (Pi.single j 1) l) • Finsupp.single l (1 : O) := by
      conv_lhs => rw [← Finsupp.univ_sum_single (a (Pi.single j 1))]
      congr 1; funext l
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_sum] at h1
    have h2 := congrArg (fun t : O' => (t : E)) h1
    simp only [map_smul, v'] at h2
    push_cast at h2
    simp only [hsmul] at h2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

end Foliation.AllRanks.Local.Slicing
