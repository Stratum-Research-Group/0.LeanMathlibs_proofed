import LargeCharacteristic.RegularPIndependent

namespace LargeCharacteristic

open IsLocalRing

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsLocalRing R] [CharP R p] {J : Type*}

theorem RegularPoint.mem_combSubring (F : J → R) (S : Finset R)
    (hS : Subring.closure ((PBasis.combSubring (p := p) F : Set R) ∪ ↑S) = ⊤)
    (hres : ∀ r : R, ∃ w ∈ PBasis.combSubring (p := p) F, r - w ∈ maximalIdeal R)
    {h : ℕ} (z : Fin h → R) (hzW : ∀ i, z i ∈ PBasis.combSubring (p := p) F)
    (hzm : ∀ i, z i ∈ maximalIdeal R) (hz : maximalIdeal R ≤ Ideal.span (Set.range z)) (r : R) :
    r ∈ PBasis.combSubring (p := p) F := by
  classical
  have hp := (Fact.out : p.Prime)
  set W := PBasis.combSubring (p := p) F with hWdef
  let _ : Algebra W R := W.subtype.toAlgebra
  have halg : ∀ w : W, algebraMap W R w = w := fun _ => rfl
  have hint : ∀ x : R, IsIntegral W x := by
    intro x
    refine ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, PBasis.pow_mem x⟩,
      Polynomial.monic_X_pow_sub_C _ hp.ne_zero, ?_⟩
    simp [Polynomial.eval₂_sub, halg]
  have hadj : Algebra.adjoin W (S : Set R) = ⊤ := by
    apply Subalgebra.toSubring_injective
    have hr : Set.range (algebraMap W R) = (W : Set R) := by
      ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact w.2
      · intro hy
        exact ⟨⟨y, hy⟩, rfl⟩
    rw [Algebra.adjoin_eq_ring_closure, Algebra.top_toSubring, hr]
    exact hS
  have hfg : (⊤ : Submodule W R).FG := by
    have := fg_adjoin_of_finite S.finite_toSet (fun x _ => hint x)
    rwa [hadj, Algebra.top_toSubmodule] at this
  set I : Ideal W := (maximalIdeal R).comap W.subtype with hI
  have hIJ : I ≤ Ideal.jacobson ⊥ := by
    intro x hx
    rw [Ideal.mem_jacobson_bot]
    intro y
    have hu : IsUnit ((x * y + 1 : W) : R) := by
      by_contra hnu
      have h1 : ((x * y + 1 : W) : R) ∈ maximalIdeal R := hnu
      have h2 : (x : R) * y ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hx
      have h3 : (1 : R) ∈ maximalIdeal R := by
        have := Ideal.sub_mem _ h1 h2
        simp at this
      exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h3)
    have hmem := PBasis.inv_mem_combSubring F hu.unit (by rw [IsUnit.unit_spec]; exact (x * y + 1).2)
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    change ((x * y + 1 : W) : R) * ((hu.unit⁻¹ : Rˣ) : R) = 1
    exact hu.mul_val_inv
  have hmulI : ∀ x ∈ I • (⊤ : Submodule W R), ∀ a : R, a * x ∈ I • (⊤ : Submodule W R) := by
    intro x hx a
    refine Submodule.smul_induction_on (p := fun x => a * x ∈ I • (⊤ : Submodule W R)) hx ?_ ?_
    · intro c hc n _
      have : a * (c • n) = c • (a * n) := by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [this]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · intro x y hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
  have hmI : ∀ x ∈ maximalIdeal R, x ∈ I • (⊤ : Submodule W R) := by
    intro x hx
    have hx' := hz hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      have : z i = (⟨z i, hzW i⟩ : W) • (1 : R) := by rw [Algebra.smul_def, halg, mul_one]
      rw [this]
      exact Submodule.smul_mem_smul (show (⟨z i, hzW i⟩ : W) ∈ I from hzm i) Submodule.mem_top
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx => exact hmulI x hx a
  have hN : (⊤ : Submodule W R) ≤ Submodule.span W {(1 : R)} := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot hfg hIJ
    intro r _
    obtain ⟨w, hw, hrw⟩ := hres r
    have h1 : r = w + (r - w) := by ring
    rw [h1]
    refine Submodule.mem_sup.mpr ⟨w, ?_, r - w, ?_, rfl⟩
    · exact Submodule.mem_span_singleton.mpr ⟨⟨w, hw⟩, by rw [Algebra.smul_def, halg, mul_one]⟩
    · exact hmI _ hrw
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.mp (hN Submodule.mem_top : r ∈ _)
  rw [← hw, Algebra.smul_def, halg, mul_one]
  exact w.2

end LargeCharacteristic
