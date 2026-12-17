import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem normValuation_eq_nnnorm (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem exists_eq_div_of_mem_centerRing (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) :
    ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) L B ∧ ∃ g ∈ B, ∃ h ∈ B, ‖h‖₊ = 1 ∧ f = g / h := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  have hc : f ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hc
  exact ⟨κ, B, hB, g, hg, h, hh, h1, rfl⟩

theorem nnnorm_le_one_of_mem_centerRing (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : ‖f‖₊ ≤ 1 := by
  obtain ⟨_, B, hB, g, hg, h, hh, h1, rfl⟩ := exists_eq_div_of_mem_centerRing C hf
  rw [nnnorm_div, h1, div_one]
  exact hB.2.1 g hg

theorem inv_mem_centerRing_of_nnnorm_eq_one (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : e⁻¹ ∈ C.R := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hc : e ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact he
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hc
  have hg1 : ‖g‖₊ = 1 := by
    rw [nnnorm_div] at h1
    rw [normValuation_eq_nnnorm] at hh1
    rwa [hh1, div_one] at h1
  show (g / h)⁻¹ ∈ (C.R : Set Ω)
  rw [hR, inv_div]
  exact ⟨h, hh, g, hg, hg1, rfl⟩

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ centerSubalgebra (normValuation Ω) B := fun f hf =>
  ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem centerRing_le_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) L) {N : ℕ} (a : Fin N → Ω) : C.R ≤ centerSubalgebraSupAdjoin C a :=
  le_sup_left.trans (le_centerSubalgebra _)

theorem monomialCoords_ne_zero (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem isMonomial_of_nnnorm_eq_one (C : ValuationChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : C.IsMonomial e :=
  ⟨e, he, h1, 0, by simp⟩

theorem isMonomial_mul (C : ValuationChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) : C.IsMonomial (f * g) := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  obtain ⟨e', he', he1', b, rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], a + b, ?_⟩
  have hx : ∀ i, C.x i ^ (a + b) i = C.x i ^ a i * C.x i ^ b i := fun i => zpow_add₀ (monomialCoords_ne_zero C i) _ _
  simp only [hx, Finset.prod_mul_distrib]
  ring

theorem isMonomial_inv (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  refine ⟨e⁻¹, inv_mem_centerRing_of_nnnorm_eq_one C he he1, by rw [map_inv₀, he1, inv_one], -a, ?_⟩
  simp only [mul_inv, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem isMonomial_zpow (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (n : ℤ) : C.IsMonomial (f ^ n) := by
  have hn : ∀ m : ℕ, C.IsMonomial (f ^ m) := by
    intro m
    induction m with
    | zero => simpa using isMonomial_of_nnnorm_eq_one C (one_mem C.R) (by simp)
    | succ m ih => rw [pow_succ]; exact isMonomial_mul C ih hf
  cases n with
  | ofNat m => simpa using hn m
  | negSucc m => rw [zpow_negSucc]; exact isMonomial_inv C (hn _)

theorem isMonomial_prod (C : ValuationChart (normValuation Ω) L) {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, C.IsMonomial (f i)) :
    C.IsMonomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMonomial_of_nnnorm_eq_one C (one_mem C.R) (by simp)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isMonomial_mul C (hf i (Finset.mem_insert_self _ _))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem isMonomial_of_isDominatedBy {C C' : ValuationChart (normValuation Ω) L} (h : C.IsDominatedBy C') {f : Ω} (hf : C.IsMonomial f) : C'.IsMonomial f := by
  obtain ⟨e, he, he1, a, rfl⟩ := hf
  exact isMonomial_mul C' (isMonomial_of_nnnorm_eq_one C' (h.1.1 he) he1)
    (isMonomial_prod C' _ _ fun i _ => isMonomial_zpow C' (h.2 i) _)

end MonomialElements
end Desingularization.LogResolution.PushedBall
