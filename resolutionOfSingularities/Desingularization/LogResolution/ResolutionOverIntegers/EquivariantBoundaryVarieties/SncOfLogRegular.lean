import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def laurentMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  simp only [laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem isUnitIn_of_one_mem_spanIn_singleton {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ spanIn R {m}) :
    IsUnitIn R m := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have ha' : (a : K) * m = 1 := ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at ha'
  refine ⟨hm, hm0, ?_⟩
  have hinv : m⁻¹ = (a : K) := inv_eq_of_mul_eq_one_left ha'
  rw [hinv]
  exact a.2

theorem eq_zero_of_one_mem_radicalIn {R : Subalgebra k K} {T : Set K} (C : LogCoordinates R T) (h1 : (1 : K) ∈ radicalIn R T)
    (a : Fin C.r → ℤ) : a = 0 := by
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  have hmo : ∀ b ∈ C.Q, IsUnitIn R (laurentMonomial C.e b) → b = 0 := by
    intro b hb hu
    refine C.inj b hb 0 C.Q.zero_mem _ hu ?_
    show laurentMonomial C.e b = laurentMonomial C.e b * laurentMonomial C.e 0
    rw [laurentMonomial_zero, mul_one]
  have h0 : a₀ = 0 := by
    apply hmo a₀ ha₀
    rw [hrad] at h1
    obtain ⟨-, n, hn⟩ := h1
    rw [one_pow] at hn
    exact isUnitIn_of_one_mem_spanIn_singleton (C.mem a₀ ha₀) hn
  have hQ : ∀ b ∈ C.Q, b = 0 := by
    intro b hb
    obtain ⟨n, hn⟩ := hord b hb
    rw [h0, smul_zero, zero_sub] at hn
    apply hmo b hb
    refine ⟨C.mem b hb, laurentMonomial_ne_zero _ _, ?_⟩
    have hmem := C.mem (-b) hn
    rw [show ((∏ i, C.e i ^ (-b) i : Kˣ) : K) = laurentMonomial C.e (-b) from rfl, laurentMonomial_neg] at hmem
    exact hmem
  have hcl : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ := by
    rw [AddSubgroup.closure_le]
    intro b hb
    exact (AddSubgroup.mem_bot).2 (hQ b hb)
  rw [C.gen] at hcl
  exact (AddSubgroup.mem_bot).1 (hcl (AddSubgroup.mem_top a))

theorem isSncAt_of_isLogRegular_of_one_mem_radicalIn {π : IdealSheaf k K} {R : Subalgebra k K} (hG : IsLogRegular π R) (h1 : (1 : K) ∈ radicalIn R (π R)) :
    IsSncAt π R := by
  obtain ⟨C⟩ := hG
  refine ⟨C, fun a => ?_⟩
  have ha := eq_zero_of_one_mem_radicalIn C h1 a
  subst ha
  simp [C.Q.zero_mem]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
