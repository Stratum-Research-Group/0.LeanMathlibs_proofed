import Foliation.AllRanks.Global.InvariantIdeals.LogarithmicDerivationsExtended
import Foliation.AllRanks.Global.InvariantIdeals.DerivationPreservesIntermediateFields
import Foliation.AllRanks.Global.InvariantIdeals.AdmissibleCoverFiniteness
import Foliation.AllRanks.Global.InvariantIdeals.SeidenbergBlowupCharts
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification

section Flat

theorem exists_base_solutions_of_flat {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (G : κ → ι → R) (v : ι → R')
    (hv : ∀ l, ∑ i, algebraMap R R' (G l i) * v i = 0) :
    ∃ (m : ℕ) (c : Fin m → R') (u : Fin m → ι → R), (∀ t l, ∑ i, G l i * u t i = 0) ∧
      ∀ i, v i = ∑ t, c t * algebraMap R R' (u t i) := by
  let f : (κ → R) →ₗ[R] (ι → R) := ∑ l, (LinearMap.proj l : (κ → R) →ₗ[R] R).smulRight (G l)
  let x : (ι → R) →ₗ[R] R' := ∑ i, (LinearMap.proj i : (ι → R) →ₗ[R] R).smulRight (v i)
  have hx : ∀ w, x w = ∑ i, algebraMap R R' (w i) * v i := by
    intro w
    simp [x, LinearMap.sum_apply, Algebra.smul_def]
  have hf : ∀ l, f (Pi.single l 1) = G l := by
    intro l
    simp [f, LinearMap.sum_apply, Pi.single_apply]
  have hxf : x ∘ₗ f = 0 := by
    apply LinearMap.pi_ext
    intro l r
    have : (Pi.single l r : κ → R) = r • Pi.single l 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    rw [LinearMap.comp_apply, this, map_smul, map_smul, hf, hx, hv, smul_zero, LinearMap.zero_apply]
  obtain ⟨m, a, y, hxy, haf⟩ := Module.Flat.exists_factorization_of_comp_eq_zero_of_free hxf
  have hy : ∀ z : Fin m →₀ R, y z = ∑ t, algebraMap R R' (z t) * y (Finsupp.single t 1) := by
    intro z
    conv_lhs => rw [← Finsupp.univ_sum_single z]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finsupp.smul_single_one, map_smul, Algebra.smul_def]
  have hGdecomp : ∀ l, G l = ∑ i, G l i • (Pi.single i 1 : ι → R) := by
    intro l
    ext j
    simp [Pi.single_apply]
  refine ⟨m, fun t => y (Finsupp.single t 1), fun t i => a (Pi.single i 1) t, ?_, ?_⟩
  · intro t l
    have h0 : a (G l) = 0 := by
      rw [← hf l, ← LinearMap.comp_apply, haf, LinearMap.zero_apply]
    rw [hGdecomp l, map_sum] at h0
    have h1 := congrArg (fun z : Fin m →₀ R => z t) h0
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h1
    exact h1
  · intro i
    have h1 : v i = x (Pi.single i 1) := by
      rw [hx]
      simp [Pi.single_apply]
    rw [h1, hxy, LinearMap.comp_apply, hy]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [mul_comm]

end Flat

section Chain

theorem derivation_aeval_eq_sum_pderiv {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (θ : Derivation k A A) (x : σ → A) (q : MvPolynomial σ k) :
    θ (MvPolynomial.aeval x q) = ∑ j, MvPolynomial.aeval x (MvPolynomial.pderiv j q) * θ (x j) := by
  induction q using MvPolynomial.induction_on with
  | C r => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp]
    simp only [Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.aeval_X, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm]

end Chain

section Denom

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem exists_common_denominator (C : Subalgebra k E) (s : Finset E) (hs : ∀ x ∈ s, x ∈ fractionFieldIn C) :
    ∃ d ∈ C, d ≠ 0 ∧ ∀ x ∈ s, d * x ∈ C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, C.one_mem, one_ne_zero, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨d, hd, hd0, hds⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨r, hr, b, hb, hb0, hab⟩ := exists_div_ne_zero_of_mem_fractionFieldIn a (hs a (Finset.mem_insert_self a s))
    refine ⟨d * b, C.mul_mem hd hb, mul_ne_zero hd0 hb0, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have : d * b * x = d * r := by rw [hab]; field_simp
      rw [this]; exact C.mul_mem hd hr
    · have : d * b * x = b * (d * x) := by ring
      rw [this]; exact C.mul_mem hb (hds x hx)

variable [CharZero k]

theorem derivation_eq_of_eq_on_generators (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (C : Subalgebra k E)
    (hKC : K ≤ fractionFieldIn C) {ι : Type*} (x : ι → E) (hx : Algebra.adjoin k (Set.range x) = C)
    (θ₁ θ₂ : Derivation k E E) (h : ∀ i, θ₁ (x i) = θ₂ (x i)) : θ₁ = θ₂ :=
  derivation_ext_of_agree_on_chart K hK C hKC θ₁ θ₂ (fun c hc => by
    have hs : Set.EqOn θ₁ θ₂ (Set.range x) := by
      rintro _ ⟨i, rfl⟩
      exact h i
    exact Derivation.eqOn_adjoin (R := k) hs (by rw [hx]; exact hc))

theorem derivation_mapsTo_of_generators (C : Subalgebra k E) {ι : Type*} (x : ι → E) (hx : Algebra.adjoin k (Set.range x) = C)
    (θ : Derivation k E E) (h : ∀ i, θ (x i) ∈ C) : ∀ c ∈ C, θ c ∈ C := by
  intro c hc
  have hc' : c ∈ Algebra.adjoin k (Set.range x) := by rw [hx]; exact hc
  have key : ∀ y ∈ Algebra.adjoin k (Set.range x), y ∈ C ∧ θ y ∈ C := by
    intro y hy
    refine Algebra.adjoin_induction (hx := hy) ?_ ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨by rw [← hx]; exact Algebra.subset_adjoin ⟨i, rfl⟩, h i⟩
    · intro r
      exact ⟨C.algebraMap_mem r, by rw [Derivation.map_algebraMap]; exact C.zero_mem⟩
    · intro a b _ _ ha hb
      exact ⟨C.add_mem ha.1 hb.1, by rw [map_add]; exact C.add_mem ha.2 hb.2⟩
    · intro a b _ _ ha hb
      refine ⟨C.mul_mem ha.1 hb.1, ?_⟩
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact C.add_mem (C.mul_mem ha.1 hb.2) (C.mul_mem hb.1 ha.2)
  exact (key c hc').2

end Denom

end Foliation.AllRanks.Global.InvariantIdeals
