import Mathlib
namespace Foliation.CodimOne.ClosedForms.SemisimplePartDerivation end Foliation.CodimOne.ClosedForms.SemisimplePartDerivation

open Polynomial

namespace Foliation.CodimOne.ClosedForms.PowerSeriesAdic

variable {K : Type*} [Field K]

section Inter

variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.comp_aeval_eq_aeval_comp (π : V →ₗ[K] W) (A : Module.End K V) (B : Module.End K W)
    (h : π ∘ₗ A = B ∘ₗ π) (p : K[X]) : π ∘ₗ aeval A p = aeval B p ∘ₗ π := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [_root_.map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  | monomial k a =>
    have hk : ∀ k : ℕ, π ∘ₗ (A ^ k) = (B ^ k) ∘ₗ π := by
      intro k
      induction k with
      | zero => ext; simp
      | succ k ih =>
        rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc, ih,
          LinearMap.comp_assoc, h, LinearMap.comp_assoc]
    simp only [aeval_monomial]
    ext v
    have := LinearMap.congr_fun (hk k) v
    simp only [LinearMap.comp_apply] at this
    simp [Module.End.mul_apply, this, Module.algebraMap_end_apply]

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.aeval_mem_of_mapsTo (T : Module.End K V) (P : Submodule K V) (hT : ∀ v ∈ P, T v ∈ P) (p : K[X]) :
    ∀ v ∈ P, aeval T p v ∈ P := by
  induction p using Polynomial.induction_on with
  | C a => intro v hv; simpa [Module.algebraMap_end_apply] using P.smul_mem a hv
  | add p q hp hq => intro v hv; simpa using P.add_mem (hp v hv) (hq v hv)
  | monomial n a ih =>
    intro v hv
    rw [pow_succ, ← mul_assoc, _root_.map_mul, aeval_X, Module.End.mul_apply]
    exact ih _ (hT v hv)

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.apply_mem_of_mem_adjoin_of_mapsTo (T A : Module.End K V) (hA : A ∈ Algebra.adjoin K {T}) (P : Submodule K V)
    (hT : ∀ v ∈ P, T v ∈ P) : ∀ v ∈ P, A v ∈ P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  obtain ⟨p, rfl⟩ := hA
  exact SemisimplePartDerivation.aeval_mem_of_mapsTo T P hT p

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.isSemisimple_of_surjective_semiconj [FiniteDimensional K V] (π : V →ₗ[K] W) (hπ : Function.Surjective π) (A : Module.End K V)
    (B : Module.End K W) (h : π ∘ₗ A = B ∘ₗ π) (hA : A.IsSemisimple) : B.IsSemisimple := by
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.minpoly_squarefree ?_
  have h1 := SemisimplePartDerivation.comp_aeval_eq_aeval_comp π A B h (minpoly K A)
  rw [minpoly.aeval, LinearMap.comp_zero] at h1
  ext w
  obtain ⟨v, rfl⟩ := hπ w
  have := LinearMap.congr_fun h1 v
  simpa using this.symm

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.isNilpotent_of_surjective_semiconj (π : V →ₗ[K] W) (hπ : Function.Surjective π) (A : Module.End K V)
    (B : Module.End K W) (h : π ∘ₗ A = B ∘ₗ π) (hA : IsNilpotent A) : IsNilpotent B := by
  obtain ⟨k, hk⟩ := hA
  refine ⟨k, ?_⟩
  have h1 := SemisimplePartDerivation.comp_aeval_eq_aeval_comp π A B h (X ^ k)
  simp only [_root_.map_pow, aeval_X, hk, LinearMap.comp_zero] at h1
  ext w
  obtain ⟨v, rfl⟩ := hπ w
  have := LinearMap.congr_fun h1 v
  simpa using this.symm

end Inter

section JC

variable [PerfectField K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.semisimple_mem_adjoin_of_isNilpotent_sub (T S : Module.End K V) (hS : S.IsSemisimple) (hN : IsNilpotent (T - S))
    (hc : Commute S (T - S)) : S ∈ Algebra.adjoin K {T} := by
  obtain ⟨n, -, s, hs, hn, hss, hT⟩ := T.exists_isNilpotent_isSemisimple
  have hTs : Commute T s := Algebra.commute_of_mem_adjoin_self hs
  have hns : Commute n s := by
    have : n = T - s := by rw [hT]; abel
    rw [this]; exact hTs.sub_left (Commute.refl s)
  have := (Module.End.isNilpotent_isSemisimple_unique hN hS hn hss hc.symm hns
    (by rw [sub_add_cancel, hT])).2
  rw [this]; exact hs

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.semisimple_unique_of_isNilpotent_sub (T S S' : Module.End K V) (hS : S.IsSemisimple) (hN : IsNilpotent (T - S))
    (hc : Commute S (T - S)) (hS' : S'.IsSemisimple) (hN' : IsNilpotent (T - S'))
    (hc' : Commute S' (T - S')) : S = S' :=
  (Module.End.isNilpotent_isSemisimple_unique hN hS hN' hS' hc.symm hc'.symm
    (by rw [sub_add_cancel, sub_add_cancel])).2

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.exists_jordanChevalley_mem_adjoin (T : Module.End K V) :
    ∃ S ∈ Algebra.adjoin K {T}, S.IsSemisimple ∧ IsNilpotent (T - S) ∧ Commute S (T - S) := by
  obtain ⟨n, hn', s, hs, hn, hss, hT⟩ := T.exists_isNilpotent_isSemisimple
  refine ⟨s, hs, hss, by rw [show T - s = n by rw [hT]; abel]; exact hn, ?_⟩
  have h1 : Commute T s := Algebra.commute_of_mem_adjoin_self hs
  exact (h1.symm.sub_right (Commute.refl s))

end JC

section Leib

variable {A : Type*} [CommRing A] [Algebra K A]

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.sub_smul_one_pow_mul_eq_sum (D : Module.End K A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) (l μ : K)
    (a b : A) (n : ℕ) :
    ((D - (l + μ) • 1) ^ n) (a * b) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose ij.1 • (((D - l • 1) ^ ij.1) a * ((D - μ • 1) ^ ij.2) b) := by
  have step : ∀ x y : A, (D - (l + μ) • 1) (x * y) = (D - l • 1) x * y + x * (D - μ • 1) y := by
    intro x y
    show D (x * y) - (l + μ) • (x * y) = (D x - l • x) * y + x * (D y - μ • y)
    rw [hD, add_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      (fun i j => ((D - l • 1) ^ i) a * ((D - μ • 1) ^ j) b) n]
    rw [pow_succ', Module.End.mul_apply, ih, _root_.map_sum]
    simp only [map_nsmul, step, nsmul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [pow_succ', Module.End.mul_apply]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [Nat.choose_symm_of_eq_add hij.symm, pow_succ', Module.End.mul_apply]

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.mul_mem_maxGenEigenspace_add (D : Module.End K A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) (l μ : K) (a b : A)
    (ha : a ∈ D.maxGenEigenspace l) (hb : b ∈ D.maxGenEigenspace μ) :
    a * b ∈ D.maxGenEigenspace (l + μ) := by
  rw [Module.End.mem_maxGenEigenspace] at ha hb ⊢
  obtain ⟨k, hk⟩ := ha
  obtain ⟨r, hr⟩ := hb
  refine ⟨k + r, ?_⟩
  rw [SemisimplePartDerivation.sub_smul_one_pow_mul_eq_sum D hD l μ a b]
  refine Finset.sum_eq_zero fun ij hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rcases le_or_gt k ij.1 with h | h
  · rw [show ij.1 = (ij.1 - k) + k by omega, pow_add, Module.End.mul_apply, hk, _root_.map_zero, zero_mul, smul_zero]
  · rw [show ij.2 = (ij.2 - r) + r by omega, pow_add, Module.End.mul_apply, hr, _root_.map_zero, mul_zero, smul_zero]

variable [IsAlgClosed K] [FiniteDimensional K A]

theorem _root_.Foliation.CodimOne.ClosedForms.SemisimplePartDerivation.semisimple_leibniz_of_isNilpotent_sub (D S : Module.End K A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (hS : S.IsSemisimple) (hN : IsNilpotent (D - S)) (hc : Commute D S) :
    ∀ a b, S (a * b) = S a * b + a * S b := by
  have hfs : S.IsFinitelySemisimple := hS.isFinitelySemisimple
  have hact : ∀ (l : K) (x : A), x ∈ D.maxGenEigenspace l → S x = l • x := fun l x hx =>
    Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hx hc hfs hN
  have htop := Module.End.iSup_maxGenEigenspace_eq_top D
  have hpair : ∀ (l μ : K) (a b : A), a ∈ D.maxGenEigenspace l → b ∈ D.maxGenEigenspace μ →
      S (a * b) = S a * b + a * S b := by
    intro l μ a b ha hb
    rw [hact _ _ (SemisimplePartDerivation.mul_mem_maxGenEigenspace_add D hD l μ a b ha hb), hact l a ha, hact μ b hb, add_smul, smul_mul_assoc,
      mul_smul_comm]
  intro a b
  have hb' : b ∈ ⨆ μ, D.maxGenEigenspace μ := by rw [htop]; trivial
  have ha' : a ∈ ⨆ l, D.maxGenEigenspace l := by rw [htop]; trivial
  refine Submodule.iSup_induction _ (motive := fun b => S (a * b) = S a * b + a * S b) hb' ?_ (by simp) ?_
  · intro μ b hb
    refine Submodule.iSup_induction _ (motive := fun a => S (a * b) = S a * b + a * S b) ha' ?_ (by simp) ?_
    · intro l a ha; exact hpair l μ a b ha hb
    · intro x y hx hy; simp only [add_mul, _root_.map_add, hx, hy]; abel
  · intro x y hx hy; simp only [mul_add, _root_.map_add, hx, hy]; abel

end Leib

end Foliation.CodimOne.ClosedForms.PowerSeriesAdic
