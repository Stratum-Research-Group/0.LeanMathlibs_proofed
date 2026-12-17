import Mathlib

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open Module

variable {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

theorem exists_basis_nilpotent_strictTriangular : ∀ (n : ℕ) (M : Type v) [AddCommGroup M] [Module V M] (e : Basis (Fin n) V M) (f : Module.End V M),
    IsNilpotent f → ∃ b : Basis (Fin n) V M, ∀ l, f (b l) ∈ Submodule.span V (b '' {i | i < l}) := by
  intro n
  induction n with
  | zero => intro M _ _ e f _; exact ⟨e, fun l => l.elim0⟩
  | succ n ih =>
    intro M _ _ e f hf
    classical
    have : Module.Free V M := Module.Free.of_basis e
    have : Module.Finite V M := Module.Finite.of_basis e

    have hdet : LinearMap.det f = 0 := by
      obtain ⟨r, hr⟩ := hf
      have := congrArg LinearMap.det hr
      rw [map_pow, LinearMap.det_zero' e] at this
      exact pow_eq_zero_iff (n := r) (by rintro rfl; simp at this) |>.1 this
    obtain ⟨v0, hv0, hv0k⟩ : ∃ v0 : Fin (n+1) → V, v0 ≠ 0 ∧ (LinearMap.toMatrix e e f).mulVec v0 = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.2 (by rw [LinearMap.det_toMatrix]; exact hdet)
    set u := e.equivFun.symm v0 with hu
    have hfu : f u = 0 := by
      apply e.equivFun.injective
      rw [map_zero, Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr e e f, hu, ← Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply, hv0k]

    have hne : ∃ i, v0 i ≠ 0 := by by_contra h; push Not at h; exact hv0 (funext h)
    obtain ⟨k, hk, hmin⟩ : ∃ k, v0 k ≠ 0 ∧ ∀ i, v0 k ∣ v0 i := by
      obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => IsDiscreteValuationRing.addVal V (v0 i)) Finset.univ_nonempty
      refine ⟨k, ?_, fun i => (IsDiscreteValuationRing.addVal_le_iff_dvd).1 (hk i (Finset.mem_univ _))⟩
      obtain ⟨i, hi⟩ := hne
      intro h0
      have := hk i (Finset.mem_univ _)
      rw [h0, AddValuation.map_zero] at this
      exact hi ((IsDiscreteValuationRing.addVal_eq_top_iff).1 (top_le_iff.1 this))
    choose d hd using hmin
    set w := e.equivFun.symm d with hw
    have hwk : e.repr w k = 1 := by
      have : v0 k = v0 k * d k := hd k
      have h1 : d k = 1 := mul_left_cancel₀ hk (by rw [mul_one]; exact this.symm)
      rw [hw, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, h1]
    have hdw : u = v0 k • w := by
      apply e.equivFun.injective
      rw [map_smul, hu, hw, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      ext i; rw [Pi.smul_apply, smul_eq_mul, ← hd i]
    have hfw : f w = 0 := by
      have : v0 k • f w = 0 := by rw [← map_smul, ← hdw, hfu]
      exact (smul_eq_zero.1 this).resolve_left hk

    set C := LinearMap.ker (e.coord k) with hC
    have hpC : ∀ m, m - (e.coord k m) • w ∈ C := fun m => by
      rw [hC, LinearMap.mem_ker, map_sub, map_smul, Basis.coord_apply, Basis.coord_apply, hwk, smul_eq_mul, mul_one, sub_self]
    let p : M →ₗ[V] C := LinearMap.codRestrict C (LinearMap.id - (LinearMap.smulRight (e.coord k) w)) fun m => by
      simpa using hpC m
    have hp : ∀ m, (p m : M) = m - (e.coord k m) • w := fun m => by simp [p]
    have hpw : p w = 0 := Subtype.ext (by rw [hp, Basis.coord_apply, hwk, one_smul, sub_self]; rfl)
    have hpc : ∀ c : C, p c = c := fun c => Subtype.ext (by
      rw [hp, show e.coord k c = 0 from c.2, _root_.zero_smul, sub_zero])

    have hCsp : ∀ c ∈ C, c ∈ Submodule.span V (Set.range fun j : Fin n => e (k.succAbove j)) := by
      intro c hc
      rw [← e.sum_repr c, Fin.sum_univ_succAbove _ k, show e.repr c k = 0 from hc, _root_.zero_smul, zero_add]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hmemC : ∀ j, e (k.succAbove j) ∈ C := fun j => by
      rw [hC, LinearMap.mem_ker, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, if_neg (Fin.succAbove_ne k j)]
    let eC : Basis (Fin n) V C := Basis.mk (v := fun j => ⟨e (k.succAbove j), hmemC j⟩)
      (by
        refine LinearIndependent.of_comp C.subtype ?_
        exact (e.linearIndependent.comp _ (Fin.succAbove_right_injective)))
      (by
        rintro ⟨c, hc⟩ -
        obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun V).1 (hCsp c hc)
        have : (⟨c, hc⟩ : C) = ∑ j, a j • (⟨e (k.succAbove j), hmemC j⟩ : C) := Subtype.ext (by
          rw [Submodule.coe_sum]; exact ha.symm)
        rw [this]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

    let g : Module.End V C := p ∘ₗ f ∘ₗ C.subtype
    have hfp : ∀ m, f (p m) = f m := fun m => by rw [hp, map_sub, map_smul, hfw, smul_zero, sub_zero]
    have hg : ∀ r : ℕ, ∀ c : C, (g ^ r) c = p ((f ^ r) c) := by
      intro r; induction r with
      | zero => intro c; simp [hpc]
      | succ r ihr => intro c; rw [pow_succ', Module.End.mul_apply, ihr, pow_succ', Module.End.mul_apply]; simp [g, hfp]
    have hgn : IsNilpotent g := by
      obtain ⟨r, hr⟩ := hf
      exact ⟨r, LinearMap.ext fun c => by rw [hg, hr]; simp⟩
    obtain ⟨b', hb'⟩ := ih C eC g hgn

    let bv : Fin (n+1) → M := Fin.cons w fun j => (b' j : M)
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero, Finsupp.zero_apply] at hwk; exact zero_ne_one hwk
    have hli : LinearIndependent V bv := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have h1 := congrArg p ha
      rw [Fin.sum_univ_succ, map_add, map_sum, map_zero] at h1
      simp only [bv, Fin.cons_zero, Fin.cons_succ, map_smul, hpw, smul_zero, zero_add, hpc] at h1
      have h2 : ∀ j : Fin n, a j.succ = 0 := by
        have := (Fintype.linearIndependent_iff.1 b'.linearIndependent) (fun j : Fin n => a j.succ) (by
          exact Subtype.ext (by simpa using congrArg Subtype.val h1))
        exact this
      have h3 : a 0 • w = 0 := by
        rw [Fin.sum_univ_succ] at ha
        simpa [bv, h2] using ha
      intro i
      refine Fin.cases ((smul_eq_zero.1 h3).resolve_right hw0) (fun j => h2 j) i
    have hsp : ⊤ ≤ Submodule.span V (Set.range bv) := by
      refine fun m _ => ?_
      have hm : m = (e.coord k m) • w + (p m : M) := by rw [hp]; abel
      rw [hm]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) ?_
      have : (p m : M) ∈ Submodule.map C.subtype (Submodule.span V (Set.range b')) := ⟨p m, by rw [b'.span_eq]; trivial, rfl⟩
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j.succ, rfl⟩
    refine ⟨Basis.mk hli hsp, fun l => ?_⟩
    rw [Basis.mk_apply]
    refine Fin.cases ?_ (fun l' => ?_) l
    · simp [bv, hfw]
    · simp only [bv, Fin.cons_succ]
      have e1 : f (b' l' : M) = (e.coord k (f (b' l'))) • w + (g (b' l') : M) := by
        simp only [g, LinearMap.comp_apply, Submodule.subtype_apply, hp]; abel
      rw [e1]
      refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Fin.succ_pos l', by simp [Basis.mk_apply]⟩)) ?_
      have h1 := hb' l'
      have : (g (b' l') : M) ∈ Submodule.map C.subtype (Submodule.span V (b' '' {i | i < l'})) := ⟨_, h1, rfl⟩
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j.succ, Fin.succ_lt_succ_iff.2 hj, by simp [Basis.mk_apply, bv]⟩

theorem exists_conj_nilpotent_strictUpperTriangular (n : ℕ) (N : Matrix (Fin n) (Fin n) V) (hN : IsNilpotent N) :
    ∃ P : Matrix (Fin n) (Fin n) V, IsUnit P.det ∧ ∀ i l, l ≤ i → (P * N * P⁻¹) i l = 0 := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_nilpotent_strictTriangular n (Fin n → V) (Pi.basisFun V (Fin n)) (Matrix.toLinAlgEquiv' N)
    (hN.map Matrix.toLinAlgEquiv')
  set Q : Matrix (Fin n) (Fin n) V := (Pi.basisFun V (Fin n)).toMatrix b with hQ
  have hQu : IsUnit Q.det := (Pi.basisFun V (Fin n)).isUnit_det b
  set Cm : Matrix (Fin n) (Fin n) V := LinearMap.toMatrix b b (Matrix.toLinAlgEquiv' N) with hCm
  have hCm0 : ∀ i l, l ≤ i → Cm i l = 0 := by
    intro i l hli
    rw [hCm, LinearMap.toMatrix_apply]
    have h := hb l
    rw [Basis.mem_span_image] at h
    by_contra hne
    exact (not_lt.2 hli) (h (Finsupp.mem_support_iff.2 hne))
  have hconj : Cm = Q⁻¹ * N * Q := by
    have h1 : Q * Cm = N * Q := by
      rw [hQ, hCm, basis_toMatrix_mul_linearMap_toMatrix]
      conv_rhs => rw [show N = LinearMap.toMatrix (Pi.basisFun V (Fin n)) (Pi.basisFun V (Fin n)) (Matrix.toLinAlgEquiv' N) by
        rw [LinearMap.toMatrix_eq_toMatrix']; exact (LinearMap.toMatrix'_toLin' N).symm]
      rw [linearMap_toMatrix_mul_basis_toMatrix]
    have hQi : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQu
    calc Cm = Q⁻¹ * Q * Cm := by rw [hQi, Matrix.one_mul]
      _ = Q⁻¹ * N * Q := by rw [Matrix.mul_assoc, h1, Matrix.mul_assoc]
  refine ⟨Q⁻¹, by rw [Matrix.det_nonsing_inv]; exact hQu.ringInverse, fun i l hli => ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ hQu, ← hconj]
  exact hCm0 i l hli

end Foliation.AllRanks.Local.GoodLocus
