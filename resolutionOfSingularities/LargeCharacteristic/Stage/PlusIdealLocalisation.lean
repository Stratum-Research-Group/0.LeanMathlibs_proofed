import LargeCharacteristic.Stage.GeneralStep

noncomputable section

namespace LargeCharacteristic

namespace AffineStage

variable {R R' : Type*} [CommRing R] [CommRing R'] {r : ℕ}

theorem plusIdealLocalisation_exists_lift (J : (Fin r → ℤ) → Ideal R) (ρ : R →+* R') (a : R)
    (hρ : letI := ρ.toAlgebra; IsLocalization.Away a R') (x' : Laurent R' r)
    (hx' : ∀ l, x'.coeff l ∈ (J l).map ρ) :
    ∃ (N : ℕ) (x : Laurent R r), (∀ l, x.coeff l ∈ J l) ∧
      ∀ l, ρ (x.coeff l) = ρ a ^ N * x'.coeff l := by
  classical
  let _ := ρ.toAlgebra
  have key : ∀ s : Finset (Fin r → ℤ), ∃ (N : ℕ) (x : Laurent R r), (∀ l, x.coeff l ∈ J l) ∧
      (∀ l ∈ s, ρ (x.coeff l) = ρ a ^ N * x'.coeff l) ∧ ∀ l ∉ s, x.coeff l = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, fun l => by simp, fun l hl => by simp at hl, fun l _ => by simp⟩
    | insert l₀ s hl₀ ih =>
      obtain ⟨N, x, hxJ, hxs, hx0⟩ := ih
      obtain ⟨⟨⟨j, hj⟩, ⟨m, hm⟩⟩, hjn⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers a) (S := R')).1 (hx' l₀)
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm
      have hjn' : x'.coeff l₀ * ρ (a ^ n) = ρ j := hjn
      refine ⟨N + n, a ^ n • x + AddMonoidAlgebra.single l₀ (j * a ^ N), fun l => ?_,
        fun l hl => ?_, fun l hl => ?_⟩
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul_apply,
          smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hxJ l)) ?_
        split_ifs with h
        · subst h
          exact Ideal.mul_mem_right _ _ hj
        · exact Ideal.zero_mem _
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul_apply,
          smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        rcases Finset.mem_insert.1 hl with rfl | hls
        · rw [hx0 _ hl₀, if_pos rfl, mul_zero, zero_add, map_mul, ← hjn']
          simp only [map_pow]
          ring
        · have hne : l₀ ≠ l := fun h => hl₀ (h ▸ hls)
          rw [if_neg hne, add_zero, map_mul, hxs l hls, map_pow]
          ring
      · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_smul_apply,
          smul_eq_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
          hx0 l (fun h => hl (Finset.mem_insert_of_mem h)), mul_zero, zero_add,
          if_neg (fun h : l₀ = l => hl (h ▸ Finset.mem_insert_self _ _))]
  obtain ⟨N, x, hxJ, hxs, hx0⟩ := key x'.coeff.support
  refine ⟨N, x, hxJ, fun l => ?_⟩
  by_cases hl : l ∈ x'.coeff.support
  · exact hxs l hl
  · rw [hx0 l hl, Finsupp.notMem_support_iff.1 hl]
    simp

theorem plusIdealLocalisation_map_eq {st : AffineStage R r} {st' : AffineStage R' r}
    (D : st.StageFiltration) (D' : st'.StageFiltration) (ρ : R →+* R') (a : R)
    (hρ : letI := ρ.toAlgebra; IsLocalization.Away a R')
    (φ : st.algebra →+* st'.algebra)
    (hφ : ∀ (x : st.algebra) (l : Fin r → ℤ),
      (φ x : Laurent R' r).coeff l = ρ ((x : Laurent R r).coeff l))
    (hJ : ∀ l, st'.J l = (st.J l).map ρ) (hFF : ∀ i, D'.FF i = (D.FF i).map φ)
    (v : Fin (r + 1) → ℤ) : D'.plusIdeal v = (D.plusIdeal v).map ρ := by
  classical
  let _ := ρ.toAlgebra
  have := hρ
  have hunit : IsUnit (ρ a) := IsLocalization.Away.algebraMap_isUnit (S := R') a
  have hφalg : ∀ t : R, φ (algebraMap R st.algebra t) = algebraMap R' st'.algebra (ρ t) := by
    intro t
    apply Subtype.ext
    refine AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
    rw [hφ]
    show ρ ((algebraMap R (Laurent R r) t).coeff l) = (algebraMap R' (Laurent R' r) (ρ t)).coeff l
    simp only [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
      map_mul, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  have hcoeff : ∀ (s : R') (y : st'.algebra) (l : Fin r → ℤ),
      ((algebraMap R' st'.algebra s * y : st'.algebra) : Laurent R' r).coeff l =
        s * (y : Laurent R' r).coeff l := by
    intro s y l
    rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, ← Algebra.smul_def,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  have hlift : ∀ c' : st'.algebra, ∃ (N : ℕ) (c : st.algebra),
      φ c = algebraMap R' st'.algebra (ρ a ^ N) * c' := by
    intro c'
    obtain ⟨N, x, hxJ, hx⟩ := plusIdealLocalisation_exists_lift st.J ρ a hρ (c' : Laurent R' r)
      (fun l => by rw [← hJ l]; exact c'.2 l)
    refine ⟨N, ⟨x, hxJ⟩, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_))⟩
    rw [hφ, hcoeff]
    exact hx l
  have hspan : ∀ i, ∀ y' ∈ D'.FF i, ∃ (N : ℕ) (y : st.algebra), y ∈ D.FF i ∧
      φ y = algebraMap R' st'.algebra (ρ a ^ N) * y' := by
    intro i y' hy'
    rw [hFF i, Ideal.map] at hy'
    induction hy' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨0, y, hy, by simp⟩
    | zero => exact ⟨0, 0, Ideal.zero_mem _, by simp⟩
    | add x z _ _ hx hz =>
      obtain ⟨N₁, y₁, hy₁, e₁⟩ := hx
      obtain ⟨N₂, y₂, hy₂, e₂⟩ := hz
      refine ⟨N₁ + N₂, algebraMap R st.algebra (a ^ N₂) * y₁ +
        algebraMap R st.algebra (a ^ N₁) * y₂,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy₁) (Ideal.mul_mem_left _ _ hy₂), ?_⟩
      rw [map_add, map_mul, map_mul, hφalg, hφalg, e₁, e₂]
      simp only [map_pow, pow_add, map_mul]
      ring
    | smul c x _ hx =>
      obtain ⟨N, y, hy, e⟩ := hx
      obtain ⟨M, c₀, hc⟩ := hlift c
      refine ⟨M + N, c₀ * y, Ideal.mul_mem_left _ _ hy, ?_⟩
      rw [map_mul, hc, e, smul_eq_mul, pow_add, map_mul]
      ring
  apply le_antisymm
  · intro a' ha'
    obtain ⟨-, haF⟩ := Ideal.mem_inf.1 ha'
    obtain ⟨y', hy', hya⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 haF)
    obtain ⟨N, y, hy, e⟩ := hspan _ y' hy'
    have hyl : Laurent.component (y : Laurent R r) (Fin.init v) ∈ st.algebra :=
      st.algebra_isGraded _ y.2 _
    have hmem := D.FF_homogeneous _ y hy (Fin.init v) hyl
    have hb : (y : Laurent R r).coeff (Fin.init v) ∈ D.plusIdeal v :=
      Ideal.mem_inf.2 ⟨y.2 _, Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨_, hmem, rfl⟩)⟩
    have hya' : (y' : Laurent R' r) = AddMonoidAlgebra.single (Fin.init v) a' := hya
    have hρb : ρ ((y : Laurent R r).coeff (Fin.init v)) = ρ a ^ N * a' := by
      rw [← hφ, e, hcoeff, hya', AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    have hmap : ρ a ^ N * a' ∈ (D.plusIdeal v).map ρ := hρb ▸ Ideal.mem_map_of_mem ρ hb
    exact (Ideal.unit_mul_mem_iff_mem _ (hunit.pow N)).1 hmap
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    obtain ⟨hbJ, hbF⟩ := Ideal.mem_inf.1 hb
    obtain ⟨y, hy, hyb⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hbF)
    have hyb' : (y : Laurent R r) = AddMonoidAlgebra.single (Fin.init v) b := hyb
    refine Ideal.mem_inf.2 ⟨?_, Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨φ y, ?_, ?_⟩)⟩
    · rw [hJ]
      exact Ideal.mem_map_of_mem ρ hbJ
    · show φ y ∈ D'.FF _
      rw [hFF]
      exact Ideal.mem_map_of_mem φ hy
    · show (φ y : Laurent R' r) = AddMonoidAlgebra.single (Fin.init v) (ρ b)
      refine AddMonoidAlgebra.ext (Finsupp.ext fun l => ?_)
      rw [hφ, hyb']
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> simp

end AffineStage

end LargeCharacteristic

end
