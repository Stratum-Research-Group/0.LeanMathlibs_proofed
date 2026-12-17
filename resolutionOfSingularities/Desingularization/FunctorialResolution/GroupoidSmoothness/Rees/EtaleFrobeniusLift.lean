import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.EtaleFrobeniusLiftCondition
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
open scoped TensorProduct

theorem exists_etale_neighborhood_lift {R A S : Type u} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]
    [Algebra.Etale R S] (IS : Ideal A) (ι : S →ₐ[R] A ⧸ IS) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A'), Algebra.Etale A A' ∧
      ∃ (μ' : A' →+* A ⧸ IS) (j : S →+* A'),
        (∀ a, μ' (algebraMap A A' a) = Ideal.Quotient.mk IS a) ∧
        RingHom.ker μ' = IS.map (algebraMap A A') ∧
        (∀ s, μ' (j s) = ι s) ∧
        ∀ r, j (algebraMap R S r) = algebraMap A A' (algebraMap R A r) := by
  classical
  let T := A ⊗[R] S
  let I : Ideal T := IS.map (algebraMap A T)
  let μ : T →ₐ[A] A ⧸ IS :=
    Algebra.TensorProduct.lift (Algebra.ofId A (A ⧸ IS)) ι (fun _ _ => Commute.all _ _)
  have hμ : ∀ (a : A) (s : S), μ (a ⊗ₜ[R] s) = Ideal.Quotient.mk IS a * ι s := fun a s => by
    show Algebra.TensorProduct.lift _ _ _ (a ⊗ₜ[R] s) = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hI : I ≤ RingHom.ker μ := Ideal.map_le_iff_le_comap.mpr fun a ha => by
    rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  have halg : ∀ a : A, algebraMap A T a = a ⊗ₜ[R] (1 : S) := fun a => rfl
  let π : T →ₐ[R] T ⧸ I := Ideal.Quotient.mkₐ R I
  let incl : A →ₐ[R] T := Algebra.TensorProduct.includeLeft
  let ρ : A ⧸ IS →ₐ[R] T ⧸ I := Ideal.Quotient.liftₐ IS (π.comp incl) (fun a ha => by
    change Ideal.Quotient.mk I (a ⊗ₜ[R] (1 : S)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← halg]
    exact Ideal.mem_map_of_mem _ ha)
  have hρ : ∀ a : A, ρ (Ideal.Quotient.mk IS a) = π (a ⊗ₜ[R] (1 : S)) := fun a => rfl
  let g2 : S →ₐ[R] T ⧸ I := π.comp Algebra.TensorProduct.includeRight
  let Φ : S ⊗[R] S →ₐ[R] T ⧸ I := Algebra.TensorProduct.productMap (ρ.comp ι) g2
  let ebar : T ⧸ I := Φ (Algebra.FormallyUnramified.elem R S)
  let μbar : T ⧸ I →+* A ⧸ IS := Ideal.Quotient.lift I μ.toRingHom (fun x hx => hI hx)
  have hμbarπ : ∀ x : T, μbar (π x) = μ x := fun x => rfl
  have hμbarρ : ∀ c, μbar (ρ c) = c := by
    intro c
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [hρ, hμbarπ, hμ, map_one, mul_one]
  have ha : ∀ s, g2 s * ebar = ρ (ι s) * ebar := by
    intro s
    have := congrArg Φ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := R) s)
    simpa [Φ, map_mul, Algebra.TensorProduct.productMap_apply_tmul] using this
  have hb : μbar ebar = 1 := by
    have key : ∀ x : S ⊗[R] S, μbar (Φ x) = ι (Algebra.TensorProduct.lmul' R x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        rw [Algebra.TensorProduct.productMap_apply_tmul, map_mul, AlgHom.comp_apply, hμbarρ,
          Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
        change ι a * μbar (π ((1 : A) ⊗ₜ[R] b)) = _
        rw [hμbarπ, hμ, map_one, one_mul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    rw [key, Algebra.FormallyUnramified.lmul_elem, map_one]
  have hc : ∀ x : T, π x * ebar = ρ (μ x) * ebar := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      have hsplit : a ⊗ₜ[R] s = (a ⊗ₜ[R] (1 : S)) * ((1 : A) ⊗ₜ[R] s) := by simp
      rw [hsplit, map_mul, mul_assoc]
      change π (a ⊗ₜ[R] (1 : S)) * (g2 s * ebar) = _
      rw [ha, ← mul_assoc, ← hρ, ← map_mul, ← hsplit, hμ]
    | add x y hx hy => rw [map_add, add_mul, hx, hy, map_add, map_add, add_mul]
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective ebar
  have hμe : μ e = 1 := by rw [← hμbarπ]; exact (congrArg μbar he).trans hb
  let A' := Localization.Away e
  have hue : IsUnit (μ.toRingHom e) := by
    change IsUnit (μ e)
    rw [hμe]; exact isUnit_one
  let μ' : A' →+* A ⧸ IS := IsLocalization.Away.lift e hue
  have hμ'T : ∀ x : T, μ' (algebraMap T A' x) = μ x := fun x =>
    IsLocalization.Away.lift_eq e hue x
  let j : S →+* A' := (algebraMap T A').comp (Algebra.TensorProduct.includeRight : S →ₐ[R] T).toRingHom
  have hJ : Ideal.map (algebraMap T A') I = IS.map (algebraMap A A') := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  refine ⟨A', inferInstance, inferInstance, inferInstance, μ', j, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply A T A', hμ'T, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]
  · apply le_antisymm
    · intro x hx
      rw [RingHom.mem_ker] at hx
      obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) x
      have hu : IsUnit (algebraMap T A' s) := IsLocalization.map_units A' s
      have hspec := IsLocalization.mk'_spec A' y s
      have hy : μ y = 0 := by rw [← hμ'T, ← hspec, map_mul, hx, zero_mul]
      have hye : y * e ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, he]
        have h := hc y
        rw [hy, map_zero, zero_mul] at h
        exact h
      rw [← Ideal.mul_unit_mem_iff_mem _ hu, hspec,
        ← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.Away.algebraMap_isUnit e), ← map_mul, ← hJ]
      exact Ideal.mem_map_of_mem _ hye
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply A T A', hμ'T,
        AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact ha
  · intro s
    change μ' (algebraMap T A' ((1 : A) ⊗ₜ[R] s)) = ι s
    rw [hμ'T, hμ, map_one, one_mul]
  · intro r
    change algebraMap T A' ((1 : A) ⊗ₜ[R] algebraMap R S r) = _
    rw [IsScalarTower.algebraMap_apply A T A', halg]
    congr 1
    simp only [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private noncomputable def frobeniusPowerHom (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) (e : ℕ) :
    A ⧸ IS →+* powerSubalgebra k IS (p ^ e) where
  toFun b := ⟨b ^ (p ^ e), by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow x y _)
  map_zero' := Subtype.ext (zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  map_add' x y := Subtype.ext (add_pow_char_pow_of_algebra k p e x y)

private lemma frobeniusPowerHom_bijective (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A) [IS.IsPrime] (e : ℕ) :
    Function.Bijective (frobeniusPowerHom k p IS e) := by
  constructor
  · intro x y hxy
    have h : x ^ (p ^ e) = y ^ (p ^ e) := congrArg Subtype.val hxy
    have h0 : (x - y) ^ (p ^ e) = 0 := by rw [sub_pow_char_pow_of_algebra k p e, h, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)).mp h0)
  · intro z
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mem_frobeniusImage k p IS e z.1 z.2
    exact ⟨Ideal.Quotient.mk IS a, Subtype.ext ha.symm⟩

theorem etale_aeval_frobeniusPowerSubalgebra (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A : Type u) [CommRing A] [Algebra k A] (IS : Ideal A) [IS.IsPrime] (d : ℕ) (t : Fin d → A) (e : ℕ)
    (hEt : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
      MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale) :
    (MvPolynomial.aeval (fun i => (⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) (t i)⟩ : powerSubalgebra k IS (p ^ e))) :
      MvPolynomial (Fin d) k →ₐ[k] powerSubalgebra k IS (p ^ e)).toRingHom.Etale := by
  classical
  let σ : MvPolynomial (Fin d) k ≃+* MvPolynomial (Fin d) k :=
    MvPolynomial.mapEquiv (Fin d) (iterateFrobeniusEquiv k p e).symm
  have key : (MvPolynomial.aeval (fun i => (⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) (t i)⟩ :
      powerSubalgebra k IS (p ^ e))) : MvPolynomial (Fin d) k →ₐ[k] powerSubalgebra k IS (p ^ e)).toRingHom =
      ((frobeniusPowerHom k p IS e).comp (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) :
        MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom).comp σ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      apply Subtype.ext
      have hc : ((iterateFrobeniusEquiv k p e).symm c) ^ (p ^ e) = c := by
        rw [← iterateFrobeniusEquiv_def]; exact RingEquiv.apply_symm_apply _ _
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        MvPolynomial.aeval_C, RingEquiv.toRingHom_eq_coe, σ, MvPolynomial.mapEquiv_apply,
        MvPolynomial.map_C]
      change algebraMap k (A ⧸ IS) c = (algebraMap k (A ⧸ IS) _) ^ (p ^ e)
      rw [← map_pow, hc]
    · intro i
      apply Subtype.ext
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
        MvPolynomial.aeval_X, RingEquiv.toRingHom_eq_coe, σ, MvPolynomial.mapEquiv_apply,
        MvPolynomial.map_X]
      rfl
  rw [key]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective σ.bijective)
    (RingHom.Etale.stableUnderComposition _ _ hEt
      (RingHom.Etale.of_bijective (frobeniusPowerHom_bijective k p IS e)))

theorem exists_etale_frobenius_lift : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExistsEtaleFrobeniusLift := by
  intro k _ _ p _ _ A _ _ _ IS d t e m hP _ hEt hm
  classical
  have hq1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hm'q : max m 1 ≤ p ^ e := max_le hm hq1
  have hm'0 : max m 1 ≠ 0 := by omega
  obtain ⟨κ, hκ⟩ := exists_frobenius_power_lift k p A IS e (max m 1) hP.isRadical hm'q
  have hψ := etale_aeval_frobeniusPowerSubalgebra k p A IS d t e hEt
  let ψ : MvPolynomial (Fin d) k →ₐ[k] powerSubalgebra k IS (p ^ e) :=
    MvPolynomial.aeval (fun i => (⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) (t i)⟩ :
      powerSubalgebra k IS (p ^ e)))
  let φq : MvPolynomial (Fin d) k →ₐ[k] A := MvPolynomial.aeval (fun i => t i ^ (p ^ e))
  letI : Algebra (MvPolynomial (Fin d) k) (powerSubalgebra k IS (p ^ e)) := ψ.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin d) k) A := φq.toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin d) k) (powerSubalgebra k IS (p ^ e)) := hψ.toAlgebra
  have hcomm : κ.comp ψ = (Ideal.Quotient.mkₐ k (IS ^ max m 1)).comp φq := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ψ, φq, Ideal.Quotient.mkₐ_eq_mk]
    exact hκ (t i)
  let ι : powerSubalgebra k IS (p ^ e) →ₐ[MvPolynomial (Fin d) k] A ⧸ IS ^ max m 1 :=
    { κ.toRingHom with commutes' := fun r => AlgHom.congr_fun hcomm r }
  obtain ⟨A', _, _, hEtA', μ', j, h1, h2, h3, h4⟩ := exists_etale_neighborhood_lift (IS ^ max m 1) ι
  letI : Algebra k A' := ((algebraMap A A').comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A A' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hle : IS ^ max m 1 ≤ IS := Ideal.pow_le_self hm'0
  have hjc : ∀ c : k, j (algebraMap k (powerSubalgebra k IS (p ^ e)) c) = algebraMap k A' c := by
    intro c
    have h := h4 (MvPolynomial.C c)
    have e1 : algebraMap (MvPolynomial (Fin d) k) (powerSubalgebra k IS (p ^ e)) (MvPolynomial.C c) =
        algebraMap k (powerSubalgebra k IS (p ^ e)) c := MvPolynomial.aeval_C _ c
    have e2 : algebraMap (MvPolynomial (Fin d) k) A (MvPolynomial.C c) = algebraMap k A c :=
      MvPolynomial.aeval_C _ c
    rw [e1, e2] at h
    exact h
  let σ : powerSubalgebra k IS (p ^ e) →ₐ[k] A' := { j with commutes' := hjc }
  refine ⟨A', inferInstance, inferInstance, inferInstance, inferInstance, hEtA', ?_, σ, ?_⟩
  · constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply] at hxy
      rw [Ideal.Quotient.eq] at hxy ⊢
      rw [← map_sub] at hxy
      let ν : A' →+* A ⧸ IS := (Ideal.Quotient.factor hle).comp μ'
      have hν : ∀ a, ν (algebraMap A A' a) = Ideal.Quotient.mk IS a := by
        intro a
        simp only [ν, RingHom.comp_apply, h1, Ideal.Quotient.factor_mk]
      have hJν : IS.map (algebraMap A A') ≤ RingHom.ker ν := Ideal.map_le_iff_le_comap.mpr fun c hc => by
        rw [Ideal.mem_comap, RingHom.mem_ker, hν, Ideal.Quotient.eq_zero_iff_mem]
        exact hc
      have h5 := hJν hxy
      rw [RingHom.mem_ker, hν, Ideal.Quotient.eq_zero_iff_mem] at h5
      exact h5
    · intro z
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (μ' z)
      refine ⟨Ideal.Quotient.mk IS a, ?_⟩
      simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply]
      rw [Ideal.Quotient.eq]
      have h6 : algebraMap A A' a - z ∈ RingHom.ker μ' := by
        rw [RingHom.mem_ker, map_sub, h1, ha, sub_self]
      rw [h2] at h6
      exact Ideal.map_mono hle h6
  · intro x
    have hmem : σ ⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ -
        algebraMap A A' (x ^ p ^ e) ∈ RingHom.ker μ' := by
      rw [RingHom.mem_ker, map_sub, h1]
      change μ' (j _) - _ = 0
      rw [h3]
      change κ _ - _ = 0
      rw [hκ, sub_self]
    rw [h2, Ideal.map_pow] at hmem
    exact Ideal.pow_le_pow_right (le_max_left m 1) hmem

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
