import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.SeparatingElement
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.ExponentsOfMonomialDifference
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.EtaleBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSurjectiveChart
section

open Algebra TensorProduct MvPolynomial

universe u v

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.finiteType_includeRight {R0 S1 S : Type*} [CommRing R0] [CommRing S1] [CommRing S] [Algebra R0 S1]
    [Algebra R0 S] {k0 : Type*} [CommRing k0] (f : k0 →+* S) (f1 : k0 →+* S1) (hf1 : f1.FiniteType)
    (heq : (includeLeft : S1 →ₐ[R0] S1 ⊗[R0] S).toRingHom.comp f1 =
      (includeRight : S →ₐ[R0] S1 ⊗[R0] S).toRingHom.comp f) :
    (includeRight : S →ₐ[R0] S1 ⊗[R0] S).toRingHom.FiniteType := by
  classical
  let gR := (includeRight : S →ₐ[R0] S1 ⊗[R0] S).toRingHom
  let _ := f1.toAlgebra
  let _ : Algebra S (S1 ⊗[R0] S) := gR.toAlgebra
  obtain ⟨s, hs⟩ := (hf1 : Algebra.FiniteType k0 S1).out
  show Algebra.FiniteType S (S1 ⊗[R0] S)
  refine ⟨⟨s.image (fun x => x ⊗ₜ[R0] (1 : S)), ?_⟩⟩
  set T := Algebra.adjoin S ((s.image (fun x => x ⊗ₜ[R0] (1 : S)) : Finset _) : Set (S1 ⊗[R0] S)) with hT
  have hamap : ∀ y : S, algebraMap S (S1 ⊗[R0] S) y = (1 : S1) ⊗ₜ[R0] y := fun y => rfl
  have hx1 : ∀ x : S1, x ⊗ₜ[R0] (1 : S) ∈ T := by
    intro x
    have hx : x ∈ Algebra.adjoin k0 (s : Set S1) := by rw [hs]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩)
    | algebraMap r =>
      have e : (algebraMap k0 S1 r) ⊗ₜ[R0] (1 : S) = algebraMap S (S1 ⊗[R0] S) (f r) := by
        have := congrArg (fun φ : k0 →+* S1 ⊗[R0] S => φ r) heq
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, includeLeft_apply,
          includeRight_apply] at this
        rw [hamap, RingHom.algebraMap_toAlgebra]; exact this
      rw [e]; exact Subalgebra.algebraMap_mem T _
    | add x y _ _ hx hy => rw [TensorProduct.add_tmul]; exact T.add_mem hx hy
    | mul x y _ _ hx hy =>
      have e : (x * y) ⊗ₜ[R0] (1 : S) = (x ⊗ₜ[R0] (1 : S)) * (y ⊗ₜ[R0] (1 : S)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [e]; exact T.mul_mem hx hy
  rw [_root_.eq_top_iff]
  suffices h : ∀ z, z ∈ T from fun z _ => h z
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact T.zero_mem
  | tmul x y =>
    have e : x ⊗ₜ[R0] y = (x ⊗ₜ[R0] (1 : S)) * algebraMap S (S1 ⊗[R0] S) y := by
      rw [hamap, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [e]; exact T.mul_mem (hx1 x) (Subalgebra.algebraMap_mem T y)
  | add x y hx hy => exact T.add_mem hx hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.exists_logLift_of_surjective {n n' : ℕ} {S S1 A1 : Type u} [CommRing S] [CommRing S1] [CommRing A1] (p : ℕ) (hp : p ≠ 0)
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ1 : MvPolynomial (Fin n') ℤ →+* S1) (hτ1 : τ1.FormallyEtale)
    (hτ1' : τ1.EssFiniteType) (σ1 : S1 →+* A1) (hσ1 : Function.Surjective σ1) (FF1 : S1)
    (hker : RingHom.ker σ1 = Ideal.span {FF1}) (ψ : S →+* A1) (hψ : ψ (C.equation p) = 0) (T : Fin n → S1)
    (hT : ∀ i, σ1 (T i) = ψ (C.coord i)) (q1 : Ideal A1) [q1.IsPrime] (l : Fin n')
    (hl : σ1 (τ1 (X l)) ∈ q1) (hmon : (∏ i, T i ^ C.α i) ∈ Ideal.span {τ1 (X l)})
    (hFF1 : (p : S1) - FF1 ∈ Ideal.span {τ1 (X l)}) :
    ∃ (S2 : Type u) (_ : CommRing S2) (τ2 : MvPolynomial (Fin n') ℤ →+* S2) (j : S1 →+* S2)
      (Φ0 : S →+* S2) (ρ2 : S2 →+* A1),
      τ2.FormallyEtale ∧ τ2.EssFiniteType ∧ (∀ l, τ2 (X l) = j (τ1 (X l))) ∧
      Function.Surjective ρ2 ∧ RingHom.ker ρ2 = Ideal.span {j FF1} ∧
      (∀ s, ρ2 (Φ0 s) = ψ s) ∧ (∀ s1, ρ2 (j s1) = σ1 s1) ∧ (∀ i, Φ0 (C.coord i) = j (T i)) ∧
      (∀ {k0 : Type v} [CommRing k0] (f : k0 →+* S) (f1 : k0 →+* S1), f1.FiniteType →
        (∀ (B : Type u) [CommRing B] (g1 g2 : k0 →+* B), g1 = g2) → Φ0.FiniteType) ∧
      ∃ v, Φ0 (C.equation p) = v * j FF1 ∧ ρ2 v ∉ q1 := by
  let R0 := MvPolynomial (Fin n) ℤ
  let φT : R0 →+* S1 := MvPolynomial.eval₂Hom (Int.castRingHom S1) T
  let _ : Algebra R0 S := C.τ.toAlgebra
  let _ : Algebra R0 S1 := φT.toAlgebra
  let _ : Algebra R0 A1 := (σ1.comp φT).toAlgebra
  have : Algebra.FormallyEtale R0 S := C.etale
  have : Algebra.EssFiniteType R0 S := C.eft
  let σ1A : S1 →ₐ[R0] A1 := { σ1 with commutes' := fun _ => rfl }
  have hcomm : ψ.comp C.τ = σ1.comp φT := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact congrArg (fun f : ℤ →+* A1 => f r)
        (RingHom.ext_int ((ψ.comp C.τ).comp MvPolynomial.C) ((σ1.comp φT).comp MvPolynomial.C))
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, φT, MvPolynomial.eval₂Hom_X']
      exact (hT i).symm
  let ψA : S →ₐ[R0] A1 := { ψ with commutes' := fun r => congrArg (fun f : R0 →+* A1 => f r) hcomm }
  obtain ⟨b, hb1, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.exists_separating_element σ1A hσ1 ψA
  let Bt := TensorProduct R0 S1 S
  let ρ : Bt →+* A1 := (productMap σ1A ψA).toRingHom
  have hbU : IsUnit (ρ b) := by
    show IsUnit (productMap σ1A ψA b); rw [hb1]; exact isUnit_one
  let S2 := Localization.Away b
  let ρ2 : S2 →+* A1 := IsLocalization.Away.lift b hbU
  let j : S1 →+* S2 := (algebraMap Bt S2).comp (algebraMap S1 Bt)
  let Φ0 : S →+* S2 := (algebraMap Bt S2).comp (includeRight : S →ₐ[R0] Bt).toRingHom
  let τ2 : MvPolynomial (Fin n') ℤ →+* S2 := (algebraMap Bt S2).comp ((algebraMap S1 Bt).comp τ1)
  have hρt : ∀ (x : S1) (y : S), ρ (x ⊗ₜ y) = σ1 x * ψ y := fun x y => by
    show productMap σ1A ψA (x ⊗ₜ y) = _
    rw [productMap_apply_tmul]; rfl
  have hρ2 : ∀ x, ρ2 (algebraMap Bt S2 x) = ρ x := IsLocalization.Away.lift_eq b hbU
  have hj : ∀ s1, ρ2 (j s1) = σ1 s1 := by
    intro s1
    simp only [j, RingHom.comp_apply]
    rw [hρ2, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hρt,
      map_one, mul_one]
  have hΦ : ∀ s, ρ2 (Φ0 s) = ψ s := by
    intro s
    simp only [Φ0, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      includeRight_apply]
    rw [hρ2, hρt, map_one, one_mul]
  have hΦt : ∀ i, Φ0 (C.coord i) = j (T i) := by
    intro i
    simp only [Φ0, j, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, includeRight_apply]
    congr 1
    have e1 : (1 : S1) ⊗ₜ[R0] C.coord i = algebraMap R0 Bt (X i) :=
      (Algebra.TensorProduct.algebraMap_apply' (X i)).symm
    rw [e1, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    congr 1
    show φT (X i) = T i
    exact MvPolynomial.eval₂_X _ _ _
  have hsurj : Function.Surjective ρ2 := fun a => by
    obtain ⟨x, rfl⟩ := hσ1 a; exact ⟨j x, hj x⟩
  have hkerρ2 : RingHom.ker ρ2 = Ideal.span {j FF1} := by
    have hI : (RingHom.ker σ1A).map (includeLeft (R := R0) (S := R0) : S1 →ₐ[R0] Bt) ≤ RingHom.ker ρ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show ρ (x ⊗ₜ 1) = 0
      rw [hρt, map_one, mul_one]; exact hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.ker_away_lift_eq_map ρ b hbU _ hI hb]
    have hk : RingHom.ker σ1A = Ideal.span {FF1} := hker
    rw [hk, Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    rfl
  have hFE := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_tensorProduct (R0 := R0) (S := S) (S1 := S1) τ1 hτ1 hτ1'
  have hFE2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.formallyEtale_essFiniteType_comp_localization_away _ hFE.1 hFE.2 b
  have hτ2X : ∀ l, τ2 (X l) = j (τ1 (X l)) := fun l => rfl
  have hFT : ∀ {k0 : Type v} [CommRing k0] (f : k0 →+* S) (f1 : k0 →+* S1), f1.FiniteType →
      (∀ (B : Type u) [CommRing B] (g1 g2 : k0 →+* B), g1 = g2) → Φ0.FiniteType := by
    intro k0 _ f f1 hf1 hepi
    have hB := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.finiteType_includeRight (R0 := R0) (S1 := S1) (S := S) f f1 hf1 (hepi _ _ _)
    exact RingHom.FiniteType.comp (RingHom.finiteType_holdsForLocalizationAway (R := Bt) S2 b) hB
  refine ⟨S2, inferInstance, τ2, j, Φ0, ρ2, hFE2.1, hFE2.2, hτ2X, hsurj, hkerρ2, hΦ, hj, hΦt, hFT, ?_⟩
  have hmem : Φ0 (C.equation p) ∈ RingHom.ker ρ2 := by rw [RingHom.mem_ker, hΦ, hψ]
  rw [hkerρ2] at hmem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨v, hv.symm, fun hvq => ?_⟩
  have hspan : Ideal.map j (Ideal.span {τ1 (X l)}) = Ideal.span {τ2 (X l)} := by
    rw [Ideal.map_span, Set.image_singleton, hτ2X]
  have hmon2 : Φ0 (∏ i, C.coord i ^ C.α i) ∈ Ideal.span {τ2 (X l)} := by
    rw [map_prod]; simp_rw [map_pow, hΦt, ← map_pow, ← map_prod]
    rw [← hspan]; exact Ideal.mem_map_of_mem j hmon
  have hFF2 : (p : S2) - j FF1 ∈ Ideal.span {τ2 (X l)} := by
    rw [← hspan, ← map_natCast j p, ← map_sub]; exact Ideal.mem_map_of_mem j hFF1
  have hFFdef : Φ0 (C.equation p) = (p : S2) - Φ0 (∏ i, C.coord i ^ C.α i) * Φ0 C.g := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_mul, map_natCast]
  have hrel : (p : S2) * (1 - v) ∈ Ideal.span {τ2 (X l)} := by
    have e : (p : S2) * (1 - v) = Φ0 (∏ i, C.coord i ^ C.α i) * Φ0 C.g - v * ((p : S2) - j FF1) := by
      linear_combination -hv - hFFdef
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hmon2) (Ideal.mul_mem_left _ _ hFF2)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hrel
  have hfl := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.flat_of_formallyEtale_of_essFiniteType τ2 hFE2.1 hFE2.2
  have h1v : 1 - v ∈ Ideal.span {τ2 (X l)} :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_span_X_of_intCast_mul_eq τ2 hfl l (p : ℤ) (by exact_mod_cast hp) (z := z) (by rw [Int.cast_natCast, ← hz]; ring)
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h1v
  have h2 : ρ2 (1 - v) ∈ q1 := by
    rw [← hd, map_mul, hτ2X, hj]; exact Ideal.mul_mem_left _ _ hl
  have h3 := q1.add_mem h2 hvq
  rw [map_sub, map_one, sub_add_cancel] at h3
  exact (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).mpr h3)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogLiftRefinement.LogLiftOfSurjectiveChart
