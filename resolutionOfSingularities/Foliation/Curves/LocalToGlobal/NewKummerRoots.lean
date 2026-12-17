import Foliation.Curves.LocalToGlobal.KummerCoverStateAtMaximalIdeal
import Foliation.Curves.LocalToGlobal.InertiaUnderKummerExtension
import Foliation.Curves.LocalToGlobal.KummerReductions

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing IntermediateField

theorem adjoin_preimage_eq_top_of_adjoin_image {F E : Type*} [Field F] [Field E] [Algebra F E] (K' : IntermediateField F E)
    (S' : Set K') (h : adjoin F (Subtype.val '' S') = K') : adjoin F S' = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : E) ∈ lift (adjoin F S') := by rw [lift_adjoin, h]; exact x.2
  obtain ⟨z, hz, hzx⟩ := hx
  have : z = x := Subtype.ext hzx
  rw [← this]; exact hz

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def algHomCodRestrictIntermediateField {L N : Type u} [Field L] [Field N] [Algebra K L] [Algebra K N] (f : L →ₐ[K] N) (F : IntermediateField K N)
    (h : ∀ x, f x ∈ F) : L →ₐ[K] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (_root_.map_one f)
  map_mul' x y := Subtype.ext (_root_.map_mul f x y)
  map_zero' := Subtype.ext (_root_.map_zero f)
  map_add' x y := Subtype.ext (_root_.map_add f x y)
  commutes' c := Subtype.ext (f.commutes c)

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Polynomial LocalToGlobal Statement.CompleteModels GlobalStep IsLocalRing IntermediateField

theorem isIntegralOverSubalgebra_of_map {k K : Type*} [Field k] [Field K] [Algebra k K] (y : Subalgebra k K) {L N : Type*} [Field L]
    [Algebra K L] [Field N] [Algebra K N] (φ : L →ₐ[K] N) {x : L} (hx : IsIntegralOverSubalgebra y (φ x)) : IsIntegralOverSubalgebra y x := by
  obtain ⟨p, hp, hpy, hpx⟩ := hx
  refine ⟨p, hp, hpy, ?_⟩
  have e := Polynomial.hom_eval₂ p (algebraMap K L) (φ : L →+* N) x
  have hc : (φ : L →+* N).comp (algebraMap K L) = algebraMap K N := by ext c; simp
  rw [hc] at e
  have : (φ : L →+* N) (p.eval₂ (algebraMap K L) x) = 0 := e.trans hpx
  exact (_root_.map_eq_zero_iff _ (φ : L →+* N).injective).1 this

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

set_option maxHeartbeats 2000000 in

theorem kummerCoverData_of_newKummerRoots (hVU : KummerVeryGoodDataUnderUnitMultiples.{u}) (hS : InertiaRestrictionSurjective.{u})
    (D : Derivation k K K) (y : Subalgebra k K) (l fπ : K) [IsLocalRing y] [IsNoetherianRing y]
    [IsIntegrallyClosed y] (hfrac : ∀ x : K, ∃ a ∈ y, ∃ b ∈ y, b ≠ 0 ∧ x = a / b)
    {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (G : Fin r → K) (hG : ∀ i, G i ∈ y)
    (a : Fin r → ℕ) (c0 : Fin r → ℤ) (ha : ∀ i, 0 < a i)
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r → L) (ζ : L)
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hn0 : ∀ i, n i ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hgen : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤)
    (hV : ∀ (Ot : Subalgebra k L), (Ot : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ y) ∧
        p.eval₂ (algebraMap K L) x = 0} → ∀ M : Ideal Ot, M.IsMaximal → KummerVeryGoodDataAt D l fπ n a c0 Ot M)
    (M : Ideal (normalizationInExtension (L := L) y)) (hMm : M.IsMaximal)
    (A Q : Fin r → Fin r → ℤ) (hQA : ∀ i j, ∑ t, Q i t * A j t = if i = j then (m : ℤ) else 0)
    (f υ : Fin r → K) (hf0 : ∀ j, f j ≠ 0) (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y)
    (hfυ : ∀ i, ∏ j, f j ^ Q i j = υ i * G i)
    (hMI : ∀ b : Fin r → ℤ, (∀ τ : L ≃ₐ[K] L, (∀ x z : normalizationInExtension (L := L) y, (z : L) = τ x → z - x ∈ M) →
        ∏ i, (τ (n i) / n i) ^ b i = 1) → ∃ c : Fin r → ℤ, ∀ j, b j = ∑ t, c t * A j t) :
    ∃ (L' : Type u) (_ : Field L') (_ : Algebra K L') (_ : Algebra k L') (_ : IsScalarTower k K L'),
      Nonempty (KummerCoverData k K y D l fπ L') := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Ω := AlgebraicClosure L
  let ι : L →ₐ[K] Ω := IsScalarTower.toAlgHom K L Ω
  have hρex : ∀ j, ∃ z : Ω, z ^ m = algebraMap K Ω (f j) := fun j => IsAlgClosed.exists_pow_nat_eq _ hm
  choose ρ hρ using hρex
  let T : Set Ω := insert (ι ζ) (Set.range (fun i => ι (n i)) ∪ Set.range ρ)
  let N3 : IntermediateField K Ω := IntermediateField.adjoin K T
  have hιN : ∀ x, ι x ∈ N3 := by
    intro x
    have hx : x ∈ IntermediateField.adjoin K (insert ζ (Set.range n)) := hgen ▸ IntermediateField.mem_top
    have : ι x ∈ (IntermediateField.adjoin K (insert ζ (Set.range n))).map ι := ⟨x, hx, rfl⟩
    rw [IntermediateField.adjoin_map] at this
    refine IntermediateField.adjoin.mono K _ _ ?_ this
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
  let fN : L →ₐ[K] N3 := algHomCodRestrictIntermediateField ι N3 hιN
  let ρN : Fin r → N3 := fun j => ⟨ρ j, subset_adjoin K T (Or.inr (Or.inr ⟨j, rfl⟩))⟩
  let nN : Fin r → N3 := fun i => fN (n i)
  let ζN : N3 := fN ζ
  let n'N : Fin r → N3 := fun i => ∏ j, ρN j ^ Q i j
  have hρN : ∀ j, ρN j ^ m = algebraMap K N3 (f j) := fun j => Subtype.ext (by
    show ρ j ^ m = _
    rw [hρ j]; rfl)
  have hnN : ∀ i, nN i ^ m = algebraMap K N3 (G i) := fun i => by
    show fN (n i) ^ m = _
    rw [← _root_.map_pow, hn, AlgHom.commutes]
  have hζN : IsPrimitiveRoot ζN m := hζ.map_of_injective fN.injective
  have hN : FiniteDimensional K N3 ∧ IsGalois K N3 := by
    refine kummer_finiteDimensional_isGalois hm ζN hζN (Sum.elim nN ρN) (Sum.elim G f) ?_ ?_
    · rintro (i | j)
      · exact hnN i
      · exact hρN j
    · apply adjoin_preimage_eq_top_of_adjoin_image
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range, Set.mem_union, T]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hw with rfl | ⟨i | j, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, rfl⟩)
        · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · rintro (rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨ζN, Or.inl rfl, rfl⟩
        · exact ⟨nN i, Or.inr ⟨Sum.inl i, rfl⟩, rfl⟩
        · exact ⟨ρN j, Or.inr ⟨Sum.inr j, rfl⟩, rfl⟩
  obtain ⟨hNfin, hNgal⟩ := hN

  have hyN : ∀ c : y, algebraMap y N3 c = algebraMap K N3 (c : K) := fun c =>
    IsScalarTower.algebraMap_apply y K N3 c
  haveI : IsFractionRing y K := isFractionRing_of_forall_eq_div y hfrac

  let F1 : IntermediateField K N3 := fN.fieldRange
  let gF1 : L →ₐ[K] F1 := algHomCodRestrictIntermediateField (K := K) fN F1 (fun x => ⟨x, rfl⟩)
  have hgF1 : Function.Bijective gF1 := ⟨fun x x' h => fN.injective (congrArg Subtype.val h), fun z => by
      obtain ⟨x, hx⟩ := z.2; exact ⟨x, Subtype.ext hx⟩⟩
  let φ : L ≃ₐ[K] F1 := AlgEquiv.ofBijective gF1 hgF1
  have hLgal := kummer_finiteDimensional_isGalois hm ζ hζ n G hn hgen
  haveI : FiniteDimensional K L := hLgal.1
  haveI : IsGalois K L := hLgal.2
  haveI : Normal K F1 := Normal.of_algEquiv φ

  let L' : IntermediateField K N3 := IntermediateField.adjoin K (insert ζN (Set.range n'N))
  let ζ' : L' := ⟨ζN, subset_adjoin K _ (Or.inl rfl)⟩
  let n' : Fin r → L' := fun i => ⟨n'N i, subset_adjoin K _ (Or.inr ⟨i, rfl⟩)⟩
  have hn'N : ∀ i, n'N i ^ m = algebraMap K N3 (υ i * G i) := by
    intro i
    show (∏ j, ρN j ^ Q i j) ^ m = _
    rw [← hfυ i, _root_.map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow₀, ← hρN j, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hn' : ∀ i, n' i ^ m = algebraMap K L' (υ i * G i) := fun i => Subtype.ext (by
    show n'N i ^ m = _
    rw [hn'N i]; rfl)
  have hζ' : IsPrimitiveRoot ζ' m :=
    (IsPrimitiveRoot.map_iff_of_injective (f := L'.val) Subtype.val_injective).1 hζN
  have hgen' : IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤ := by
    apply adjoin_preimage_eq_top_of_adjoin_image
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with rfl | ⟨i, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨ζ', Or.inl rfl, rfl⟩
      · exact ⟨n' i, Or.inr ⟨i, rfl⟩, rfl⟩
  have hL'gal := kummer_finiteDimensional_isGalois hm ζ' hζ' n' (fun i => υ i * G i) hn' hgen'
  haveI : FiniteDimensional K L' := hL'gal.1
  haveI : IsGalois K L' := hL'gal.2
  have hρN0 : ∀ j, ρN j ≠ 0 := fun j h => by
    have := hρN j
    rw [h, zero_pow (by omega), eq_comm, _root_.map_eq_zero] at this
    exact hf0 j this
  have hn'N0 : ∀ i, n'N i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hρN0 j)
  have hn'0 : ∀ i, n' i ≠ 0 := fun i h => hn'N0 i (congrArg Subtype.val h)

  have intN : ∀ z : N3, IsIntegral y z ↔ IsIntegralOverSubalgebra y z := isIntegral_subalgebra_iff_isIntegralOverSubalgebra y hyN
  let ICN := integralClosure y N3

  let φR : normalizationInExtension (L := L) y →+* ICN :=
    { toFun := fun x => ⟨fN (x : L), (intN _).2 (isIntegralOverSubalgebra_map y fN ((mem_normalizationInExtension_iff y _).1 x.2))⟩
      map_one' := Subtype.ext (_root_.map_one fN)
      map_mul' := fun x x' => Subtype.ext (_root_.map_mul fN (x : L) (x' : L))
      map_zero' := Subtype.ext (_root_.map_zero fN)
      map_add' := fun x x' => Subtype.ext (_root_.map_add fN (x : L) (x' : L)) }
  have hφRinj : Function.Injective φR := fun x x' h =>
    Subtype.ext (fN.injective (congrArg Subtype.val h))
  let χ : y →+* normalizationInExtension (L := L) y :=
    { toFun := fun c => ⟨algebraMap K L c, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y c.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun c c' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c c' => Subtype.ext (by simp) }
  have hφχ : φR.comp χ = algebraMap y ICN := RingHom.ext fun c => Subtype.ext (by
    show fN (algebraMap K L c) = algebraMap y N3 c
    rw [fN.commutes, hyN])
  obtain ⟨NN, hNNm, hNN⟩ : ∃ NN : Ideal ICN, NN.IsMaximal ∧ NN.comap φR = M := by
    letI := φR.toAlgebra
    haveI : Algebra.IsIntegral (normalizationInExtension (L := L) y) ICN := ⟨fun z => by
      obtain ⟨p, hp, hpz⟩ := integralClosure.isIntegral z
      exact ⟨p.map χ, hp.map χ, by rw [eval₂_map, RingHom.algebraMap_toAlgebra, hφχ]; exact hpz⟩⟩
    haveI := hMm
    exact Ideal.exists_ideal_over_maximal_of_isIntegral M (by
      intro x hx
      rw [RingHom.mem_ker, RingHom.algebraMap_toAlgebra] at hx
      have : x = 0 := hφRinj (by rw [hx, _root_.map_zero])
      rw [this]; exact M.zero_mem)
  haveI := hNNm

  let ψ : normalizationInExtension (L := L') y →+* ICN :=
    { toFun := fun x => ⟨((x : L') : N3), (intN _).2 (isIntegralOverSubalgebra_map y L'.val ((mem_normalizationInExtension_iff y _).1 x.2))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let χ' : y →+* normalizationInExtension (L := L') y :=
    { toFun := fun c => ⟨algebraMap K L' c, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y c.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun c c' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c c' => Subtype.ext (by simp) }
  have hψχ : ψ.comp χ' = algebraMap y ICN := RingHom.ext fun c => Subtype.ext (by
    show ((algebraMap K L' c : L') : N3) = algebraMap y N3 c
    rw [hyN]; rfl)
  let M' : Ideal (normalizationInExtension (L := L') y) := NN.comap ψ
  have hM'm : M'.IsMaximal := by
    letI := ψ.toAlgebra
    haveI : Algebra.IsIntegral (normalizationInExtension (L := L') y) ICN := ⟨fun z => by
      obtain ⟨p, hp, hpz⟩ := integralClosure.isIntegral z
      exact ⟨p.map χ', hp.map χ', by rw [eval₂_map, RingHom.algebraMap_toAlgebra, hψχ]; exact hpz⟩⟩
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal NN

  let I' : Subgroup (L' ≃ₐ[K] L') :=
    { carrier := {σ | ∀ x z : normalizationInExtension (L := L') y, (z : L') = σ x → z - x ∈ M'}
      mul_mem' := by
        intro σ τ hσ hτ x z hxz
        let w : normalizationInExtension (L := L') y := ⟨τ x, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algEquiv y τ ((mem_normalizationInExtension_iff y _).1 x.2))⟩
        have h1 := hσ w z hxz
        have h2 := hτ x w rfl
        have e : z - x = (z - w) + (w - x) := by ring
        rw [e]; exact M'.add_mem h1 h2
      one_mem' := by
        intro x z hxz
        have e : z = x := Subtype.ext hxz
        rw [e, sub_self]; exact M'.zero_mem
      inv_mem' := by
        intro σ hσ x z hxz
        have h1 := hσ z x (by rw [hxz]; simp)
        have e : z - x = -(x - z) := by ring
        rw [e]; exact M'.neg_mem h1 }

  haveI : CharZero N3 := charZero_of_injective_algebraMap (algebraMap K N3).injective
  haveI := hNNm.isPrime
  have hmN0 : (m : N3) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hminv : IsIntegral y ((m : N3)⁻¹) := by
    have hmy : ((m : K))⁻¹ ∈ y := by
      have e : ((m : K))⁻¹ = algebraMap k K ((m : k)⁻¹) := by rw [map_inv₀, _root_.map_natCast]
      rw [e]; exact y.algebraMap_mem _
    have e : ((m : N3))⁻¹ = algebraMap y N3 ⟨(m : K)⁻¹, hmy⟩ := by
      rw [hyN]; simp only [map_inv₀, _root_.map_natCast]
    rw [e]; exact isIntegral_algebraMap
  have hG0 : ∀ i, G i ≠ 0 := fun i h => hn0 i (by
    have e := hn i
    rw [h, _root_.map_zero] at e
    exact pow_eq_zero_iff (by omega) |>.1 e)
  have hnN0 : ∀ i, nN i ≠ 0 := fun i => by
    show fN (n i) ≠ 0
    rw [_root_.map_ne_zero]; exact hn0 i
  let wN : Fin r → N3 := fun i => n'N i / nN i
  have hwN : ∀ i, wN i ^ m = algebraMap y N3 ⟨υ i, (hυ i).1⟩ := by
    intro i
    rw [hyN]
    show (n'N i / nN i) ^ m = _
    rw [div_pow, hn'N i, hnN i, _root_.map_mul, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 (hG0 i)), mul_one]
  have hwN0 : ∀ i, wN i ≠ 0 := fun i => div_ne_zero (hn'N0 i) (hnN0 i)
  have hυU : ∀ i, IsUnit (⟨υ i, (hυ i).1⟩ : y) := fun i =>
    ⟨⟨⟨υ i, (hυ i).1⟩, ⟨(υ i)⁻¹, (hυ i).2.2⟩, Subtype.ext (mul_inv_cancel₀ (hυ i).2.1),
      Subtype.ext (inv_mul_cancel₀ (hυ i).2.1)⟩, rfl⟩
  have hnw : ∀ i, nN i * wN i = n'N i := fun i => mul_div_cancel₀ _ (hnN0 i)

  have hM' : ∀ b, kummerMonomial n' b ∈ Set.range (algebraMap K L') ↔ b ∈ kummerCharacterKernel hn'0 I' := by
    intro b
    constructor
    · rintro ⟨c, hc⟩ σ _
      have h1 := map_kummerMonomial hn'0 σ b
      rw [← hc, AlgEquiv.commutes] at h1
      have h0 : algebraMap K L' c ≠ 0 := hc ▸ kummerMonomial_ne_zero hn'0 b
      exact mul_right_cancel₀ h0 (h1.symm.trans (one_mul _).symm)
    · intro hb
      have hlift : ∀ τ : L ≃ₐ[K] L, (∀ x z : normalizationInExtension (L := L) y, (z : L) = τ x → z - x ∈ M) →
          ∏ i, (τ (n i) / n i) ^ b i = 1 := by
        intro τ hτ
        let τ1 : F1 ≃ₐ[K] F1 := φ.symm.trans (τ.trans φ)
        have hτ1 : ∀ x : L, τ1 (φ x) = φ (τ x) := fun x => by simp [τ1]
        have hφ : ∀ x : L, ((φ x : F1) : N3) = fN x := fun x => rfl
        have hI1 : IsInertiaOfSubextension NN F1 τ1 := by
          intro x z hx hz hxz
          obtain ⟨x0, hx0⟩ := hx
          obtain ⟨z0, hz0⟩ := hz
          have hx0 : fN x0 = (x : N3) := hx0
          have hz0 : fN z0 = (z : N3) := hz0
          have hxφ : (⟨(x : N3), ⟨x0, hx0⟩⟩ : F1) = φ x0 := Subtype.ext hx0.symm
          have hzτ : z0 = τ x0 := by
            have e1 : fN z0 = fN (τ x0) := by
              rw [hz0, hxz ⟨x0, hx0⟩, hxφ, hτ1]
              exact hφ (τ x0)
            exact fN.injective e1
          have hx0i : IsIntegralOverSubalgebra y x0 := isIntegralOverSubalgebra_of_map y fN (by rw [hx0]; exact (intN _).1 x.2)
          have hz0i : IsIntegralOverSubalgebra y z0 := isIntegralOverSubalgebra_of_map y fN (by rw [hz0]; exact (intN _).1 z.2)
          let X0 : normalizationInExtension (L := L) y := ⟨x0, (mem_normalizationInExtension_iff y _).2 hx0i⟩
          let Z0 : normalizationInExtension (L := L) y := ⟨z0, (mem_normalizationInExtension_iff y _).2 hz0i⟩
          have hM0 : Z0 - X0 ∈ M := hτ X0 Z0 hzτ
          rw [← hNN, Ideal.mem_comap] at hM0
          have e : φR (Z0 - X0) = z - x := Subtype.ext (by
            rw [RingHom.map_sub]
            show fN z0 - fN x0 = (z : N3) - (x : N3)
            rw [hz0, hx0])
          rw [← e]; exact hM0
        obtain ⟨σ, hσN, hσres⟩ := restrictNormal_surjective_on_inertia F1 hS hI1
        let σ' : L' ≃ₐ[K] L' := σ.restrictNormal L'
        have hσ' : IsInertiaOfSubextension NN L' σ' := restrictNormal_isInertiaOfSubextension L' hσN
        have hσ'I : σ' ∈ I' := by
          intro x z hxz
          show ψ (z - x) ∈ NN
          rw [RingHom.map_sub]
          refine hσ' (ψ x) (ψ z) (x : L').2 (z : L').2 (fun hx => ?_)
          have e : (⟨((ψ x : ICN) : N3), hx⟩ : L') = (x : L') := rfl
          rw [e, ← hxz]; rfl
        have hchi := hb σ' hσ'I
        have hσn : ∀ i, σ (nN i) / nN i = ((σ' (n' i) : L') : N3) / ((n' i : L') : N3) := by
          intro i
          rw [show ((σ' (n' i) : L') : N3) = σ (n'N i) from AlgEquiv.restrictNormal_commutes σ L' (n' i)]
          rw [← inertia_ratio_mul_unit_root hσN hm hminv hmN0 (hυU i) (hwN i) (hwN0 i), hnw i]
        have hτn : ∀ x : L, fN (τ x) = σ (fN x) := by
          intro x
          rw [← hφ, ← hτ1, ← hσres]
          exact AlgEquiv.restrictNormal_commutes σ F1 (φ x)
        have e2 : L'.val (kummerCharacter n' σ' b) = 1 := by rw [hchi, _root_.map_one]
        have e3 : fN (∏ i, (τ (n i) / n i) ^ b i) = fN 1 := by
          rw [_root_.map_one, _root_.map_prod, ← e2, kummerCharacter, _root_.map_prod]
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_zpow₀, map_zpow₀, map_div₀, kummerRootRatio, map_div₀, hτn]
          exact congrArg (· ^ b i) (hσn i)
        exact fN.injective e3
      obtain ⟨c, hc⟩ := hMI b hlift
      refine ⟨∏ j, f j ^ c j, Subtype.ext ?_⟩
      have e := prod_kummerRoot_zpow_eq_prod_zpow m (by omega) A Q hQA ρN (fun j => algebraMap K N3 (f j)) hρN0 hρN c b hc
      show L'.val (algebraMap K L' (∏ j, f j ^ c j)) = L'.val (kummerMonomial n' b)
      rw [AlgHom.commutes, kummerMonomial, _root_.map_prod]
      simp_rw [map_zpow₀]
      rw [_root_.map_prod]
      simp_rw [map_zpow₀]
      exact e.symm

  have hVD := hVU k K D y l fπ inferInstance inferInstance inferInstance hfrac r m G hr hm hG a c0 ha L n ζ hn hζ
    hgen (normalizationInExtension (L := L) y) (coe_normalizationInExtension y) (fun M0 hM0 => hV _ (coe_normalizationInExtension y) M0 hM0) υ hυ L' n' ζ' hn' hζ' hgen'
    (normalizationInExtension (L := L') y) (coe_normalizationInExtension y) M' hM'm
  exact ⟨L', inferInstance, inferInstance, inferInstance, inferInstance,
    kummerCoverData_of_maximalIdeal_data D y l fπ hm n' (fun i => υ i * G i) (fun i => y.mul_mem (hυ i).1 (hG i)) hn' hn'0 ζ' hζ' hgen'
      M' hM'm a c0 ha hVD I' inferInstance (fun σ hσ => hσ) hM'⟩

end Foliation.Curves.LocalToGlobal
