import Foliation.AllRanks.Local.GradedData.KummerNormalisationBasics
import Foliation.Curves.LocalToGlobal.InertiaUnderKummerExtension
import Foliation.Curves.LocalToGlobal.NewKummerRoots
import Foliation.Curves.LocalToGlobal.InertiaRestrictionSurjectiveProof

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

open Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal GradedData

section conj

variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem kummerCharacter_conj {r m : ℕ} {G : Fin r → K} {n : Fin r → L} (hn : ∀ i, n i ^ m = algebraMap K L (G i))
    (hn0 : ∀ i, n i ≠ 0) (σ τ : L ≃ₐ[K] L) (hτ : FixesRootsOfUnity m τ) (i : Fin r) :
    kummerCharacter n (σ * τ * σ⁻¹) i = σ (kummerCharacter n τ i) := by
  set c := σ⁻¹ (n i) / n i with hcdef
  have hc : c ^ m = 1 := by
    rw [hcdef, div_pow, ← map_pow, hn i, AlgEquiv.commutes, ← hn i, div_self (pow_ne_zero _ (hn0 i))]
  have e : σ⁻¹ (n i) = c * n i := (div_mul_cancel₀ _ (hn0 i)).symm
  have h1 : τ (σ⁻¹ (n i)) = kummerCharacter n τ i * σ⁻¹ (n i) := by
    rw [e, map_mul, hτ c hc]
    simp only [kummerCharacter]
    field_simp [hn0 i]
  have h2 : σ (σ⁻¹ (n i)) = n i := by rw [AlgEquiv.aut_inv]; exact σ.apply_symm_apply _
  show (σ * τ * σ⁻¹) (n i) / n i = σ (kummerCharacter n τ i)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, map_mul, h2, mul_div_assoc, div_self (hn0 i), mul_one]

theorem inInertiaAt_conj {y : Subalgebra k K} {M M' : Ideal (normalizationInExtension (L := L) y)} (σ : L ≃ₐ[K] L)
    (hσ : ∀ (x : L) (hx : x ∈ normalizationInExtension (L := L) y) (hx' : σ.symm x ∈ normalizationInExtension (L := L) y),
      ((⟨x, hx⟩ : normalizationInExtension (L := L) y) ∈ M' ↔ (⟨σ.symm x, hx'⟩ : normalizationInExtension (L := L) y) ∈ M))
    (τ : L ≃ₐ[K] L) (hτ : InInertiaAt (normalizationInExtension (L := L) y) M τ) : InInertiaAt (normalizationInExtension (L := L) y) M' (σ * τ * σ⁻¹) := by
  intro x
  have hx1 : σ.symm (x : L) ∈ normalizationInExtension (L := L) y := algEquiv_apply_mem_otv y σ.symm x.2
  obtain ⟨h1, h2⟩ := hτ ⟨σ.symm x, hx1⟩
  have hz : (σ * τ * σ⁻¹) (x : L) = σ (τ (σ.symm (x : L))) := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  have hmem : (σ * τ * σ⁻¹) (x : L) ∈ normalizationInExtension (L := L) y := by rw [hz]; exact algEquiv_apply_mem_otv y σ h1
  have hv : σ (τ (σ.symm (x : L))) - (x : L) ∈ normalizationInExtension (L := L) y := (normalizationInExtension (L := L) y).sub_mem (algEquiv_apply_mem_otv y σ h1) x.2
  have hv' : σ.symm (σ (τ (σ.symm (x : L))) - (x : L)) ∈ normalizationInExtension (L := L) y := by
    rw [map_sub, σ.symm_apply_apply]; exact (normalizationInExtension (L := L) y).sub_mem h1 hx1
  refine ⟨hmem, ?_⟩
  have e1 : (⟨(σ * τ * σ⁻¹) (x : L), hmem⟩ : normalizationInExtension (L := L) y) - x = ⟨_, hv⟩ :=
    Subtype.ext (by simp only [Subalgebra.coe_sub]; rw [hz])
  rw [e1, hσ _ hv hv']
  convert h2 using 1
  apply Subtype.ext
  show σ.symm (σ (τ (σ.symm (x : L))) - (x : L)) = τ (σ.symm (x : L)) - σ.symm (x : L)
  rw [map_sub, σ.symm_apply_apply]

theorem inertiaInvariantExponents_subset_of_isMaximal {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hn0 : ∀ i, n i ≠ 0) (M M' : Ideal (normalizationInExtension (L := L) y))
    (hM : M.IsMaximal) (hM' : M'.IsMaximal) :
    inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M' ⊆ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M := by
  obtain ⟨hGal, hFin⟩ := isGalois_of_kummerRootData hS
  have hint := mem_of_isIntegral_of_kummerRootData hS
  have hm : 0 < m := hS.2.2.2.2.1
  have hn := hS.2.2.2.2.2.2.1
  haveI : IsLocalRing y := hS.1
  haveI := hM
  haveI := hM'
  have hOt' : ((normalizationInExtension (L := L) y : Subalgebra k L) : Set L) = integralClosureSet (L := L) y := coe_normalizationInExtension y
  obtain ⟨σ, hσ⟩ := exists_galois_conj_maximalIdeal_integralClosure y (normalizationInExtension (L := L) y) hOt' hint M M'
  intro b hb τ hτ
  have hc := hb (σ * τ * σ⁻¹) (inInertiaAt_conj σ hσ τ hτ)
  have hfix := fixesRootsOfUnity_of_inInertiaAt hm hM τ hτ
  have e : ∏ i, kummerCharacter n (σ * τ * σ⁻¹) i ^ b i = σ (∏ i, kummerCharacter n τ i ^ b i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, kummerCharacter_conj hn hn0 σ τ hfix i]
  rw [e] at hc
  exact σ.injective (hc.trans (map_one σ).symm)

theorem inertiaInvariantExponents_eq_of_isMaximal {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hn0 : ∀ i, n i ≠ 0) (M M' : Ideal (normalizationInExtension (L := L) y))
    (hM : M.IsMaximal) (hM' : M'.IsMaximal) :
    inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M' = inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M :=
  Set.Subset.antisymm (inertiaInvariantExponents_subset_of_isMaximal hS hn0 M M' hM hM') (inertiaInvariantExponents_subset_of_isMaximal hS hn0 M' M hM' hM)

end conj

section comp

variable {k K N : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field N] [Algebra K N]
  [Algebra k N] [IsScalarTower k K N] (y : Subalgebra k K)

theorem isIntegral_iff_isIntegralOverSubalgebra (z : N) : IsIntegral y z ↔ IsIntegralOverSubalgebra y z :=
  isIntegral_subalgebra_iff_isIntegralOverSubalgebra y (fun c => IsScalarTower.algebraMap_apply y K N c) z

noncomputable def normalizationMapOfEmbedding {E : Type u} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E] (e : E →ₐ[K] N) :
    normalizationInExtension (L := E) y →+* integralClosure y N where
  toFun x := ⟨e (x : E), (isIntegral_iff_isIntegralOverSubalgebra y _).2 (isIntegralOverSubalgebra_map y e ((mem_normalizationInExtension_iff y _).1 x.2))⟩
  map_one' := Subtype.ext (map_one e)
  map_mul' x x' := Subtype.ext (map_mul e (x : E) (x' : E))
  map_zero' := Subtype.ext (map_zero e)
  map_add' x x' := Subtype.ext (map_add e (x : E) (x' : E))

theorem normalizationMapOfEmbedding_apply {E : Type u} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E] (e : E →ₐ[K] N)
    (x : normalizationInExtension (L := E) y) : ((normalizationMapOfEmbedding y e x : integralClosure y N) : N) = e (x : E) := rfl

theorem exists_maximal_comap_normalizationMapOfEmbedding {E : Type u} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E] (e : E →ₐ[K] N)
    (M : Ideal (normalizationInExtension (L := E) y)) (hM : M.IsMaximal) :
    ∃ NN : Ideal (integralClosure y N), NN.IsMaximal ∧ NN.comap (normalizationMapOfEmbedding y e) = M := by
  let χ : y →+* normalizationInExtension (L := E) y :=
    { toFun := fun c => ⟨algebraMap K E c, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y c.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun c c' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c c' => Subtype.ext (by simp) }
  have hφχ : (normalizationMapOfEmbedding y e).comp χ = algebraMap y (integralClosure y N) := RingHom.ext fun c => Subtype.ext (by
    show e (algebraMap K E c) = algebraMap y N c
    rw [e.commutes, IsScalarTower.algebraMap_apply y K N c]; rfl)
  have hinj : Function.Injective (normalizationMapOfEmbedding y e) := fun x x' h =>
    Subtype.ext (e.injective (congrArg Subtype.val h))
  letI := (normalizationMapOfEmbedding y e).toAlgebra
  haveI : Algebra.IsIntegral (normalizationInExtension (L := E) y) (integralClosure y N) := ⟨fun z => by
    obtain ⟨p, hp, hpz⟩ := integralClosure.isIntegral z
    exact ⟨p.map χ, hp.map χ, by rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hφχ]; exact hpz⟩⟩
  haveI := hM
  exact Ideal.exists_ideal_over_maximal_of_isIntegral M (by
    intro x hx
    rw [RingHom.mem_ker, RingHom.algebraMap_toAlgebra] at hx
    have : x = 0 := hinj (by rw [hx, map_zero])
    rw [this]; exact M.zero_mem)

theorem isMaximal_comap_normalizationMapOfEmbedding {E : Type u} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E] (e : E →ₐ[K] N)
    (NN : Ideal (integralClosure y N)) (hNN : NN.IsMaximal) : (NN.comap (normalizationMapOfEmbedding y e)).IsMaximal := by
  let χ : y →+* normalizationInExtension (L := E) y :=
    { toFun := fun c => ⟨algebraMap K E c, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algebraMap y c.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun c c' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun c c' => Subtype.ext (by simp) }
  have hφχ : (normalizationMapOfEmbedding y e).comp χ = algebraMap y (integralClosure y N) := RingHom.ext fun c => Subtype.ext (by
    show e (algebraMap K E c) = algebraMap y N c
    rw [e.commutes, IsScalarTower.algebraMap_apply y K N c]; rfl)
  letI := (normalizationMapOfEmbedding y e).toAlgebra
  haveI : Algebra.IsIntegral (normalizationInExtension (L := E) y) (integralClosure y N) := ⟨fun z => by
    obtain ⟨p, hp, hpz⟩ := integralClosure.isIntegral z
    exact ⟨p.map χ, hp.map χ, by rw [Polynomial.eval₂_map, RingHom.algebraMap_toAlgebra, hφχ]; exact hpz⟩⟩
  exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal NN

variable [FiniteDimensional K N] [IsGalois K N] [IsIntegrallyClosed y] [IsFractionRing y K]

theorem exists_inertia_lift_along_embedding {E : Type u} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E] [Normal K E]
    (e : E →ₐ[K] N) (NN : Ideal (integralClosure y N)) [NN.IsPrime] (τ : E ≃ₐ[K] E)
    (hτ : InInertiaAt (normalizationInExtension (L := E) y) (NN.comap (normalizationMapOfEmbedding y e)) τ) :
    ∃ σ : N ≃ₐ[K] N, IsInertiaOfExtension NN σ ∧ ∀ x, e (τ x) = σ (e x) := by
  let F1 : IntermediateField K N := e.fieldRange
  let φ : E ≃ₐ[K] F1 := AlgEquiv.ofInjectiveField e
  have hφ : ∀ x : E, ((φ x : F1) : N) = e x := fun x => rfl
  haveI : Normal K F1 := Normal.of_algEquiv φ
  let τ1 : F1 ≃ₐ[K] F1 := φ.symm.trans (τ.trans φ)
  have hτ1 : ∀ x : E, τ1 (φ x) = φ (τ x) := fun x => by simp [τ1]
  have hI1 : IsInertiaOfSubextension NN F1 τ1 := by
    intro x z hx hz hxz
    obtain ⟨x0, hx0⟩ := hx
    obtain ⟨z0, hz0⟩ := hz
    have hx0 : e x0 = (x : N) := hx0
    have hz0 : e z0 = (z : N) := hz0
    have hxφ : (⟨(x : N), ⟨x0, hx0⟩⟩ : F1) = φ x0 := Subtype.ext hx0.symm
    have hzτ : z0 = τ x0 := by
      have e1 : e z0 = e (τ x0) := by
        rw [hz0, hxz ⟨x0, hx0⟩, hxφ, hτ1]
        exact hφ _
      exact e.injective e1
    have hx0i : IsIntegralOverSubalgebra y x0 := isIntegralOverSubalgebra_of_map y e (by rw [hx0]; exact (isIntegral_iff_isIntegralOverSubalgebra y _).1 x.2)
    have hz0i : IsIntegralOverSubalgebra y z0 := isIntegralOverSubalgebra_of_map y e (by rw [hz0]; exact (isIntegral_iff_isIntegralOverSubalgebra y _).1 z.2)
    let X0 : normalizationInExtension (L := E) y := ⟨x0, (mem_normalizationInExtension_iff y _).2 hx0i⟩
    let Z0 : normalizationInExtension (L := E) y := ⟨z0, (mem_normalizationInExtension_iff y _).2 hz0i⟩
    have hM0 : Z0 - X0 ∈ NN.comap (normalizationMapOfEmbedding y e) := sub_mem_of_inInertiaAt hτ X0 Z0 hzτ
    rw [Ideal.mem_comap] at hM0
    have e2 : normalizationMapOfEmbedding y e (Z0 - X0) = z - x := Subtype.ext (by
      rw [map_sub]
      show e z0 - e x0 = (z : N) - (x : N)
      rw [hz0, hx0])
    rw [← e2]; exact hM0
  obtain ⟨σ, hσN, hσres⟩ := restrictNormal_surjective_on_inertia F1 inertiaRestrictionSurjective hI1
  refine ⟨σ, hσN, fun x => ?_⟩
  rw [← hφ, ← hτ1, ← hσres]
  exact AlgEquiv.restrictNormal_commutes σ F1 (φ x)

theorem exists_inertia_restrict_along_embedding {E : Type u} [Field E] [Algebra K E] [Algebra k E] [IsScalarTower k K E] [Normal K E]
    (e : E →ₐ[K] N) (NN : Ideal (integralClosure y N)) (σ : N ≃ₐ[K] N) (hσ : IsInertiaOfExtension NN σ) :
    ∃ τ : E ≃ₐ[K] E, InInertiaAt (normalizationInExtension (L := E) y) (NN.comap (normalizationMapOfEmbedding y e)) τ ∧ ∀ x, e (τ x) = σ (e x) := by
  let F1 : IntermediateField K N := e.fieldRange
  let φ : E ≃ₐ[K] F1 := AlgEquiv.ofInjectiveField e
  have hφ : ∀ x : E, ((φ x : F1) : N) = e x := fun x => rfl
  haveI : Normal K F1 := Normal.of_algEquiv φ
  let τ : E ≃ₐ[K] E := φ.trans ((σ.restrictNormal F1).trans φ.symm)
  have hτ : ∀ x, e (τ x) = σ (e x) := by
    intro x
    have h1 : φ (τ x) = σ.restrictNormal F1 (φ x) := by
      show φ (φ.symm (σ.restrictNormal F1 (φ x))) = _
      exact φ.apply_symm_apply _
    rw [← hφ, h1]
    exact AlgEquiv.restrictNormal_commutes σ F1 (φ x)
  refine ⟨τ, fun x => ?_, hτ⟩
  have hmem : τ (x : E) ∈ normalizationInExtension (L := E) y := (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_of_map y e (by
    rw [hτ]; exact isIntegralOverSubalgebra_map y (σ : N →ₐ[K] N) (isIntegralOverSubalgebra_map y e ((mem_normalizationInExtension_iff y _).1 x.2))))
  refine ⟨hmem, ?_⟩
  rw [Ideal.mem_comap, map_sub]
  exact hσ (normalizationMapOfEmbedding y e x) (normalizationMapOfEmbedding y e ⟨τ x, hmem⟩) (by rw [normalizationMapOfEmbedding_apply, normalizationMapOfEmbedding_apply]; exact hτ x)

theorem inertiaInvariantExponents_compositum_subset {L L' : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Normal K L]
    [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L'] [Normal K L']
    (e1 : L →ₐ[K] N) (e2 : L' →ₐ[K] N) (NN : Ideal (integralClosure y N)) [NN.IsPrime]
    {r m : ℕ} (hm : 0 < m) (n : Fin r → L) (n' : Fin r → L') (w : Fin r → N) (υ : Fin r → K)
    (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y) (hw : ∀ i, w i ^ m = algebraMap K N (υ i))
    (hn0 : ∀ i, n i ≠ 0) (hnw : ∀ i, e2 (n' i) = e1 (n i) * w i) :
    inertiaInvariantExponents (K := K) n' (normalizationInExtension (L := L') y) (NN.comap (normalizationMapOfEmbedding y e2)) ⊆ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) (NN.comap (normalizationMapOfEmbedding y e1)) := by
  haveI : CharZero N := charZero_of_injective_algebraMap (algebraMap k N).injective
  have hmN0 : (m : N) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hminv : IsIntegral y ((m : N)⁻¹) := by
    have hmy : ((m : K))⁻¹ ∈ y := by
      have e : ((m : K))⁻¹ = algebraMap k K ((m : k)⁻¹) := by rw [map_inv₀, map_natCast]
      rw [e]; exact y.algebraMap_mem _
    have e : ((m : N))⁻¹ = algebraMap y N ⟨(m : K)⁻¹, hmy⟩ := by
      rw [IsScalarTower.algebraMap_apply y K N]
      show ((m : N))⁻¹ = algebraMap K N ((m : K)⁻¹)
      rw [map_inv₀, map_natCast]
    rw [e]; exact isIntegral_algebraMap
  have hυU : ∀ i, IsUnit (⟨υ i, (hυ i).1⟩ : y) := fun i =>
    ⟨⟨⟨υ i, (hυ i).1⟩, ⟨(υ i)⁻¹, (hυ i).2.2⟩, Subtype.ext (mul_inv_cancel₀ (hυ i).2.1),
      Subtype.ext (inv_mul_cancel₀ (hυ i).2.1)⟩, rfl⟩
  have hwy : ∀ i, w i ^ m = algebraMap y N ⟨υ i, (hυ i).1⟩ := fun i => by
    rw [hw i, IsScalarTower.algebraMap_apply y K N]; rfl
  have hw0 : ∀ i, w i ≠ 0 := fun i h => by
    have := hw i
    rw [h, zero_pow (by omega), eq_comm, map_eq_zero] at this
    exact (hυ i).2.1 this
  intro b hb τ hτ
  obtain ⟨σ, hσN, hστ⟩ := exists_inertia_lift_along_embedding y e1 NN τ hτ
  obtain ⟨τ', hτ', hτ'σ⟩ := exists_inertia_restrict_along_embedding y e2 NN σ hσN
  have hc := hb τ' hτ'
  apply e1.injective
  rw [map_one, ← map_one e2, ← hc, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, map_zpow₀]
  congr 1
  show e1 (τ (n i) / n i) = e2 (τ' (n' i) / n' i)
  rw [map_div₀, map_div₀, hτ'σ, hστ, hnw i, inertia_ratio_mul_unit_root hσN (by omega) hminv hmN0 (hυU i) (hwy i) (hw0 i)]

theorem inertiaInvariantExponents_compositum_eq {L L' : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [Normal K L]
    [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L'] [Normal K L']
    (e1 : L →ₐ[K] N) (e2 : L' →ₐ[K] N) (NN : Ideal (integralClosure y N)) [NN.IsPrime]
    {r m : ℕ} (hm : 0 < m) (n : Fin r → L) (n' : Fin r → L') (w : Fin r → N) (υ : Fin r → K)
    (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y) (hw : ∀ i, w i ^ m = algebraMap K N (υ i))
    (hn0 : ∀ i, n i ≠ 0) (hn'0 : ∀ i, n' i ≠ 0) (hnw : ∀ i, e2 (n' i) = e1 (n i) * w i) :
    inertiaInvariantExponents (K := K) n' (normalizationInExtension (L := L') y) (NN.comap (normalizationMapOfEmbedding y e2)) = inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) (NN.comap (normalizationMapOfEmbedding y e1)) := by
  have hw0 : ∀ i, w i ≠ 0 := fun i h => by
    have := hw i
    rw [h, zero_pow (by omega), eq_comm, map_eq_zero] at this
    exact (hυ i).2.1 this
  refine Set.Subset.antisymm (inertiaInvariantExponents_compositum_subset y e1 e2 NN hm n n' w υ hυ hw hn0 hnw)
    (inertiaInvariantExponents_compositum_subset y e2 e1 NN hm n' n (fun i => (w i)⁻¹) (fun i => (υ i)⁻¹)
      (fun i => ⟨(hυ i).2.2, inv_ne_zero (hυ i).2.1, by rw [inv_inv]; exact (hυ i).1⟩)
      (fun i => by rw [inv_pow, hw i, map_inv₀]) hn'0 (fun i => ?_))
  rw [hnw i, mul_assoc, mul_inv_cancel₀ (hw0 i), mul_one]

end comp

end Foliation.AllRanks.Local.GradedData
