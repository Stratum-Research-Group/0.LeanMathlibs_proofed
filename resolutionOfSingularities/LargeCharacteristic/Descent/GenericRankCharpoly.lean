import LargeCharacteristic.Descent.GenericRankReduction

noncomputable section

namespace LargeCharacteristic

open scoped TensorProduct

variable {A S G M : Type*} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S]
  [CommRing G] [Algebra A G] [Module.Finite A G] [CommRing M] [Algebra S M] [Module.Finite S M]

theorem genericRankCharpoly_eq (ω : A →+* S) (hω : Function.Injective ω) (θ : G →+* M)
    (hθ : ∀ a γ, θ (algebraMap A G a * γ) = algebraMap S M (ω a) * θ γ)
    (hspan : ∀ m : M, m ∈ Submodule.span S (Set.range θ))
    (hrank : genericRank S M = genericRank A G) (x : G) :
    genericCharpoly S M (θ x) = (genericCharpoly A G x).map (IsFractionRing.lift (A := A)
      (K := FractionRing A) (g := (algebraMap S (FractionRing S)).comp ω)
      ((IsFractionRing.injective S (FractionRing S)).comp hω)) := by
  let _ : Algebra A S := ω.toAlgebra
  let _ : Algebra A M := ((algebraMap S M).comp ω).toAlgebra
  have : IsScalarTower A S M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : G →ₐ[A] M :=
    { θ with
      commutes' := fun a => by
        have := hθ a 1
        rw [mul_one, map_one, mul_one] at this
        exact this }
  let Φ : S ⊗[A] G →ₐ[S] M :=
    Algebra.TensorProduct.lift (Algebra.ofId S M) g (fun _ _ => Commute.all _ _)
  have hΦ : ∀ (s : S) (γ : G), Φ (s ⊗ₜ γ) = algebraMap S M s * θ γ := by
    intro s γ
    simp [Φ, g, Algebra.TensorProduct.lift_tmul]
  have hsurj : Function.Surjective Φ := by
    intro m
    have hm := hspan m
    have hle : Submodule.span S (Set.range θ) ≤ LinearMap.range Φ.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      exact ⟨1 ⊗ₜ γ, by rw [AlgHom.toLinearMap_apply, hΦ, map_one, one_mul]⟩
    obtain ⟨w, hw⟩ := hle hm
    exact ⟨w, hw⟩
  let L := FractionRing S
  let Ψ : L ⊗[S] (S ⊗[A] G) →ₗ[L] L ⊗[S] M := Φ.toLinearMap.baseChange L
  have hΨs : Function.Surjective Ψ := LinearMap.lTensor_surjective _ hsurj
  have hfr : Module.finrank L (L ⊗[S] (S ⊗[A] G)) = Module.finrank L (L ⊗[S] M) := by
    change genericRank S (S ⊗[A] G) = genericRank S M
    rw [hrank, genericRank_baseChange hω]
  have hΨi : Function.Injective Ψ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hΨs
  let e := LinearEquiv.ofBijective Ψ ⟨hΨi, hΨs⟩
  have hcomm : ∀ z, e (Algebra.lmul L (L ⊗[S] (S ⊗[A] G)) ((1 : L) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] x)) z) =
      Algebra.lmul L (L ⊗[S] M) ((1 : L) ⊗ₜ[S] θ x) (e z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul l w =>
      change e (((1 : L) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] x)) * (l ⊗ₜ w)) = ((1 : L) ⊗ₜ[S] θ x) * e (l ⊗ₜ w)
      have he' : ∀ (l' : L) (w' : S ⊗[A] G), e (l' ⊗ₜ w') = l' ⊗ₜ Φ w' := fun _ _ => rfl
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, he', he', Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, map_mul, hΦ, map_one, one_mul]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hconj : e.conj (Algebra.lmul L (L ⊗[S] (S ⊗[A] G)) ((1 : L) ⊗ₜ[S] ((1 : S) ⊗ₜ[A] x))) =
      Algebra.lmul L (L ⊗[S] M) ((1 : L) ⊗ₜ[S] θ x) := by
    refine LinearMap.ext fun z => ?_
    rw [LinearEquiv.conj_apply_apply, hcomm, LinearEquiv.apply_symm_apply]
  unfold genericCharpoly
  rw [← hconj, LinearEquiv.charpoly_conj]
  exact genericCharpoly_baseChange hω x

namespace Descent

namespace GenericData

namespace FiniteProjection

universe u v w

variable {B : Type u} [CommRing B] {D : GenericData B}
  {O : Type v} [CommRing O] [Algebra B O]
  {κ : Type w} [Field κ] {f : ℕ} (Z : FiniteProjection D O κ f)

theorem charpoly_xE [Module.Flat B O] [D.P.IsPrime]
    (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr) (i : Fin D.m)
    (Q : Polynomial D.polyRing)
    (hQ : Q.map (algebraMap D.polyRing (FractionRing D.polyRing)) =
      (letI := D.grAlgebra; haveI := hfin; genericCharpoly D.polyRing D.gr (D.grX i))) :
    haveI := weightedReesT_span_isPrime (κ := κ) (υ := Fin f) (e := D.n) D.n_pos
    haveI : IsDomain (genericRankRees_S D κ f) := Ideal.Quotient.isDomain _
    letI := Z.algebraM
    letI : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
    haveI := Z.moduleFinite_quot
    (Q.map Z.omega).map (algebraMap (genericRankRees_S D κ f)
      (FractionRing (genericRankRees_S D κ f))) =
      genericCharpoly (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT)
        (Ideal.Quotient.mk _ (xE D O i)) := by
  let _ := D.grAlgebra
  have : Module.Finite D.polyRing D.gr := hfin
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (genericRankRees_S D κ f) (genericRankRees_E D O ⧸ Z.idealT) := Algebra.toModule
  have := Z.moduleFinite_quot
  have := weightedReesT_span_isPrime (κ := κ) (υ := Fin f) (e := D.n) D.n_pos
  have : IsDomain (genericRankRees_S D κ f) := Ideal.Quotient.isDomain _
  have hspan : ∀ m : genericRankRees_E D O ⧸ Z.idealT,
      m ∈ Submodule.span (genericRankRees_S D κ f) (Set.range Z.theta) := by
    intro m
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
    exact Z.mk_mem_span_theta y
  have key := genericRankCharpoly_eq (A := D.polyRing) (G := D.gr) Z.omega Z.omega_injective Z.theta
    (fun a γ => Z.theta_smul a γ) hspan Z.rank_quot (D.grX i)
  have hx : Z.theta (D.grX i) = Ideal.Quotient.mk _ (xE D O i) := by
    rw [GenericData.grX, theta_mk, genericRankRees_reesMap_X]
  rw [hx] at key
  refine Eq.trans ?_ key.symm
  rw [← hQ, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  simp only [RingHom.comp_apply]
  rw [IsFractionRing.lift_algebraMap]
  rfl

end FiniteProjection

end GenericData

end Descent

end LargeCharacteristic
