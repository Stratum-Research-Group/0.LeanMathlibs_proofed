import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.ParameterUnits
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.VertexLocalization
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.LocalizationLifts
universe u

section

open IsLocalRing

section
variable {E : Type u} [CommRing E] (P : Ideal E) [P.IsPrime] {F : Type u} [Field F] (ΘE : E →+* F)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_mem_primeCompl (hker : ∀ e, ΘE e = 0 → ∃ s, s ∉ P ∧ s * e = 0) {s : E} (hs : s ∈ P.primeCompl) : IsUnit (ΘE s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  obtain ⟨s', hs', h0⟩ := hker s h
  exact (Ideal.IsPrime.mem_or_mem inferInstance (h0 ▸ P.zero_mem)).elim hs' hs

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift (hker : ∀ e, ΘE e = 0 → ∃ s, s ∉ P ∧ s * e = 0) : Localization.AtPrime P →+* F :=
  IsLocalization.lift (M := P.primeCompl) (fun s => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_mem_primeCompl P ΘE hker s.2)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_algebraMap (hker : ∀ e, ΘE e = 0 → ∃ s, s ∉ P ∧ s * e = 0) (e : E) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (algebraMap E _ e) = ΘE e := IsLocalization.lift_eq _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_injective (hker : ∀ e, ΘE e = 0 → ∃ s, s ∉ P ∧ s * e = 0) : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨e, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
  have h1 : ΘE e = 0 := by
    have := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker) (IsLocalization.mk'_spec (Localization.AtPrime P) e s)
    rw [map_mul, hz, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_algebraMap] at this
    exact this.symm
  obtain ⟨s', hs', h0⟩ := hker e h1
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨s', hs'⟩, h0⟩

end

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] [IsDomain C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)
  {EP : Type u} [CommRing EP] (θ : EP →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (cE : C →+* EP) (ξ η : Fin r → EP)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_evalVertexCoordinates (hl : ∀ D, l D ≠ 0) (hc : ∀ a, θ (cE a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a)
    (hξ : ∀ D, θ (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))))
    (hη : ∀ D, θ (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)))) :
    θ.comp (MvPolynomial.eval₂Hom cE (Sum.elim ξ η)) = (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).comp (Ideal.Quotient.mk _) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, hc]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLift_mk_C]
    rfl
  · rintro (D | D)
    · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inl, hξ]
    · simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, hη]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_ker_evalVertexCoordinates (hl : ∀ D, l D ≠ 0) (hθ : Function.Injective θ) (hc : ∀ a, θ (cE a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a)
    (hξ : ∀ D, θ (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))))
    (hη : ∀ D, θ (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D))))
    (a : MvPolynomial (Fin r ⊕ Fin r) C)
    (ha : a ∈ (Ideal.span (Set.range fun D : Fin r =>
      (if D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ then MvPolynomial.C (l D) - MvPolynomial.X (Sum.inl D) ^ 2 * MvPolynomial.X (Sum.inr D)
      else MvPolynomial.X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C)))) :
    MvPolynomial.eval₂Hom cE (Sum.elim ξ η) a = 0 := by
  apply hθ
  rw [map_zero, ← RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_evalVertexCoordinates τ l θ cE ξ η hl hc hξ hη, RingHom.comp_apply,
    Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift (hl : ∀ D, l D ≠ 0) (hθ : Function.Injective θ) (hc : ∀ a, θ (cE a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a)
    (hξ : ∀ D, θ (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))))
    (hη : ∀ D, θ (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)))) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) →+* EP :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom cE (Sum.elim ξ η)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_ker_evalVertexCoordinates τ l θ cE ξ η hl hθ hc hξ hη)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_vertexRingLift (hl : ∀ D, l D ≠ 0) (hθ : Function.Injective θ) (hc : ∀ a, θ (cE a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a)
    (hξ : ∀ D, θ (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))))
    (hη : ∀ D, θ (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)))) :
    θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift τ l θ cE ξ η hl hθ hc hξ hη) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl := by
  apply Ideal.Quotient.ringHom_ext
  rw [RingHom.comp_assoc, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift, Ideal.Quotient.lift_comp_mk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_evalVertexCoordinates τ l θ cE ξ η hl hc hξ hη]

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift_algebraMap (hl : ∀ D, l D ≠ 0) (hθ : Function.Injective θ) (hc : ∀ a, θ (cE a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a)
    (hξ : ∀ D, θ (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))))
    (hη : ∀ D, θ (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D)))) (a : C) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift τ l θ cE ξ η hl hθ hc hξ hη (algebraMap C _ a) = cE a := by
  rw [← Ideal.Quotient.mk_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift, Ideal.Quotient.lift_mk, MvPolynomial.algebraMap_eq]
  simp

end

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] [IsDomain C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)
  {EP : Type u} [CommRing EP] [IsLocalRing EP] (ι₀ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) →+* EP)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) := (maximalIdeal EP).comap ι₀

instance _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime_isPrime : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).IsPrime := Ideal.IsPrime.comap ι₀

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_mem_vertexPrime_compl (s : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).primeCompl) : IsUnit (ι₀ s) := by
  have hs : ι₀ s ∉ maximalIdeal EP := s.2
  exact not_not.1 (fun h => hs ((mem_maximalIdeal _).2 h))

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀) →+* EP :=
  IsLocalization.lift (M := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).primeCompl) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_mem_vertexPrime_compl τ l ι₀)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_algebraMap (p : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀ (algebraMap _ _ p) = ι₀ p := IsLocalization.lift_eq _ _

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_isUnit_vertexLocalRingLift (z : Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) (hz : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀ z)) : IsUnit z := by
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).primeCompl z
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀) hs
  simp only [map_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_algebraMap] at h1
  have hp : IsUnit (ι₀ p) := by rw [← h1]; exact hz.mul (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_mem_vertexPrime_compl τ l ι₀ s)
  have hpP : p ∈ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).primeCompl := fun h => (mem_maximalIdeal _).1 h hp
  have h2 : IsUnit (z * algebraMap _ (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) (s : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ))) := by
    rw [hs]; exact IsLocalization.map_units _ (⟨p, hpP⟩ : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).primeCompl)
  exact isUnit_of_mul_isUnit_left h2

end

section
set_option synthInstance.maxHeartbeats 400000
variable {C : Type u} [CommRing C] [IsDomain C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)
  {EP : Type u} [CommRing EP] [IsLocalRing EP] (ι₀ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ) →+* EP)

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_injective (hl : ∀ D, l D ≠ 0) (θ : EP →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (hθι : θ.comp ι₀ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl)
    [IsDomain (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀))] : Function.Injective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨⟨p, s⟩, hs⟩ := IsLocalization.surj (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).primeCompl z
  have h1 := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀) hs
  simp only [map_mul, hz, zero_mul, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_algebraMap] at h1
  have hvp : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl p = 0 := by rw [← hθι, RingHom.comp_apply, ← h1, map_zero]
  obtain ⟨k, hk⟩ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.exists_pow_mul_eq_zero_of_vertexToRationalFunctions_eq_zero τ l hl hvp
  have hx : algebraMap _ (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexProduct τ l) ≠ 0 := by
    intro h0
    have h2 := congrArg (fun w => θ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀ w)) h0
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_algebraMap, map_zero] at h2
    rw [← RingHom.comp_apply θ ι₀, hθι] at h2
    exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_vertexToRationalFunctions_vertexProduct τ l hl).ne_zero h2
  have hp : algebraMap _ (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) p = 0 := by
    have h3 := congrArg (algebraMap _ (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀))) hk
    rw [map_mul, map_pow, map_zero] at h3
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hx)
  simp only at hs
  rw [hp] at hs
  exact (IsLocalization.map_units _ s).mul_left_eq_zero.1 hs

set_option maxHeartbeats 800000 in
lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_range_of_isIntegralElem_of_isIntegrallyClosed (hl : ∀ D, l D ≠ 0) (θ : EP →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (hθ : Function.Injective θ)
    (hθι : θ.comp ι₀ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl) [IsDomain (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀))]
    [IsIntegrallyClosed (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀))] {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r}
    (hy : (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)).IsIntegralElem y) : y ∈ (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)).range := by
  have hg : Function.Injective (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)) := hθ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_injective τ l ι₀ hl θ hθι)
  let j : FractionRing (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r := IsFractionRing.lift hg
  have hj : ∀ z, j (algebraMap _ _ z) = (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)) z := IsFractionRing.lift_algebraMap hg
  have hS : ∀ p : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl p ∈ j.fieldRange := fun p => by
    refine ⟨algebraMap _ _ (algebraMap _ (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) p), ?_⟩
    rw [hj, RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_algebraMap, ← RingHom.comp_apply, hθι]
  have hX := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.variable_mem_of_vertexToRationalFunctions_mem τ l hl j.fieldRange hS
  have hpoly : ∀ q : MvPolynomial (Fin r) C, algebraMap _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) q ∈ j.fieldRange := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => have := hS (algebraMap C _ a); rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions_algebraMap] at this; exact this
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p D hp => rw [map_mul]; exact mul_mem hp (hX D)
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin r) C) y
  have hyS : y ∈ j.fieldRange := hab ▸ div_mem (hpoly a) (hpoly b)
  obtain ⟨y', rfl⟩ := RingHom.mem_fieldRange.1 hyS
  obtain ⟨p, hpm, hpe⟩ := hy
  have hint : IsIntegral (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) y' := by
    refine ⟨p, hpm, j.injective ?_⟩
    rw [map_zero, Polynomial.hom_eval₂]
    have e : j.comp (algebraMap _ _) = θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀) := RingHom.ext hj
    rw [e]; exact hpe
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨z, ?_⟩
  rw [← hj, hz]

end

section
set_option synthInstance.maxHeartbeats 400000

lemma _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_of_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (f : R →+* S) (g : S →+* T)
    {y : T} (h : (g.comp f).IsIntegralElem y) : g.IsIntegralElem y := by
  obtain ⟨p, hpm, hpe⟩ := h
  exact ⟨p.map f, hpm.map f, by rw [Polynomial.eval₂_map]; exact hpe⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isRegularLocalRing_of_vertexRing_regular {E : Type u} [CommRing E] (P : Ideal E) [P.IsPrime]
    {C : Type u} [CommRing C] [IsDomain C] [IsLocalRing C] {r : ℕ} (τ : Fin r → Fin 4) (l : Fin r → C)
    (hl : ∀ D, l D ≠ 0) (ΘE : E →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.RationalFunctions C r) (hker : ∀ e, ΘE e = 0 → ∃ s, s ∉ P ∧ s * e = 0)
    (cE : C →+* Localization.AtPrime P) (hcE : (maximalIdeal (Localization.AtPrime P)).comap cE = maximalIdeal C)
    (hc : ∀ a, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (cE a) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.constantToRationalFunctions a) (ξ η : Fin r → Localization.AtPrime P)
    (hξ : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (ξ D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl D))))
    (hη : ∀ D, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker (η D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inr D))))
    (u : E) (huU : IsUnit u) (hu : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (ΘE u))
    (hstruct : ∀ e : E, ∃ (k : ℕ) (w : E), e * u ^ k = w ∧ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (ΘE w))
    (hRv : ∀ (P' : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ))) [P'.IsPrime],
      P'.comap (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ))) = maximalIdeal C → IsRegularLocalRing (Localization.AtPrime P')) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have hθ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_injective P ΘE hker
  set θ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift P ΘE hker with hθdef
  set ι₀ := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift τ l θ cE ξ η hl hθ hc hξ hη with hι₀
  have hθι : θ.comp ι₀ = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.comp_vertexRingLift τ l θ cE ξ η hl hθ hc hξ hη
  have hιC : ι₀.comp (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ))) = cE :=
    RingHom.ext fun a => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexRingLift_algebraMap τ l θ cE ξ η hl hθ hc hξ hη a
  have hcomap : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀).comap (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ))) = maximalIdeal C := by
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime, Ideal.comap_comap, hιC, hcE]
  haveI := hRv (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀) hcomap
  haveI : IsIntegrallyClosed (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀)) := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
  have hint : ∀ e : E, (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl).IsIntegralElem (ΘE e) → ΘE e ∈ (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)).range := by
    intro e he
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.mem_range_of_isIntegralElem_of_isIntegrallyClosed τ l ι₀ hl θ hθ hθι ?_
    refine _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isIntegralElem_of_comp (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀))) _ ?_
    have e1 : (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)).comp (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.middleTypeSet τ)) (Localization.AtPrime (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexPrime τ l ι₀))) =
        _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexToRationalFunctions τ l hl := by
      rw [← hθι]; exact RingHom.ext fun p => by simp only [RingHom.comp_apply, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_algebraMap]
    rw [e1]; exact he
  have hrange : ∀ e : E, ∃ z, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀ z = algebraMap E _ e := by
    intro e
    have hmem : ΘE e ∈ (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)).range := by
      obtain ⟨k, w, hw, hwi⟩ := hstruct e
      obtain ⟨zw, hzw⟩ := hint w hwi
      obtain ⟨zu, hzu⟩ := hint u hu
      have hzu' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀ zu = algebraMap E _ u := hθ (by rw [← RingHom.comp_apply, hzu, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_algebraMap])
      have hzuU : IsUnit zu := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_isUnit_vertexLocalRingLift τ l ι₀ zu (by rw [hzu']; exact huU.map _)
      refine ⟨zw * ↑(hzuU.unit⁻¹) ^ k, ?_⟩
      rw [map_mul, map_pow, hzw, ← hw, map_mul, map_pow, ← hzu]
      have h1 : (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)) zu * (θ.comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)) ↑(hzuU.unit⁻¹) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      rw [mul_assoc, ← mul_pow, h1, one_pow, mul_one]
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, hθ (by rw [← RingHom.comp_apply, hz, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.localizationAtPrimeLift_algebraMap])⟩
  have hsurj : Function.Surjective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀) := by
    intro x
    obtain ⟨⟨e, s⟩, hs⟩ := IsLocalization.surj P.primeCompl x
    obtain ⟨ze, hze⟩ := hrange e
    obtain ⟨zs, hzs⟩ := hrange s
    have hzsU : IsUnit zs := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.isUnit_of_isUnit_vertexLocalRingLift τ l ι₀ zs (by rw [hzs]; exact IsLocalization.map_units _ s)
    refine ⟨ze * ↑(hzsU.unit⁻¹), ?_⟩
    have hsU : IsUnit (algebraMap E (Localization.AtPrime P) s) := IsLocalization.map_units _ s
    apply hsU.mul_left_injective
    simp only at hs ⊢
    rw [hs, map_mul, mul_assoc, ← hzs, ← map_mul, IsUnit.val_inv_mul, map_one, mul_one, hze]
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift τ l ι₀)
    ⟨_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.vertexLocalRingLift_injective τ l ι₀ hl θ hθι, hsurj⟩)

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.SmoothChart.LocalizationLifts
