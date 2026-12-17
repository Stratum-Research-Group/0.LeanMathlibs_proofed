import Desingularization.FunctorialResolution.FiberPointConstruction.ChartOverlaps
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.SmoothPairIndependence.OverlapSpans
namespace Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
set_option maxHeartbeats 800000

universe u

section

open TensorProduct
open scoped nonZeroDivisors

noncomputable section

section

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.isLocalization_of_exists_unit_denominator {R L : Type u} [CommRing R] [CommRing L] [Algebra R L] [IsArtinianRing L] (S : Subalgebra R L)
    (h : ∀ y : L, ∃ a ∈ S, ∃ s ∈ S, IsUnit s ∧ y * s = a) : IsLocalization (nonZeroDivisors S) L := by
  refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, by rw [Subtype.ext hxy]⟩⟩
  · apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨a, ha, s, -, hs, e⟩ := h z
    have h1 : (⟨a, ha⟩ : S) * (y : S) = 0 := by
      apply Subtype.ext
      show a * ((y : S) : L) = 0
      rw [← e, mul_comm z s, mul_assoc]
      change s * (z * algebraMap S L y) = 0
      rw [hz, mul_zero]
    have h2 := (mul_right_mem_nonZeroDivisors_eq_zero_iff y.2).1 h1
    have h3 : a = 0 := congrArg Subtype.val h2
    rw [h3] at e
    exact (hs.mul_left_eq_zero).1 e
  · obtain ⟨a, ha, s, hsS, hs, e⟩ := h z
    have hs0 : (⟨s, hsS⟩ : S) ∈ nonZeroDivisors S := by
      rw [mem_nonZeroDivisors_iff_right]
      intro r hr
      apply Subtype.ext
      have := congrArg Subtype.val hr
      change (r : L) * s = 0 at this
      exact (hs.mul_left_eq_zero).1 this
    exact ⟨⟨⟨a, ha⟩, ⟨_, hs0⟩⟩, e⟩

end

section

variable {A K B KB : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
  [Algebra A B]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeCoefficient (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (ν : ℕ × ℕ) : Q.bigradedAlgebra →ₗ[A] K where
  toFun f := (f : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν
  map_add' f g := by simp
  map_smul' a f := by simp

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeInclusion (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (ν : ℕ × ℕ) : Q.piece ν →ₗ[A] Q.bigradedAlgebra where
  toFun x := Q.generator x.2
  map_add' x y := Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial])
  map_smul' a x := Subtype.ext (by simp [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial])

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeCoefficient_comp_degreeInclusion (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (ν : ℕ × ℕ) : (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeCoefficient Q ν).comp (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeInclusion Q ν) = (Q.piece ν).subtype := by
  ext x
  show (AddMonoidAlgebra.single ν (x : K)).coeff ν = x
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeMul (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {μ : ℕ × ℕ} {z : K} (hz : z ∈ Q.piece μ) (ν ν' : ℕ × ℕ) (h : ν + μ = ν') :
    Q.piece ν →ₗ[A] Q.piece ν' where
  toFun x := ⟨x * z, h ▸ Q.mul_mem_piece ν μ x z x.2 hz⟩
  map_add' x y := Subtype.ext (add_mul _ _ _)
  map_smul' a x := Subtype.ext (smul_mul_assoc _ _ _)

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.lTensor_degreeMul (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {μ : ℕ × ℕ} {z : K} (hz : z ∈ Q.piece μ) (ν ν' : ℕ × ℕ) (h : ν + μ = ν')
    (t : B ⊗[A] Q.piece ν) :
    LinearMap.lTensor B (Q.piece ν').subtype (LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeMul Q hz ν ν' h) t) =
      LinearMap.lTensor B (Q.piece ν).subtype t * ((1 : B) ⊗ₜ[A] z) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rfl
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) :
    B ⊗[A] K →+* KB :=
  letI : Algebra A KB := ((algebraMap B KB).comp (algebraMap A B)).toAlgebra
  (Algebra.TensorProduct.lift ({ algebraMap B KB with commutes' := fun _ => rfl } : B →ₐ[A] KB)
    ({ φ with commutes' := fun a => RingHom.congr_fun hφ a } : K →ₐ[A] KB) (fun _ _ => Commute.all _ _)).toRingHom

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_tmul (φ : K →+* KB) (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (b : B) (y : K) : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ (b ⊗ₜ y) = algebraMap B KB b * φ y := rfl

lemma _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_clear_denominator (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (hrep : ∀ y : K, ∃ ν, ∃ x₁ ∈ Q.piece ν, ∃ x₂ ∈ Q.piece ν, IsUnit x₂ ∧ y * x₂ = x₁) (t : B ⊗[A] K) :
    ∃ ν, ∃ d ∈ Q.piece ν, IsUnit d ∧ ∃ t' : B ⊗[A] Q.piece ν,
      t * ((1 : B) ⊗ₜ[A] d) = LinearMap.lTensor B (Q.piece ν).subtype t' := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, Q.one_mem_piece, isUnit_one, 0, by simp⟩
  | tmul b y =>
    obtain ⟨ν, x₁, h₁, x₂, h₂, hu, he⟩ := hrep y
    refine ⟨ν, x₂, h₂, hu, b ⊗ₜ ⟨x₁, h₁⟩, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, he, LinearMap.lTensor_tmul]
    rfl
  | add s t hs ht =>
    obtain ⟨ν₁, d₁, hd₁, hu₁, s', hs'⟩ := hs
    obtain ⟨ν₂, d₂, hd₂, hu₂, t', ht'⟩ := ht
    refine ⟨ν₁ + ν₂, d₁ * d₂, Q.mul_mem_piece _ _ _ _ hd₁ hd₂, hu₁.mul hu₂,
      LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeMul Q hd₂ ν₁ (ν₁ + ν₂) rfl) s' +
        LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeMul Q hd₁ ν₂ (ν₁ + ν₂) (add_comm _ _)) t', ?_⟩
    rw [map_add, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.lTensor_degreeMul, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.lTensor_degreeMul, ← hs', ← ht', add_mul]
    have e1 : ((1 : B) ⊗ₜ[A] (d₁ * d₂)) = ((1 : B) ⊗ₜ[A] d₁) * ((1 : B) ⊗ₜ[A] d₂) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e1]
    congr 1
    · rw [mul_assoc]
    · rw [mul_comm ((1 : B) ⊗ₜ[A] d₁), mul_assoc]

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField_injective {φ : K →+* KB} {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB}
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (hBC : _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB)
    (hrep : ∀ y : K, ∃ ν, ∃ x₁ ∈ Q.piece ν, ∃ x₂ ∈ Q.piece ν, IsUnit x₂ ∧ y * x₂ = x₁) :
    Function.Injective (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  refine hBC.2.2.elim fun Φ hΦ => ?_
  obtain ⟨ν, d, hd, hu, t', ht'⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.exists_clear_denominator (B := B) Q hrep t
  have hdeg : ∀ s : B ⊗[A] Q.piece ν, ((Φ (LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeInclusion Q ν) s) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ (LinearMap.lTensor B (Q.piece ν).subtype s)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul b x =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      exact hΦ ν x x.2 b
    | add s s' hs hs' =>
      rw [map_add, map_add, map_add, Subalgebra.coe_add, hs, hs', ← AddMonoidAlgebra.single_add, map_add]
  have h0 : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.tensorToField φ hφ (LinearMap.lTensor B (Q.piece ν).subtype t') = 0 := by
    rw [← ht', map_mul, ht, zero_mul]
  have h1 : Φ (LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeInclusion Q ν) t') = 0 := by
    apply Subtype.ext
    rw [hdeg, h0, AddMonoidAlgebra.single_zero]
    rfl
  have h2 : LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeInclusion Q ν) t' = 0 := by
    rw [← map_zero Φ] at h1
    exact Φ.injective h1
  have h3 : LinearMap.lTensor B (Q.piece ν).subtype t' =
      LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeCoefficient Q ν) (LinearMap.lTensor B (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeInclusion Q ν) t') := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.degreeCoefficient_comp_degreeInclusion]
  rw [h3, h2, map_zero] at ht'
  have hu' : IsUnit ((1 : B) ⊗ₜ[A] d) := hu.map (Algebra.TensorProduct.includeRight : K →ₐ[A] B ⊗[A] K)
  exact hu'.mul_left_eq_zero.1 ht'

end

section

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.mem_of_isIntegral_of_closed_embedding {B KB C : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [IsArtinianRing KB]
    [CommRing C] [IsIntegrallyClosed C] (Θ : C →+* KB) (hΘ : Function.Injective Θ) (R : Subalgebra B KB)
    (hR : ∀ x, x ∈ R ↔ ∃ c, Θ c = x) (hrat : ∀ y : KB, ∃ a ∈ R, ∃ s ∈ R, IsUnit s ∧ y * s = a)
    (y : KB) (hy : IsIntegral R y) : y ∈ R := by
  classical
  have hU : ∀ c : nonZeroDivisors C, IsUnit (Θ c) := by
    intro c
    apply IsArtinianRing.isUnit_of_mem_nonZeroDivisors
    rw [mem_nonZeroDivisors_iff_right]
    intro z hz
    obtain ⟨a, ha, s, -, hs, e⟩ := hrat z
    obtain ⟨cb, rfl⟩ := (hR a).1 ha
    have h1 : Θ (cb * c) = 0 := by rw [map_mul, ← e, mul_assoc, mul_comm s, ← mul_assoc, hz, zero_mul]
    have h2 : cb * c = 0 := hΘ (by rw [h1, map_zero])
    have h3 : cb = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff c.2).1 h2
    rw [h3, map_zero] at e
    exact (hs.mul_left_eq_zero).1 e
  let θ : FractionRing C →+* KB := IsLocalization.lift (M := nonZeroDivisors C) hU
  have hθ : Function.Injective θ := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    constructor
    · intro h; rw [IsLocalization.injective (FractionRing C) (le_refl _) h]
    · intro h; rw [hΘ h]
  have hθC : ∀ c : C, θ (algebraMap C (FractionRing C) c) = Θ c := fun c => IsLocalization.lift_eq hU c
  obtain ⟨a, ha, s, hsR, hs, e⟩ := hrat y
  obtain ⟨ca, rfl⟩ := (hR a).1 ha
  obtain ⟨cs, rfl⟩ := (hR s).1 hsR
  have hcs : cs ∈ nonZeroDivisors C := by
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    apply hΘ
    have := congrArg Θ hx
    rw [map_mul, map_zero] at this
    rw [map_zero]
    exact (hs.mul_left_eq_zero).1 this
  let w : FractionRing C := IsLocalization.mk' (FractionRing C) ca ⟨cs, hcs⟩
  have hθw : θ w = y := by
    rw [IsLocalization.lift_mk'_spec]
    show Θ ca = Θ cs * y
    rw [← e, mul_comm]
  let e0 : C →+* R := Θ.codRestrict R (fun c => (hR _).2 ⟨c, rfl⟩)
  have he0 : Function.Bijective e0 := by
    refine ⟨fun c c' h => hΘ (congrArg Subtype.val h), fun r => ?_⟩
    obtain ⟨c, hc⟩ := (hR _).1 r.2
    exact ⟨c, Subtype.ext hc⟩
  let eR := RingEquiv.ofBijective e0 he0
  have hΘe : ∀ r : R, Θ (eR.symm r) = (r : KB) := by
    intro r
    have : eR (eR.symm r) = r := eR.apply_symm_apply r
    exact congrArg Subtype.val this
  obtain ⟨p, hpm, hpe⟩ := hy
  have hwi : IsIntegral C w := by
    refine ⟨p.map eR.symm.toRingHom, hpm.map _, hθ ?_⟩
    rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hθw, ← hpe]
    congr 1
    ext r
    simp [hθC, hΘe]
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.isIntegral_iff (R := C) (K := FractionRing C)).1 hwi
  rw [hR]
  exact ⟨c, by rw [← hθC, hc, hθw]⟩

end

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.ScaledQuotients.DegreeCoefficients
