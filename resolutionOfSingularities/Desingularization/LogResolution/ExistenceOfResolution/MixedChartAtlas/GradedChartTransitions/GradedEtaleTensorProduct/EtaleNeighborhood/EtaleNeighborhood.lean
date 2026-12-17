import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.Defs
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.QuotientSection
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.EtaleNeighborhood
open scoped TensorProduct

section
universe u v
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.exists_idempotent_of_formallyUnramified {Λ B : Type u} [CommRing Λ] [CommRing B] [Algebra Λ B] [Algebra.FormallyUnramified Λ B]
    [Algebra.EssFiniteType Λ B] (I : Ideal Λ) (σ : B →ₐ[Λ] Λ ⧸ I) :
    ∃ e : B, σ e = 1 ∧ ∀ b : B, σ b = 0 → e * b ∈ Ideal.map (algebraMap Λ B) I := by
  obtain ⟨t, ht, ht1⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := Λ) (S := B)).mp
    inferInstance
  obtain ⟨e, he⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift I σ t)
  refine ⟨e, ?_, fun b hb => ?_⟩
  · have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection I σ (Ideal.Quotient.mk _ e) = σ e := rfl
    rw [← h1, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.quotientSection_tensorLift, ht1, map_one]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, he]
    have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift I σ) (ht b)
    simp only [map_mul, map_sub, map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift, Algebra.TensorProduct.lift_tmul, map_one,
      AlgHom.coe_comp, Function.comp_apply, hb, mul_one, one_mul, sub_zero] at h2
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DiagonalSectionModIdeal.tensorLift, mul_comm] using h2

section
variable {P : Type v} {Λ SB : Type u} [CommRing P] [CommRing Λ] [CommRing SB] [Algebra P Λ]
  [Algebra P SB] (I : Ideal Λ) (φ : SB →+* Λ ⧸ I)
  (hφ : ∀ p : P, φ (algebraMap P SB p) = Ideal.Quotient.mk I (algebraMap P Λ p))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.liftedAlgHom : SB →ₐ[P] Λ ⧸ I where
  toRingHom := φ
  commutes' p := by
    show φ _ = _
    rw [hφ, Ideal.Quotient.mk_algebraMap]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection : Λ ⊗[P] SB →ₐ[Λ] Λ ⧸ I :=
  Algebra.TensorProduct.lift (Algebra.ofId Λ (Λ ⧸ I)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.liftedAlgHom I φ hφ) (fun _ _ => Commute.all _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection_includeRight (s : SB) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ (Algebra.TensorProduct.includeRight s) = φ s := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.liftedAlgHom, Algebra.TensorProduct.includeRight_apply]

end

section
variable {P : Type v} {Λ SB : Type u} [CommRing P] [CommRing Λ] [CommRing SB] [Algebra P Λ]
  [Algebra P SB] [Algebra.FormallyEtale P SB] [Algebra.EssFiniteType P SB]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.exists_etale_neighborhood (I : Ideal Λ) (φ : SB →+* Λ ⧸ I)
    (hφ : ∀ p : P, φ (algebraMap P SB p) = Ideal.Quotient.mk I (algebraMap P Λ p)) :
    ∃ (E : Type u) (_ : CommRing E) (κ : Λ →+* E) (ψ : SB →+* E) (r : E →+* Λ ⧸ I),
    κ.FormallyEtale ∧ κ.EssFiniteType ∧ ψ.comp (algebraMap P SB) = κ.comp (algebraMap P Λ) ∧
    r.comp κ = Ideal.Quotient.mk I ∧ r.comp ψ = φ ∧ ∀ z : E, ∃ y : Λ, z - κ y ∈ I.map κ := by
  obtain ⟨e, he1, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.exists_idempotent_of_formallyUnramified (Λ := Λ) (B := Λ ⊗[P] SB) I (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ)
  have hu : IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ).toRingHom e) := by
    show IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ e)
    rw [he1]; exact isUnit_one
  let r : Localization.Away e →+* Λ ⧸ I := IsLocalization.Away.lift e hu
  have hr : ∀ b, r (algebraMap _ _ b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ b := fun b =>
    IsLocalization.Away.lift_eq e hu b
  have hκ : ∀ y : Λ, algebraMap Λ (Localization.Away e) y =
      algebraMap (Λ ⊗[P] SB) _ (algebraMap Λ _ y) :=
    fun y => IsScalarTower.algebraMap_apply _ _ _ y
  set J := I.map (algebraMap Λ (Localization.Away e)) with hJdef
  have hJ : ∀ b ∈ Ideal.map (algebraMap Λ (Λ ⊗[P] SB)) I,
      algebraMap (Λ ⊗[P] SB) (Localization.Away e) b ∈ J := by
    intro b hb
    have : Ideal.map (algebraMap (Λ ⊗[P] SB) (Localization.Away e))
        (Ideal.map (algebraMap Λ (Λ ⊗[P] SB)) I) = J := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [← this]; exact Ideal.mem_map_of_mem _ hb
  have hsig : ∀ y : Λ, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ (algebraMap Λ _ y) = Ideal.Quotient.mk I y := fun y => by
    rw [AlgHom.commutes]; rfl
  have heu : IsUnit (algebraMap (Λ ⊗[P] SB) (Localization.Away e) e) :=
    IsLocalization.Away.algebraMap_isUnit e
  have he1' : Ideal.Quotient.mk J (algebraMap _ (Localization.Away e) e) = 1 := by
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ (e - 1) = 0 := by rw [map_sub, he1, map_one, sub_self]
    have h := hJ _ (he _ h0)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, map_sub, map_one] at h
    obtain ⟨w, hw⟩ := heu.exists_left_inv
    have := congrArg (Ideal.Quotient.mk J w * ·) h
    simp only [mul_zero, ← mul_assoc, ← map_mul, hw, one_mul] at this
    exact sub_eq_zero.mp this
  have hb : ∀ b : Λ ⊗[P] SB, ∃ y : Λ, Ideal.Quotient.mk J (algebraMap _ (Localization.Away e) b) =
      Ideal.Quotient.mk J (algebraMap Λ _ y) := by
    intro b
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ b)
    refine ⟨y, ?_⟩
    have h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection I φ hφ (b - algebraMap Λ _ y) = 0 := by rw [map_sub, hsig, hy, sub_self]
    have h := hJ _ (he _ h0)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul, he1', one_mul, map_sub, map_sub,
      sub_eq_zero, ← hκ] at h
    exact h
  refine ⟨Localization.Away e, inferInstance, algebraMap Λ _,
    (algebraMap (Λ ⊗[P] SB) (Localization.Away e)).comp
      (Algebra.TensorProduct.includeRight (R := P) (A := Λ) (B := SB)).toRingHom, r,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RingHom.formallyEtale_algebraMap]; infer_instance
  · rw [RingHom.essFiniteType_algebraMap]; infer_instance
  · ext p
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, hκ]
    rw [← IsScalarTower.algebraMap_apply P Λ (Λ ⊗[P] SB),
      ← IsScalarTower.algebraMap_apply P (Λ ⊗[P] SB) (Localization.Away e)]
  · ext y
    simp only [RingHom.comp_apply, hκ, hr, hsig]
  · ext s
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.tensorSection_includeRight]
  · intro z
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) z
    obtain ⟨y, hy⟩ := hb x
    refine ⟨y, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have hs : Ideal.Quotient.mk J (algebraMap _ (Localization.Away e) (s : Λ ⊗[P] SB)) = 1 := by
      obtain ⟨m, hm⟩ := s.2
      rw [← hm, map_pow, map_pow, he1', one_pow]
    have h1 := IsLocalization.mk'_spec (Localization.Away e) x s
    have := congrArg (Ideal.Quotient.mk J) h1
    rw [map_mul, hs, mul_one] at this
    rw [this, hy]

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.existsEtaleNeighborhood : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.ExistsEtaleNeighborhood.{u, v} := by
  intro P Λ SB _ _ _ τB hτ hτf θ I φ hφ
  let := θ.toAlgebra
  let := τB.toAlgebra
  have : Algebra.FormallyEtale P SB := hτ
  have : Algebra.EssFiniteType P SB := hτf
  have hφ' : ∀ p : P, φ (algebraMap P SB p) = Ideal.Quotient.mk I (algebraMap P Λ p) :=
    fun p => RingHom.congr_fun hφ p
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.exists_etale_neighborhood I φ hφ'

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedEtaleTensorProduct.EtaleNeighborhood.EtaleNeighborhood
