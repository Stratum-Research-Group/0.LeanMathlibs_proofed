import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.CoverAlgebras
import Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.ProductIdealNorms
import Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.FittingIdealsOfCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms

open Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

section

variable {k : Type u} [Field k] {R A X : Type u} [CommRing R] [CommRing A] [CommRing X] [Algebra R A]
  [Algebra R X] [Algebra k A] (T : A) {ι : Type} [Finite ι] (u : ι → SmoothCoverDescent.TensorFiber R A X)

def coverIdeal (I : ∀ α, Ideal (Localization.Away (u α))) : Ideal (SmoothCoverDescent.CoverProduct T u) :=
  Ideal.pi fun o => match o with
    | none => ⊤
    | some α => I α

theorem pow_mem_coverIdeal (I : ∀ α, Ideal (Localization.Away (u α))) (n : ℕ)
    (hI : ∀ α, algebraMap A (Localization.Away (u α)) T ^ n ∈ I α) :
    algebraMap A (SmoothCoverDescent.CoverProduct T u) T ^ n ∈ coverIdeal T u I := by
  have key : ∀ o, (algebraMap A (SmoothCoverDescent.CoverProduct T u) T ^ n) o ∈
      (match o with
        | none => ⊤
        | some α => I α : Ideal (Localization.Away (SmoothCoverDescent.coverFamily T u o))) := by
    rintro (_ | α)
    · exact Submodule.mem_top
    · exact hI α
  exact key

variable {κ : Type u} [Field κ] [Algebra k κ]

omit [Finite ι] in
lemma sSup_norm_image_congr {B : Type u} [CommRing B] {f g : B →+* HahnRing κ} (h : ∀ x, f x = g x) (S : Set B) :
    sSup ((fun x => hahnNorm (f x)) '' S) = sSup ((fun x => hahnNorm (g x)) '' S) := by
  have hfg : f = g := RingHom.ext h
  subst hfg
  rfl

theorem arc_on_cover_factors_through_chart (I : ∀ α, Ideal (Localization.Away (u α))) :
    ∀ z : HahnArc k κ (SmoothCoverDescent.CoverProduct T u) (algebraMap A (SmoothCoverDescent.CoverProduct T u) T),
      ∃ (α : ι) (g : Localization.Away (u α) →+* HahnRing κ), (∀ x, z.toAlgHom x = g (x (some α))) ∧
        supNorm z (Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (coverIdeal T u I) : Set (SmoothCoverDescent.CoverProduct T u)) =
          sSup ((fun x => hahnNorm (g x)) '' (I α : Set (Localization.Away (u α)))) := by
  intro z
  obtain ⟨o, g, hg⟩ := ringHom_pi_factors_through_eval
    (R := fun o => Localization.Away (SmoothCoverDescent.coverFamily T u o))
    (z.toAlgHom : SmoothCoverDescent.CoverProduct T u →+* HahnRing κ)
  cases o with
  | none =>
    exfalso
    have hunit : IsUnit ((algebraMap A (SmoothCoverDescent.CoverProduct T u) T) none) := by
      have h0 := IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (algebraMap A (SmoothCoverDescent.TensorFiber R A X) T))
        (algebraMap A (SmoothCoverDescent.TensorFiber R A X) T)
      rw [← IsScalarTower.algebraMap_apply A (SmoothCoverDescent.TensorFiber R A X)
        (Localization.Away (algebraMap A (SmoothCoverDescent.TensorFiber R A X) T))] at h0
      exact h0
    have h1 : hahnNorm (z.toAlgHom (algebraMap A (SmoothCoverDescent.CoverProduct T u) T)) = 1 := by
      rw [show z.toAlgHom (algebraMap A (SmoothCoverDescent.CoverProduct T u) T) =
        g ((algebraMap A (SmoothCoverDescent.CoverProduct T u) T) none) from hg _]
      exact HahnNorm.isUnit_iff_hahnNorm_eq_one.mp (hunit.map g)
    have h2 := z.hahnNorm_parameter_lt_one
    linarith
  | some α =>
    refine ⟨α, g, fun x => hg x, ?_⟩
    have e1 := SmoothCovers.supNorm_integralClosure z.toAlgHom (coverIdeal T u I)
    unfold setNorm at e1
    unfold supNorm
    rw [e1, coverIdeal]
    exact sSup_norm_pi_ideal (z.toAlgHom : SmoothCoverDescent.CoverProduct T u →+* HahnRing κ) (some α) g hg _

def tensorLift (y : A →ₐ[k] HahnRing κ) (ξX : X →+* HahnRing κ) (hc : ∀ r, y (algebraMap R A r) = ξX (algebraMap R X r)) :
    SmoothCoverDescent.TensorFiber R A X →+* HahnRing κ :=
  letI : Algebra R (HahnRing κ) := ((y : A →+* HahnRing κ).comp (algebraMap R A)).toAlgebra
  (Algebra.TensorProduct.lift
    ({ (y : A →+* HahnRing κ) with commutes' := fun _ => rfl } : A →ₐ[R] HahnRing κ)
    ({ ξX with commutes' := fun r => (hc r).symm } : X →ₐ[R] HahnRing κ)
    (fun _ _ => Commute.all _ _)).toRingHom

omit [Finite ι] in
lemma tensorLift_tmul (y : A →ₐ[k] HahnRing κ) (ξX : X →+* HahnRing κ) (hc : ∀ r, y (algebraMap R A r) = ξX (algebraMap R X r))
    (a : A) (x : X) : tensorLift y ξX hc (show SmoothCoverDescent.TensorFiber R A X from a ⊗ₜ x) = y a * ξX x := by
  rfl

omit [Finite ι] in
lemma tensorLift_algebraMap_left (y : A →ₐ[k] HahnRing κ) (ξX : X →+* HahnRing κ) (hc : ∀ r, y (algebraMap R A r) = ξX (algebraMap R X r))
    (a : A) : tensorLift y ξX hc (algebraMap A (SmoothCoverDescent.TensorFiber R A X) a) = y a := by
  have h := tensorLift_tmul y ξX hc a 1
  rw [map_one, mul_one] at h
  exact h

omit [Finite ι] in
lemma tensorLift_right (y : A →ₐ[k] HahnRing κ) (ξX : X →+* HahnRing κ) (hc : ∀ r, y (algebraMap R A r) = ξX (algebraMap R X r))
    (x : X) : tensorLift y ξX hc (SmoothCoverDescent.tensorIncludeRight R A X x) = ξX x := by
  have h := tensorLift_tmul y ξX hc 1 x
  rw [map_one, one_mul] at h
  exact h

omit [Finite ι] in
theorem exists_arc_on_cover_chart (yP : HahnArc k κ A T) (ξX : X →+* HahnRing κ) (hc : ∀ r, yP.toAlgHom (algebraMap R A r) = ξX (algebraMap R X r))
    (α : ι) (hu : IsUnit (tensorLift yP.toAlgHom ξX hc (u α))) :
    ∃ z : HahnArc k κ (SmoothCoverDescent.CoverProduct T u) (algebraMap A (SmoothCoverDescent.CoverProduct T u) T),
      (∀ a, z.toAlgHom (algebraMap A (SmoothCoverDescent.CoverProduct T u) a) = yP.toAlgHom a) ∧
      ∀ x, z.toAlgHom x = IsLocalization.Away.lift (S := Localization.Away (u α)) (u α) hu (x (some α)) := by
  let ψ : SmoothCoverDescent.CoverProduct T u →+* HahnRing κ :=
    (IsLocalization.Away.lift (S := Localization.Away (u α)) (u α) hu).comp
      (Pi.evalRingHom (fun o => Localization.Away (SmoothCoverDescent.coverFamily T u o)) (some α))
  have hψ : ∀ x, ψ x = IsLocalization.Away.lift (S := Localization.Away (u α)) (u α) hu (x (some α)) :=
    fun _ => rfl
  have hA : ∀ a, ψ (algebraMap A (SmoothCoverDescent.CoverProduct T u) a) = yP.toAlgHom a := by
    intro a
    rw [hψ]
    show IsLocalization.Away.lift (S := Localization.Away (u α)) (u α) hu
      (algebraMap A (Localization.Away (u α)) a) = yP.toAlgHom a
    rw [IsScalarTower.algebraMap_apply A (SmoothCoverDescent.TensorFiber R A X)]
    rw [show IsLocalization.Away.lift (S := Localization.Away (u α)) (u α) hu
        (algebraMap (SmoothCoverDescent.TensorFiber R A X) (Localization.Away (u α))
          (algebraMap A (SmoothCoverDescent.TensorFiber R A X) a)) =
        tensorLift yP.toAlgHom ξX hc (algebraMap A (SmoothCoverDescent.TensorFiber R A X) a) from
      IsLocalization.lift_eq _ _]
    exact tensorLift_algebraMap_left yP.toAlgHom ξX hc a
  have hk : ∀ c : k, ψ (algebraMap k (SmoothCoverDescent.CoverProduct T u) c) = algebraMap k (HahnRing κ) c := by
    intro c
    have := SmoothCoverDescent.cover_isScalarTower (R := R) (X := X) k T u
    rw [IsScalarTower.algebraMap_apply k A (SmoothCoverDescent.CoverProduct T u), hA]
    exact yP.toAlgHom.commutes c
  refine ⟨⟨AlgHom.mk ψ hk, ?_, ?_⟩, ?_, ?_⟩
  · show ψ (algebraMap A _ T) ≠ 0
    rw [hA]
    exact yP.parameter_ne_zero
  · show hahnNorm (ψ (algebraMap A _ T)) < 1
    rw [hA]
    exact yP.hahnNorm_parameter_lt_one
  · exact hA
  · exact hψ

theorem sSup_norm_map_ideal_eq_comp {C D : Type u} [CommRing C] [CommRing D] (f : C →+* D) (g : D →+* HahnRing κ) (J : Ideal C) :
    sSup ((fun x => hahnNorm (g x)) '' (J.map f : Set D)) = sSup ((fun x => hahnNorm ((g.comp f) x)) '' (J : Set C)) := by
  rw [sSup_norm_map g (J.map f), sSup_norm_map (g.comp f) J, Ideal.map_map]

end

end

end Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms
