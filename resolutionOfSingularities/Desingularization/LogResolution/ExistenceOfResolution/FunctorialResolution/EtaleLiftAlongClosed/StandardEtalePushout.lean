import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.Etale.StandardEtale
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.StandardEtalePushout
open Polynomial TensorProduct CategoryTheory

universe u

section

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.hasMap_iff_of_map_eq (P : StandardEtalePair C) (P' : StandardEtalePair A) (n : ℕ)
    (hf : P'.f.map (algebraMap A C) = P.f) (hg : P'.g.map (algebraMap A C) = P.g ^ (n + 1))
    {T : Type*} [CommRing T] [Algebra A T] [Algebra C T] [IsScalarTower A C T] (y : T) :
    P'.HasMap y ↔ P.HasMap y := by
  simp only [StandardEtalePair.HasMap]
  rw [← aeval_map_algebraMap C y P'.f, ← aeval_map_algebraMap C y P'.g, hf, hg, map_pow,
    isUnit_pow_succ_iff]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_lift_standardEtalePair (hφ : Function.Surjective (algebraMap A C)) [Nontrivial C] (P : StandardEtalePair C) :
    ∃ (P' : StandardEtalePair A) (n : ℕ), P'.f.map (algebraMap A C) = P.f ∧
      P'.g.map (algebraMap A C) = P.g ^ (n + 1) := by
  obtain ⟨p₁, p₂, n, hc⟩ := P.cond
  have hl : ∀ p : C[X], p ∈ lifts (algebraMap A C) := fun p =>
    (mem_lifts p).mpr (map_surjective _ hφ p)
  obtain ⟨f', hf', -, hm⟩ := lifts_and_degree_eq_and_monic (hl P.f) P.monic_f
  obtain ⟨g', hg'⟩ := map_surjective _ hφ P.g
  obtain ⟨q₁, hq₁⟩ := map_surjective _ hφ p₁
  obtain ⟨q₂, hq₂⟩ := map_surjective _ hφ p₂
  refine ⟨⟨f', hm, g' * (derivative f' * q₁ + f' * q₂), g' * q₁, g' * q₂, 1, by ring⟩, n, hf', ?_⟩
  simp only [Polynomial.map_mul, Polynomial.map_add, ← derivative_map, hf', hg', hq₁, hq₂]
  linear_combination P.g * hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_etale_pushout_of_standardEtale {B : Type u} [CommRing B] [Algebra C B] [Algebra A B] [IsScalarTower A C B]
    (hφ : Function.Surjective (algebraMap A C)) [Nontrivial C] [Algebra.IsStandardEtale C B] :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (ψ : A' →+* B), Algebra.Etale A A' ∧
      IsPushout (CommRingCat.ofHom (algebraMap A C)) (CommRingCat.ofHom (algebraMap A A'))
        (CommRingCat.ofHom (algebraMap C B)) (CommRingCat.ofHom ψ) := by
  obtain ⟨P⟩ := Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := C) (S := B)
  obtain ⟨P', n, hf, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.exists_lift_standardEtalePair hφ P.P
  have hx : P'.HasMap P.x := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.hasMap_iff_of_map_eq P.P P' n hf hg P.x).mpr P.hasMap
  have hy : P.HasMap ((1 : C) ⊗ₜ[A] P'.X) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.hasMap_iff_of_map_eq P.P P' n hf hg _).mp
      (P'.hasMap_X.map (Algebra.TensorProduct.includeRight (R := A) (A := C)))
  let μ : C ⊗[A] P'.Ring →ₐ[C] B :=
    Algebra.TensorProduct.lift (Algebra.ofId C B) (P'.lift P.x hx) (fun _ _ => Commute.all _ _)
  let ν : B →ₐ[C] C ⊗[A] P'.Ring := (P.lift (1 ⊗ₜ P'.X) hy).comp P.equivRing.toAlgHom
  have h1 : μ.comp ν = AlgHom.id C B := P.hom_ext (by simp [μ, ν])
  have h2 : ν.comp μ = AlgHom.id C _ := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · apply P'.hom_ext
      simp [μ, ν]
  let e := AlgEquiv.ofAlgHom μ ν h1 h2
  refine ⟨P'.Ring, inferInstance, inferInstance, (P'.lift P.x hx).toRingHom, inferInstance, ?_⟩
  exact (CommRingCat.isPushout_tensorProduct A C P'.Ring).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.toRingEquiv.toCommRingCatIso (by simp) (by simp) (by ext c; simp [e, μ]) (by ext p; simp [e, μ])

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleLiftAlongClosed.StandardEtalePushout
