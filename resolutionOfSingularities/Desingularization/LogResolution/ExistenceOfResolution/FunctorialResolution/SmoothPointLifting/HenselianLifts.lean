import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.HenselianSections
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Unramified.LocalStructure
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.HenselianLifts
open Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_lift_of_isStandardEtale {R C L : Type u} [CommRing R] [CommRing C] [CommRing L] [IsLocalRing L] [Algebra R C]
    [Algebra.IsStandardEtale R C]
    (hroot : ∀ f : L[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    (ρ : R →+* L) (χ : C →+* IsLocalRing.ResidueField L)
    (hχ : χ.comp (algebraMap R C) = (IsLocalRing.residue L).comp ρ) :
    ∃ σ : C →+* L, σ.comp (algebraMap R C) = ρ ∧ (IsLocalRing.residue L).comp σ = χ := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (IsLocalRing.ResidueField L) := ((IsLocalRing.residue L).comp ρ).toAlgebra
  let P : StandardEtalePresentation R C := Algebra.IsStandardEtale.nonempty_standardEtalePresentation.some
  have hx := P.hasMap
  obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective (χ P.x)
  have hres : ∀ (G : R[X]) (s : L), IsLocalRing.residue L ((G.map ρ).eval s) =
      G.eval₂ (χ.comp (algebraMap R C)) (IsLocalRing.residue L s) := by
    intro G s
    rw [hχ, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_map]
  have hresx : ∀ (G : R[X]), G.eval₂ (χ.comp (algebraMap R C)) (χ P.x) = χ (aeval P.x G) := by
    intro G
    rw [aeval_def, Polynomial.hom_eval₂]
  have hFt : aeval t (P.f.map ρ) ∈ IsLocalRing.maximalIdeal L := by
    rw [← IsLocalRing.residue_eq_zero_iff, Polynomial.coe_aeval_eq_eval, hres, ht, hresx, hx.1, map_zero]
  obtain ⟨r, hr, htr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_root_sub_algebraMap_mem hroot (IsLocalRing.maximalIdeal L) t _ (P.f.map ρ)
    (P.monic_f.map ρ) rfl hFt
  have htr' : IsLocalRing.residue L t = IsLocalRing.residue L r := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]; simpa using htr
  have hg : IsUnit ((P.g.map ρ).eval r) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, hres, ← htr', ht, hresx]
    exact (hx.2.map χ).ne_zero
  have hmap : P.P.HasMap r := ⟨by rw [aeval_def, ← Polynomial.eval_map]; exact hr,
    by rw [aeval_def, ← Polynomial.eval_map]; exact hg⟩
  let σ₀ : C →ₐ[R] L := (P.P.lift r hmap).comp P.equivRing.toAlgHom
  have hσx : σ₀ P.x = r := by
    show P.P.lift r hmap (P.equivRing P.x) = r
    rw [StandardEtalePresentation.equivRing_x]
    exact P.P.lift_X r hmap
  refine ⟨σ₀.toRingHom, σ₀.comp_algebraMap, ?_⟩
  let f₁ : C →ₐ[R] IsLocalRing.ResidueField L :=
    { (IsLocalRing.residue L).comp σ₀.toRingHom with
      commutes' := fun c => by
        show IsLocalRing.residue L (σ₀ (algebraMap R C c)) = _
        rw [σ₀.commutes]; rfl }
  let f₂ : C →ₐ[R] IsLocalRing.ResidueField L :=
    { χ with commutes' := fun c => RingHom.congr_fun hχ c }
  have h12 : f₁ = f₂ := P.hom_ext (by
    show IsLocalRing.residue L (σ₀ P.x) = χ P.x
    rw [hσx, ← htr', ht])
  ext c
  exact AlgHom.congr_fun h12 c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_lift_of_smooth {A B L : Type u} [CommRing A] [CommRing B] [CommRing L] [IsLocalRing L] [Algebra A B]
    [Algebra.Smooth A B]
    (hroot : ∀ f : L[X], f.Monic → 0 < f.natDegree → ∃ x, f.eval x = 0)
    (φ₀ : A →+* L) (χ : B →+* IsLocalRing.ResidueField L)
    (hχ : χ.comp (algebraMap A B) = (IsLocalRing.residue L).comp φ₀) :
    ∃ φ₁ : B →+* L, φ₁.comp (algebraMap A B) = φ₀ ∧ (IsLocalRing.residue L).comp φ₁ = χ := by
  have : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime χ
  have : Algebra.IsSmoothAt A (RingHom.ker χ) := inferInstance
  obtain ⟨f, hf, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker χ)
  have hfu : IsUnit (χ f) := (Ne.isUnit (fun h => hf (RingHom.mem_ker.2 h)))
  let χf : Localization.Away f →+* IsLocalRing.ResidueField L := IsLocalization.Away.lift f hfu
  have hχf : ∀ b, χf (algebraMap B (Localization.Away f) b) = χ b := fun b => IsLocalization.Away.lift_eq f hfu b
  let a : Fin n → L := fun i =>
    Function.surjInv IsLocalRing.residue_surjective (χf (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.X i)))
  let ρ : MvPolynomial (Fin n) A →+* L := MvPolynomial.eval₂Hom φ₀ a
  have hA : ∀ c : A, algebraMap (MvPolynomial (Fin n) A) (Localization.Away f) (MvPolynomial.C c) =
      algebraMap B (Localization.Away f) (algebraMap A B c) := by
    intro c
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B]
  have hρ : χf.comp (algebraMap (MvPolynomial (Fin n) A) (Localization.Away f)) = (IsLocalRing.residue L).comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, hA, hχf, ρ, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun hχ c
    · intro i
      simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', a]
      exact (Function.surjInv_eq IsLocalRing.residue_surjective _).symm
  obtain ⟨σ, hσ1, hσ2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.exists_lift_of_isStandardEtale hroot ρ χf hρ
  refine ⟨σ.comp (algebraMap B (Localization.Away f)), ?_, ?_⟩
  · ext c
    simp only [RingHom.comp_apply]
    rw [← hA, ← RingHom.comp_apply σ, hσ1]
    simp [ρ]
  · ext b
    simp only [RingHom.comp_apply]
    rw [← RingHom.comp_apply (IsLocalRing.residue L), hσ2, hχf]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothPointLifting.HenselianLifts
