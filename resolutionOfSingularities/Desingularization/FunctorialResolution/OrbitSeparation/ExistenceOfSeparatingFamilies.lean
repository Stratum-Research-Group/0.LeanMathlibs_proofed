import Desingularization.FunctorialResolution.OrbitSeparation.ColumnSpans
import Desingularization.FunctorialResolution.OrbitSeparation.KernelBasisOfTensor
import Desingularization.FunctorialResolution.OrbitSeparation.WordGenerators
universe u

namespace Desingularization.FunctorialResolution.OrbitSeparation

open Desingularization.FunctorialResolution.GroupoidSmoothness Matrix

noncomputable section

private lemma wordAction_map_inv_eq_iff {r P d : ℕ} {D : Type*} [CommRing D] (g g' : GL (Fin r) D)
    (S S' : Submodule D (Fin (wordIndexCount r P d) → D)) :
    S.map (wordAction (P := P) (d := d) ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).mulVecLin =
        S'.map (wordAction (P := P) (d := d) ((g'⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).mulVecLin ↔
      S.map (wordAction (P := P) (d := d) ((g' * g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).mulVecLin = S' := by
  have hsplit : S.map (wordAction (P := P) (d := d) ((g' * g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).mulVecLin =
      (S.map (wordAction (P := P) (d := d) ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)).mulVecLin).map
        (wordAction (P := P) (d := d) (g' : Matrix (Fin r) (Fin r) D)).mulVecLin := by
    rw [Units.val_mul, wordAction_mul, submodule_map_mulVecLin_mul]
  have hright : (wordAction (P := P) (d := d) (g' : Matrix (Fin r) (Fin r) D)) *
      wordAction ((g'⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) = 1 :=
    wordAction_mul_wordAction_inv g'
  have hleft : (wordAction (P := P) (d := d) ((g'⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)) *
      wordAction (g' : Matrix (Fin r) (Fin r) D) = 1 := by
    simpa only [inv_inv] using wordAction_mul_wordAction_inv (P := P) (d := d) g'⁻¹
  constructor
  · intro h
    rw [hsplit, h, ← submodule_map_mulVecLin_mul, hright, submodule_map_mulVecLin_one]
  · intro h
    rw [← h, hsplit, ← submodule_map_mulVecLin_mul, hleft, submodule_map_mulVecLin_one]

theorem exists_orbit_separating_family : ExistsOrbitSeparatingFamily.{u} := by
  intro k R _ _ _ _ _ _ _ r e e' I f₀ hf hs ht hg hc hst
  obtain ⟨P, d, q, ρs, C, hgen⟩ := exists_word_generators (k := k) I
  letI : Algebra R (SeparablePartAway k R r I f₀) := (sourceAway k R r I f₀).toAlgebra
  haveI : Algebra.Smooth R (SeparablePartAway k R r I f₀) := hs
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  haveI : Algebra.FinitePresentation R (SeparablePartAway k R r I f₀) := Algebra.Smooth.finitePresentation
  haveI : Algebra.FiniteType R (SeparablePartAway k R r I f₀) := Algebra.FiniteType.of_finitePresentation
  obtain ⟨a₁, dl, Kb, Lb, ha₁, hLK, hflat⟩ :=
    exists_kernel_basis_of_tensor (R := R) (B := SeparablePartAway k R r I f₀)
      (fun i : Fin (wordIndexCount r P d) => toLocalizedQuotient I f₀ (wordFunction (k := k) ρs i))
  have hkk : ∀ (D : Type u) [CommRing D] (σ : R →+* D), IsUnit (σ a₁) → IsUnit (σ f₀) → ∀ c,
      c ∈ LinearMap.range (Kb.map σ).mulVecLin ↔ IsKernelPoint I f₀ ρs σ c := by
    intro D _ σ h1 h2 c
    exact mem_range_iff_isKernelPoint I f₀ ρs (toLocalizedQuotient I f₀) (fun _ => rfl)
      (isPoint_toLocalizedQuotient I f₀) (isUnit_toLocalizedQuotient_target I f₀)
      (fun D' _ y hy hs' ht' => ⟨factorLocalizedQuotient I f₀ y hy hs' ht',
        factorLocalizedQuotient_toLocalizedQuotient I f₀ y hy hs' ht'⟩)
      Kb a₁ hflat σ h1 h2 c
  refine ⟨f₀ * a₁, wordIndexCount r P d, dl, d, wordRepresentation e' k P d, polynomialKernel Kb,
    mul_ne_zero hf ha₁, dvd_mul_right _ _, isDiagonalPreservingRepresentation_wordRepresentation e', ?_, ?_, ?_, ?_⟩
  · intro D _ _ σ g ha
    obtain ⟨-, h1⟩ := IsUnit.mul_iff.mp (by simpa only [map_mul] using ha)
    have hLKσ : Lb.map σ * Kb.map σ = σ a₁ • (1 : Matrix (Fin dl) (Fin dl) D) := by
      have h := congrArg (fun M => M.map σ.toRingHom) hLK
      simpa [Matrix.map_mul, Matrix.smul_one_eq_diagonal, Matrix.diagonal_map] using h
    refine ⟨((h1.unit⁻¹ : Dˣ) : D) • (Lb.map σ * wordAction (P := P) (d := d) (g : Matrix (Fin r) (Fin r) D)), ?_⟩
    rw [evaluateTwisted_polynomialKernel, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (wordAction _),
      wordAction_mul_wordAction_inv, Matrix.one_mul, hLKσ, smul_smul, h1.val_inv_mul, one_smul]
  · intro D _ _ σ σ' g g' ha ha'
    obtain ⟨h2, h1⟩ := IsUnit.mul_iff.mp (by simpa only [map_mul] using ha)
    obtain ⟨h2', h1'⟩ := IsUnit.mul_iff.mp (by simpa only [map_mul] using ha')
    rw [evaluateTwisted_polynomialKernel, evaluateTwisted_polynomialKernel, columnSpan_mul, columnSpan_mul,
      wordAction_map_inv_eq_iff]
    constructor
    · intro hm
      exact exists_arrow_of_wordAction_range_eq I f₀ ρs hg C hgen Kb a₁ hkk σ σ' h1 h2 h1' h2' (g' * g⁻¹) hm
    · rintro ⟨x, hx, hxs, hxt, hxm⟩
      exact wordAction_range_eq_of_arrow I f₀ ρs hg Kb a₁ hkk σ.toRingHom σ'.toRingHom h1 h2 h1' h2' (g' * g⁻¹)
        x.toRingHom hx hxs hxt hxm
  · intro D _ _ σ g g₀ _
    rw [evaluateTwisted_polynomialKernel, evaluateTwisted_polynomialKernel,
      evaluateRepresentation_wordRepresentation, weightedWordAction_eq, inv_one, Units.val_one, weightAction_one,
      Matrix.mul_one, _root_.mul_inv_rev, inv_inv, columnSpan_mul, columnSpan_mul, Units.val_mul, wordAction_mul,
      submodule_map_mulVecLin_mul]
  · intro D _ _ σ g g' u ha hg'
    obtain ⟨h2, h1⟩ := IsUnit.mul_iff.mp (by simpa only [map_mul] using ha)
    have hprod : (g' : Matrix (Fin r) (Fin r) D) *
        (((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) * diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i) = 1 := by
      rw [hg', Matrix.mul_assoc, ← Matrix.mul_assoc (g : Matrix (Fin r) (Fin r) D), ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [← mul_pow, Units.mul_inv, one_pow]
    have hinv : ((g'⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) =
        ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) * diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i := by
      calc ((g'⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D)
          = ((g'⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) * ((g' : Matrix (Fin r) (Fin r) D) *
              (((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) * diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i)) := by
            rw [hprod, Matrix.mul_one]
        _ = ((g⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) * diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have hw : (columnSpan (Kb.map σ)).map
          (wordAction (P := P) (d := d) (diagonal fun i => ((u⁻¹ : Dˣ) : D) ^ e' i)).mulVecLin =
        (columnSpan (Kb.map σ)).map (weightAction (P := P) (d := d) e' ((u⁻¹ : Dˣ) : D)).mulVecLin :=
      wordAction_diagonal_range_eq_weightAction_range I f₀ ρs e' hst Kb a₁ hkk σ.toRingHom h1 h2 u
    rw [evaluateTwisted_polynomialKernel, evaluateTwisted_polynomialKernel,
      evaluateRepresentation_wordRepresentation, weightedWordAction_eq, Units.val_one, wordAction_one,
      Matrix.one_mul, hinv, wordAction_mul, Matrix.mul_assoc, columnSpan_mul, columnSpan_mul, columnSpan_mul, hw,
      ← submodule_map_mulVecLin_mul, ← submodule_map_mulVecLin_mul, wordAction_weightAction_comm]

end

end Desingularization.FunctorialResolution.OrbitSeparation
