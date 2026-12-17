import Desingularization.SemistableReduction.DerivationLifting.DerivationAlong
import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

lemma sum_eq_sum_castLE {R : Type*} [AddCommMonoid R] {m n : ℕ} (h : m ≤ n) (f : Fin n → R)
    (hf : ∀ c : Fin n, m ≤ (c : ℕ) → f c = 0) : ∑ c, f c = ∑ a : Fin m, f (Fin.castLE h a) := by
  classical
  calc ∑ c, f c = ∑ c ∈ Finset.univ.map (Fin.castLEEmb h), f c := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hf c ?_).symm
        by_contra hlt
        exact hc (Finset.mem_map.2 ⟨⟨c, by omega⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
    _ = ∑ a : Fin m, f (Fin.castLE h a) := Finset.sum_map _ _ _

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma mem_baseField (Y : LevelData p η t (j + 1) hj .flat) (a : Fin (j + 1)) : t (Fin.castLE hj a) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, by simpa using a.2, rfl⟩

noncomputable def baseParameters (Y : LevelData p η t (j + 1) hj .flat) (a : Fin (j + 1)) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj a)), Y.T.B₀_le _ (mem_baseField Y a)⟩

noncomputable def partialDerivAlongBaseCoord (Y : LevelData p η t (j + 1) hj .flat) (l : Fin (j + 1)) (x : Y.T.K') : P :=
  coeff (Finsupp.single l 1) (Y.tay' x)

lemma isDerivationAlong_partialDerivAlongBaseCoord (Y : LevelData p η t (j + 1) hj .flat) (l : Fin (j + 1)) : IsDerivationAlong Y.T.K'.subtype (partialDerivAlongBaseCoord Y l) := by
  refine ⟨fun x y => by simp [partialDerivAlongBaseCoord], fun x y => ?_⟩
  rw [partialDerivAlongBaseCoord, map_mul, coeff_single_one_mul, Y.tay'_c, Y.tay'_c]; rfl

lemma partialDerivAlongBaseCoord_baseCoords (Y : LevelData p η t (j + 1) hj .flat) (l i : Fin (j + 1)) :
    partialDerivAlongBaseCoord Y l (Y.T.u i) = if i = l then 1 else 0 := by
  rw [partialDerivAlongBaseCoord, Y.tay'_u, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add,
    coeff_X]
  by_cases h : i = l
  · subst h; simp
  · rw [if_neg h, if_neg]; intro e; exact h (Finsupp.single_left_injective one_ne_zero e).symm

lemma coeff_tangent_eq_sum_partialDeriv (Y : LevelData p η t (j + 1) hj .flat) (a : Fin (j + 1)) (b : Fin n) :
    coeff (Finsupp.single b 1) (Y.T.Φ (t (Fin.castLE hj a))) =
      ∑ i, partialDerivAlongBaseCoord Y i (baseParameters Y a) * coeff (Finsupp.single (Sum.inl b) 1) (Y.T.st i) := by
  have h1 : ∀ m : Fin n, IsOrderAtLeast 1 (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) := fun m => isOrderAtLeast_one_X _
  have h2 : ∀ i, IsOrderAtLeast 1 (Y.T.st i) := fun i => isOrderAtLeast_one_iff.2 (by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self])
  have e1 := coeff_single_one_subst h1 (Y.T.Φ (t (Fin.castLE hj a))) (Sum.inl b)
  rw [← Y.T.taylor_map_eq_subst] at e1
  have e2 := Y.tay'_eq (baseParameters Y a)
  have e3 : Y.T.taylor ⟨η (t (Fin.castLE hj a)), Y.T.L_le _⟩ = Y.T.taylor ⟨(baseParameters Y a : P), Y.T.le₂ (baseParameters Y a).2⟩ := rfl
  rw [e3, e2, coeff_single_one_subst h2] at e1
  rw [Finset.sum_eq_single b] at e1
  · rw [coeff_X, if_pos rfl, mul_one] at e1
    rw [← e1]; rfl
  · intro c _ hc
    rw [coeff_X, if_neg, mul_zero]
    intro e; exact hc (Sum.inl_injective (Finsupp.single_left_injective one_ne_zero e)).symm
  · simp

theorem det_partialDerivAlongBaseCoord_ne_zero (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hsep : IsSeparatingTranscendenceBasis k t) (Y : LevelData p η t (j + 1) hj .flat) :
    (Matrix.of fun a l => partialDerivAlongBaseCoord Y l (baseParameters Y a)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨y, hy, hyD⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have het := ((hVC K P n η Y.T.Φ Y.T.vc).1 t hsep).et
  apply het
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun c => if h : (c : ℕ) < j + 1 then y ⟨c, h⟩ else 0, ?_, ?_⟩
  · intro e; apply hy; funext a
    have := congrFun e (Fin.castLE hj a)
    simp only [Pi.zero_apply, Fin.val_castLE, a.2, ↓reduceDIte, Fin.eta] at this
    exact this
  · funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [sum_eq_sum_castLE hj _ (fun c hc => by rw [dif_neg (by omega), zero_mul])]
    simp only [Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta, coeff_tangent_eq_sum_partialDeriv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hyD i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation

namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

noncomputable def derivMatrix (Y : LevelData p η t (j + 1) hj .flat) : Matrix (Fin (j + 1)) (Fin (j + 1)) Y.T.K' :=
  Matrix.of fun a i => derivExpansionCoeff p Y.T.u (Classical.choose (Y.T.opb.1 (baseParameters Y a))) i

lemma apply_baseParameters_eq_sum_derivMatrix (Y : LevelData p η t (j + 1) hj .flat) {Q : Type*} [CommRing Q] [CharP Q p]
    (σ : Y.T.K' →+* Q) (D : Y.T.K' → Q) (hD : IsDerivationAlong σ D) (a : Fin (j + 1)) :
    D (baseParameters Y a) = ∑ i, σ (derivMatrix Y a i) * D (Y.T.u i) :=
  hD.apply_eq_sum_derivExpansionCoeff p Y.T.u _ _ (Classical.choose_spec (Y.T.opb.1 (baseParameters Y a)))

theorem det_derivMatrix_ne_zero [CharP k p] (hVC : VirtualCoordinatesAreUniversalPolydiscFibers k p) (hsep : IsSeparatingTranscendenceBasis k t) (Y : LevelData p η t (j + 1) hj .flat) :
    (derivMatrix Y).det ≠ 0 := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  intro h0
  apply det_partialDerivAlongBaseCoord_ne_zero hVC hsep Y
  have e : (Matrix.of fun a l => partialDerivAlongBaseCoord Y l (baseParameters Y a)) = (derivMatrix Y).map Y.T.K'.subtype := by
    ext a l
    rw [Matrix.of_apply, apply_baseParameters_eq_sum_derivMatrix Y _ _ (isDerivationAlong_partialDerivAlongBaseCoord Y l) a]
    simp only [partialDerivAlongBaseCoord_baseCoords, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.map_apply]
  have := RingHom.map_det Y.T.K'.subtype (derivMatrix Y)
  rw [RingHom.mapMatrix_apply, h0, map_zero] at this
  rw [e, ← this]
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseCoordinateDerivation
