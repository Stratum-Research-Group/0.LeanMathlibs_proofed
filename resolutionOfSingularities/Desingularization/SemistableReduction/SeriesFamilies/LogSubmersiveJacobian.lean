import Desingularization.SemistableReduction.SeriesFamilies.SeriesSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem det_mem {n : Type} [Fintype n] [DecidableEq n] (R : Subalgebra k K) (A : Matrix n n K)
    (h : ∀ i j, A i j ∈ R) : A.det ∈ R := by
  rw [Matrix.det_apply]
  refine R.sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (R.prod_mem fun i _ => h _ _) _

theorem isUnit_of_mul_isUnit_right {R : Subalgebra k K} {x y : K} (hx : x ∈ R) (hy : y ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (x * y)) : Desingularization.LogRegularModels.IsUnitIn R y := by
  obtain ⟨-, h0, hinv⟩ := h
  have hx0 : x ≠ 0 := fun e => h0 (by rw [e, zero_mul])
  have hy0 : y ≠ 0 := fun e => h0 (by rw [e, mul_zero])
  refine ⟨hy, hy0, ?_⟩
  have hyinv : y⁻¹ = x * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
  rw [hyinv]
  exact R.mul_mem hx hinv

theorem exists_div_eq_mul_normalizedUnit (hA : CoeffSpanProperties k) {σ : Type} {τ : SeriesAlgHom k K σ} {R : Subalgebra k K} {m m' : K} (hm2 : m ≠ 0) (hm2' : m' ≠ 0)
    (h : MapsToUnitMultiple (R : Set K) τ m) (h' : MapsToUnitMultiple (R : Set K) τ m') :
    ∃ U ∈ normalizedUnitsWithCoeffsIn (σ := σ) R, τ (m / m') = C (m / m') * (U : MvPowerSeries σ K) := by
  have hu := mem_unitsWithNormalizedImage_of_mapsToUnitMultiple (x := Units.mk0 m hm2) hA h
  have hu' := mem_unitsWithNormalizedImage_of_mapsToUnitMultiple (x := Units.mk0 m' hm2') hA h'
  obtain ⟨U, hU, hx⟩ := (unitsWithNormalizedImage τ R).div_mem hu hu'
  refine ⟨U, hU, ?_⟩
  have hv : ((Units.mk0 m hm2 / Units.mk0 m' hm2' : Kˣ) : K) = m / m' := by
    rw [Units.val_div_eq_div_val]; rfl
  rw [hv] at hx
  exact hx

end

variable (k : Type u) [Field k]

theorem logSubmersiveOfIsUnitLogJacobian_of_coeffSpanProperties (hA : CoeffSpanProperties k) (hB : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hSep : LogCoordSeparatingTranscendenceBasis k) (hTP : ExistsUniqueTaylorMapAtPoint k) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial k) :
    LogSubmersiveOfIsUnitLogJacobian k := by
  intro K _ _ ι _ _ π R s τ x ε a hPt hGood hπR hne hs hm hk hπ htr hx hdet
  obtain ⟨c⟩ := hGood
  obtain ⟨τ₀, hm₀, hT, -⟩ := (hTP K π R hPt c).1 1
  have hk₀ := preservesCoeffs_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  have hπ₀ := hasCoeffsIn_radical_of_isLogTranslation hA hK hMonoidMonomialsAreMonomial hTP hPt hπR c τ₀ hm₀ hT
  have hg := apply_eq_subst_substitutionOfHom hA hB hK hMonoidMonomialsAreMonomial hSep c τ₀ hm₀ hT τ hPt hπR hne hm hk hπ
  have hn := hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial c τ hPt hπR hne hm hk hπ
  set g := substitutionOfHom c τ
  let ψ : ι → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K := fun i => if ε i then C (x i)⁻¹ * τ₀ (x i) else τ₀ (x i)
  let J : Matrix ι (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K := Matrix.of fun i j => coeff (Finsupp.single j 1) (ψ i)
  let G : Matrix (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) ι K := Matrix.of fun j l => coeff (Finsupp.single (a l) 1) (g j)
  have hM : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i))) = J * G := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, J, G, ψ]
    have hl := (hA.subst_lin (τ₀ (x i)) (a l) (fun j => (hn j).2)).2
    split_ifs
    · rw [coeff_C_mul, hg, hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_C_mul, mul_assoc]
    · rw [hg, hl]
  have hJ : ∀ i j, J i j ∈ R := by
    intro i j
    simp only [J, Matrix.of_apply, ψ]
    have hxi := hx i
    split_ifs with he
    · rw [if_pos he] at hxi
      obtain ⟨m, ⟨hm1, hm2, hm3⟩, m', ⟨hm1', hm2', hm3'⟩, hxe⟩ := hxi
      obtain ⟨U, ⟨hU1, -, -⟩, hU⟩ := exists_div_eq_mul_normalizedUnit hA hm2 hm2' (hK.kmono τ₀ hm₀ hPt hk₀ hπR hne hπ₀ hm1 hm2 hm3)
        (hK.kmono τ₀ hm₀ hPt hk₀ hπR hne hπ₀ hm1' hm2' hm3')
      rw [← hxe] at hU
      have hx0 : x i ≠ 0 := by rw [hxe]; exact div_ne_zero hm2 hm2'
      rw [hU, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hx0, map_one, one_mul]
      exact hU1 _
    · rw [if_neg he] at hxi
      exact hk₀ _ hxi _
  have hG : ∀ j l, G j l ∈ R := fun j l => (hn j).1 _
  have hcard : Fintype.card (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) = Fintype.card ι := by
    have h1 : ((Fintype.card ι : ℕ) : Cardinal) = ((c.r + c.c + c.d : ℕ) : Cardinal) := htr.symm.trans c.dim
    have h2 := Nat.cast_injective h1
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hcard
  have hJG : J * G = J.submatrix id e.symm * G.submatrix e.symm id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [hM, hJG, Matrix.det_mul] at hdet
  have hdG := isUnit_of_mul_isUnit_right (det_mem R _ fun i j => hJ _ _) (det_mem R _ fun i j => hG _ _) hdet
  refine ⟨c, fun j => a (e j), ?_⟩
  have hN : (Matrix.of fun i l => coeff (Finsupp.single (a (e l)) 1) (Sum.elim (fun i => C ((c.e i : K)⁻¹) * s.τ (c.e i))
      (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)) = (G.submatrix e.symm id).submatrix e e := by
    ext i l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.symm_apply_apply, G]
    exact coeff_single_eq_coeff_substitutionOfHom c s τ hs i _
  rw [hN, Matrix.det_submatrix_equiv_self]
  exact hdG

end Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
