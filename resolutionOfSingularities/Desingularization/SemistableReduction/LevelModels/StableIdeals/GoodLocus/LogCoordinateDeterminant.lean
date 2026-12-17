import Desingularization.SemistableReduction.LevelModels.StableIdeals.UnitMinorOfLogSubmersive
import Desingularization.SemistableReduction.SeriesFamilies.LogSubmersiveJacobian
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution
universe u
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]

theorem exists_isUnitIn_det_coeff_logCoord (hA : CoeffSpanProperties kk) (hB : DeformationExtensionProperties kk) (hK : CoeffPreservationProperties kk) (hSep : LogCoordSeparatingTranscendenceBasis kk) (hTP : ExistsUniqueTaylorMapAtPoint kk) (hMonoidMonomialsAreMonomial : MonoidMonomialsAreMonomial kk)
    {ι : Type} [Fintype ι] [DecidableEq ι] (π : Desingularization.LogRegularModels.IdealSheaf kk K) (ϖ : K) (R : Subalgebra kk K) (s : PowerSeriesMap K) (τ : SeriesAlgHom kk K s.σ) (x : ι → K)
    (ε : ι → Bool) (a : ι → s.σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0) (hs : ∀ f, τ f = s.τ f) (hm : IsDeformation τ)
    (hk : PreservesCoeffs τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π R)) (τ f)) (hfix : τ ϖ = C ϖ) (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (j₀ : Fin c.r)
    (hj : (c.e j₀ : K) = ϖ) (hcard : Fintype.card ι + 1 = c.r + c.c + c.d)
    (hx : ∀ i, if ε i then ∃ m ∈ Desingularization.LogRegularModels.monomials π R, ∃ m' ∈ Desingularization.LogRegularModels.monomials π R, x i = m / m' else x i ∈ R)
    (hdet : Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i))))) :
    ∃ a' : ({i : Fin c.r // i ≠ j₀} ⊕ Fin c.c ⊕ Fin c.d) → s.σ,
      Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a' l) 1)
        (Sum.elim (fun i : {i : Fin c.r // i ≠ j₀} => C ((c.e i.1 : K)⁻¹) * s.τ (c.e i.1))
          (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i))) := by
  classical
  obtain ⟨τ₀, hm₀, hT, -⟩ := (hTP K π R hPt c).1 1
  have hk₀ := preservesCoeffs_of_isLogTranslation hTP hPt c τ₀ hm₀ hT
  have hπ₀ := hasCoeffsIn_radical_of_isLogTranslation hA hK hMonoidMonomialsAreMonomial hTP hPt hπR c τ₀ hm₀ hT
  have hg := apply_eq_subst_substitutionOfHom hA hB hK hMonoidMonomialsAreMonomial hSep c τ₀ hm₀ hT τ hPt hπR hne hm hk hπ
  have hn := hasZeroConstantCoeffIn_substitutionOfHom hA hK hMonoidMonomialsAreMonomial c τ hPt hπR hne hm hk hπ
  have hrow := fun i l => coeff_single_eq_coeff_substitutionOfHom c s τ hs i l
  set g := substitutionOfHom c τ
  let emb : ({i : Fin c.r // i ≠ j₀} ⊕ Fin c.c ⊕ Fin c.d) → (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) := Sum.map Subtype.val id
  let ψ : ι → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K := fun i => if ε i then C (x i)⁻¹ * τ₀ (x i) else τ₀ (x i)
  let J : Matrix ι ({i : Fin c.r // i ≠ j₀} ⊕ Fin c.c ⊕ Fin c.d) K := Matrix.of fun i j => coeff (Finsupp.single (emb j) 1) (ψ i)
  let G : Matrix ({i : Fin c.r // i ≠ j₀} ⊕ Fin c.c ⊕ Fin c.d) ι K := Matrix.of fun j l => coeff (Finsupp.single (a l) 1) (g (emb j))
  have hϖ0 : ϖ ≠ 0 := by rw [← hj]; exact (c.e j₀).ne_zero
  have hzero : ∀ l, coeff (Finsupp.single l 1) (g (Sum.inl j₀)) = 0 := by
    intro l
    rw [← hrow]
    show coeff (Finsupp.single l 1) (C ((c.e j₀ : K)⁻¹) * s.τ (c.e j₀)) = 0
    rw [hj, ← hs, hfix, ← map_mul, inv_mul_cancel₀ hϖ0, coeff_C, if_neg]
    intro h
    have := congrArg (fun e => e l) h
    simp at this
  have hfull : ∀ i l, coeff (Finsupp.single (a l) 1) (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i)) =
      ∑ j, coeff (Finsupp.single j 1) (ψ i) * coeff (Finsupp.single (a l) 1) (g j) := by
    intro i l
    simp only [ψ]
    have hl := (hA.subst_lin (τ₀ (x i)) (a l) (fun j => (hn j).2)).2
    split_ifs
    · rw [coeff_C_mul, hg, hl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_C_mul, mul_assoc]
    · rw [hg, hl]
  have hM : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i))) = J * G := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, hfull, sum_sumType_eq_inl_add_sum_ne j₀, hzero, mul_zero, zero_add]
    rfl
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
  have hG : ∀ j l, G j l ∈ R := fun j l => (hn _).1 _
  have hcard' : Fintype.card ({i : Fin c.r // i ≠ j₀} ⊕ Fin c.c ⊕ Fin c.d) = Fintype.card ι := by
    have h2 : Fintype.card {i : Fin c.r // i ≠ j₀} = c.r - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hcr : 0 < c.r := lt_of_le_of_lt (Nat.zero_le _) j₀.2
    rw [Fintype.card_sum, Fintype.card_sum, h2, Fintype.card_fin, Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hcard'
  have hJG : J * G = J.submatrix id e.symm * G.submatrix e.symm id := by
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  rw [hM, hJG, Matrix.det_mul] at hdet
  have hdG := Desingularization.SemistableReduction.BallFamilies.LogSubmersiveTaylorSubstitution.isUnit_of_mul_isUnit_right (det_mem R _ fun i j => hJ _ _) (det_mem R _ fun i j => hG _ _) hdet
  refine ⟨fun j => a (e j), ?_⟩
  have hN : (Matrix.of fun i l => coeff (Finsupp.single (a (e l)) 1)
      (Sum.elim (fun i : {i : Fin c.r // i ≠ j₀} => C ((c.e i.1 : K)⁻¹) * s.τ (c.e i.1))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)) = (G.submatrix e.symm id).submatrix e e := by
    ext i l
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id, Equiv.symm_apply_apply, G]
    rw [← hrow]
    rcases i with i | i | i <;> rfl
  rw [hN, Matrix.det_submatrix_equiv_self]
  exact hdG

end Desingularization.SemistableReduction.LevelSubrings
