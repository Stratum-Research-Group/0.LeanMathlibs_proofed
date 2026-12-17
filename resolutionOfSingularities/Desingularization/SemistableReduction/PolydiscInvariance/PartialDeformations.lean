import Desingularization.SemistableReduction.PolydiscInvariance.CoordinateTranslate
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] [DecidableEq σ]

def ExistsPartialDeformation (k : Type u) [Field k] [Algebra k K] (x : σ → K) (ε : σ → Bool) (α : σ → SeriesAlgHom k K Unit) (n : ℕ)
    (hn : n ≤ Fintype.card σ) : Prop :=
  ∃ τ : SeriesAlgHom k K (Fin n), IsDeformation τ ∧
    (∀ i, τ (x i) = if h : ((Fintype.equivFin σ i : Fin _) : ℕ) < n then translate (x i) (ε i) (X ⟨_, h⟩) else C (x i)) ∧
    (∀ (w : Desingularization.LogRegularModels.SeminormPoint k K) (ρ : σ → ℝ), (∀ l, 0 ≤ ρ l) → (∀ l, IsInvariantUnderPolydisc w (fun _ => ρ l) (α l)) →
      IsInvariantUnderPolydisc w (fun j : Fin n => ρ ((Fintype.equivFin σ).symm (Fin.castLE hn j))) τ) ∧
    (∀ (y : Subalgebra k K) (M : Set K) (v : K), v ∈ M → v ≠ 0 →
      (∀ l, PreservesCoeffs (rescaleSeries (fun _ => v) (α l)) (y : Set K) ∧ ∀ m ∈ M, MapsToUnitMultiple (y : Set K) (rescaleSeries (fun _ => v) (α l)) m) →
      PreservesCoeffs (rescaleSeries (fun _ => v) τ) (y : Set K) ∧ ∀ m ∈ M, MapsToUnitMultiple (y : Set K) (rescaleSeries (fun _ => v) τ) m)

theorem existsPartialDeformation_zero (hG : WeightedBoundProperties k) (x : σ → K) (ε : σ → Bool) (α : σ → SeriesAlgHom k K Unit) : ExistsPartialDeformation k x ε α 0 (Nat.zero_le _) := by
  refine ⟨constAlgHom k (Fin 0), fun f => by rw [constAlgHom_apply, constantCoeff_C], fun i => ?_, ?_, ?_⟩
  · rw [constAlgHom_apply, dif_neg (Nat.not_lt_zero _)]
  · intro w ρ hρ _ f hf
    rw [constAlgHom_apply]
    exact (hG.const (ρ := fun j : Fin 0 => ρ ((Fintype.equivFin σ).symm (Fin.castLE (Nat.zero_le _) j)))
      (fun j => hρ _)).1 f hf
  · intro y M v _ _ _
    refine ⟨fun f hf => ?_, fun m _ => ⟨1, hasCoeffsIn_one y, by simp, ?_⟩⟩
    · show HasCoeffsIn (y : Set K) (rescale (fun _ => v) (constAlgHom k (Fin 0) f))
      rw [constAlgHom_apply, rescale_C]; exact hasCoeffsIn_C y hf
    · show rescale (fun _ => v) (constAlgHom k (Fin 0) m) = C m * 1
      rw [constAlgHom_apply, rescale_C, mul_one]

theorem existsPartialDeformation_succ (hA : CoeffSpanProperties k) (hG : WeightedBoundProperties k) (x : σ → K) (ε : σ → Bool) (α : σ → SeriesAlgHom k K Unit)
    (hα : ∀ l, IsDeformation (α l) ∧ ∀ i, α l (x i) = if i = l then translate (x i) (ε i) (X ()) else C (x i))
    (n : ℕ) (hn : n + 1 ≤ Fintype.card σ) (ih : ExistsPartialDeformation k x ε α n (Nat.le_of_succ_le hn)) : ExistsPartialDeformation k x ε α (n + 1) hn := by
  obtain ⟨τ, hτm, hτx, hτF, hτS⟩ := ih
  have hnN : n < Fintype.card σ := hn
  set l := (Fintype.equivFin σ).symm ⟨n, hnN⟩ with hl
  have hel : Fintype.equivFin σ l = ⟨n, hnN⟩ := by simp [hl]
  obtain ⟨D, hD⟩ := hA.exists_powerSeriesHom_compose (α l) τ
  let τ' : SeriesAlgHom k K (Fin (n + 1)) := ((rename (unitSumFinEquiv n)).restrictScalars k).comp D
  have hτ' : ∀ f, τ' f = rename (unitSumFinEquiv n) (compExpand (α l) τ f) := fun f => by
    rw [← hD f]; rfl
  refine ⟨τ', fun f => ?_, fun i => ?_, ?_, ?_⟩
  · rw [hτ', constantCoeff_rename]; exact hA.dbl_move (hα l).1 hτm f
  · by_cases hil : i = l
    · subst hil
      have hτl : τ (x l) = C (x l) := by
        rw [hτx, dif_neg]; rw [hel]; exact lt_irrefl n
      rw [hτ', compExpand_eq_rename_inl_of_eq_C (α l) τ (x l) (x l) hτl, (hα l).2 l, if_pos rfl, rename_rename, rename_translate,
        rename_X, dif_pos (by rw [hel]; exact Nat.lt_succ_self n)]
      congr 2
      apply Fin.ext
      simp [unitSumFinEquiv, hel]
    · have hE : ∀ e, α l (coeff e (τ (x i))) = C (coeff e (τ (x i))) := by
        let E := AlgHom.equalizer (α l) (constAlgHom k Unit)
        have hxE : x i ∈ E := by
          rw [AlgHom.mem_equalizer, (hα l).2 i, if_neg hil, constAlgHom_apply]
        have hcoef : HasCoeffsIn (E : Set K) (τ (x i)) := by
          rw [hτx]; split_ifs
          · exact hasCoeffsIn_translate_X E hxE _ _
          · exact hasCoeffsIn_C E hxE
        intro e
        have := hcoef e
        rw [SetLike.mem_coe, AlgHom.mem_equalizer, constAlgHom_apply] at this
        exact this
      have hne : ((Fintype.equivFin σ i : Fin _) : ℕ) ≠ n := fun h => hil ((Equiv.eq_symm_apply _).2 (Fin.ext h))
      rw [hτ', compExpand_eq_rename_inr_of_coeff_invariant (α l) τ (x i) hE, rename_rename, hτx]
      by_cases h : ((Fintype.equivFin σ i : Fin _) : ℕ) < n
      · rw [dif_pos h, dif_pos (by omega), rename_translate, rename_X]
        congr 2
      · rw [dif_neg h, dif_neg (by omega), rename_C]
  · intro w ρ hρ hfix f hf
    show IsBoundedOnPolydisc w _ (τ' f) (w.v f)
    rw [hτ']
    apply isBoundedOnPolydisc_rename_equiv (unitSumFinEquiv n)
    have hρ' : (fun j : Fin (n + 1) => ρ ((Fintype.equivFin σ).symm (Fin.castLE hn j))) ∘ unitSumFinEquiv n =
        Sum.elim (fun _ : Unit => ρ l) (fun j : Fin n => ρ ((Fintype.equivFin σ).symm (Fin.castLE (Nat.le_of_succ_le hn) j))) := by
      funext s
      rcases s with ⟨⟩ | j
      · simp only [Function.comp_apply, Sum.elim_inl, hl]
        congr 2
      · simp only [Function.comp_apply, Sum.elim_inr]
        congr 2
    rw [hρ']
    exact hG.doubleSeries_of_preservesRadius (fun j => hρ _) (hfix l) (hτF w ρ hρ hfix f hf)
  · intro y M v hvM hv0 hαs
    have hK1 := (hαs l).1
    have hSv := (hαs l).2 v hvM
    obtain ⟨hK, hS⟩ := hτS y M v hvM hv0 hαs
    refine ⟨fun f hf => ?_, fun m hm => ?_⟩
    · show HasCoeffsIn (y : Set K) (rescale (fun _ => v) (τ' f))
      rw [hτ', rescale_rename_equiv, hasCoeffsIn_rename_equiv_iff]
      exact hasCoeffsIn_rescale_compExpand (α l) τ y hv0 hK1 hSv f (hK f hf)
    · obtain ⟨u, hu, hu1, huv⟩ := mapsToUnitMultiple_rescale_compExpand (α l) τ y hv0 hK1 hSv ((hαs l).2 m hm) (hS m hm)
      refine ⟨rename (unitSumFinEquiv n) u, (hasCoeffsIn_rename_equiv_iff _ _ _).2 hu, by rw [constantCoeff_rename, hu1], ?_⟩
      show rescale (fun _ => v) (τ' m) = C m * rename (unitSumFinEquiv n) u
      have huv' : rescale (fun _ => v) (compExpand (α l) τ m) = C m * u := huv
      rw [hτ', rescale_rename_equiv, huv', map_mul, rename_C]

theorem existsPartialDeformation_of_le_card (hA : CoeffSpanProperties k) (hG : WeightedBoundProperties k) (x : σ → K) (ε : σ → Bool) (α : σ → SeriesAlgHom k K Unit)
    (hα : ∀ l, IsDeformation (α l) ∧ ∀ i, α l (x i) = if i = l then translate (x i) (ε i) (X ()) else C (x i)) :
    ∀ n (hn : n ≤ Fintype.card σ), ExistsPartialDeformation k x ε α n hn := by
  intro n
  induction n with
  | zero => intro _; exact existsPartialDeformation_zero hG x ε α
  | succ n ih => intro hn; exact existsPartialDeformation_succ hA hG x ε α hα n hn (ih _)

end
end Desingularization.SemistableReduction.CubeTranslations.RegularChartLogCoordCorrespondence
