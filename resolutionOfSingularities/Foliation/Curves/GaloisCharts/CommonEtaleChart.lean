import Mathlib
import Foliation.Curves.GaloisCharts.CommonEtaleChartOneSide

namespace Foliation.Curves.GaloisCharts
open Polynomial

universe u

theorem isSplittingField_galoisChart {K Li : Type u} [Field K] [Field Li] [Algebra K Li] {m : ℕ} (hm : 0 < m) (G : K)
    (g ζ : Li) (hζ : IsPrimitiveRoot ζ m) (hg : g ^ m = algebraMap K Li G)
    (hadj : IntermediateField.adjoin K ({g, ζ} : Set Li) = ⊤) [FiniteDimensional K Li] :
    IsSplittingField K Li ((X ^ m - C G) * (X ^ m - C 1)) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hQ0 : (X ^ m - C G) * (X ^ m - C 1 : K[X]) ≠ 0 :=
    ((monic_X_pow_sub_C G hm0).mul (monic_X_pow_sub_C 1 hm0)).ne_zero
  refine ⟨?_, ?_⟩
  · simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact (X_pow_sub_C_splits_of_isPrimitiveRoot hζ hg).mul
      (X_pow_sub_C_splits_of_isPrimitiveRoot hζ (by rw [one_pow, _root_.map_one]))
  · have hgr : g ∈ ((X ^ m - C G) * (X ^ m - C 1)).rootSet Li := by
      rw [mem_rootSet]; exact ⟨hQ0, by simp [hg]⟩
    have hζr : ζ ∈ ((X ^ m - C G) * (X ^ m - C 1)).rootSet Li := by
      rw [mem_rootSet]; exact ⟨hQ0, by simp [hζ.pow_eq_one]⟩
    have h1 : Algebra.adjoin K ({g, ζ} : Set Li) = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic, hadj]
      · rfl
      · exact fun x _ => Algebra.IsAlgebraic.isAlgebraic x
    rw [eq_top_iff, ← h1]
    apply Algebra.adjoin_mono
    rintro x (rfl | rfl)
    · exact hgr
    · exact hζr

theorem existsCommonEtaleChart_of_splittingField : ExistsCommonEtaleChart.{u} := by
  intro k K L₁ L₂ _ _ _ _ _ _ _ _ _ _ _ _ m A₁ A₂ A₀ G₁ G₂ f₁ f₂ hA₁fg hA₁fr hA₁ic hA₂fg hA₂fr hA₂ic
    hf₁ hf₁0 hf₂ hf₂0 hA₁₀ hA₂₀ hG₁0 hG₂0 hu hu' g₁ ζ₁ hch₁ g₂ ζ₂ hch₂
  obtain ⟨hfd₁, hgal₁, hm, hg₁, hζ₁, hadj₁, -⟩ := id hch₁
  obtain ⟨hfd₂, hgal₂, -, hg₂, hζ₂, hadj₂, -⟩ := id hch₂
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hm0 : m ≠ 0 := hm.ne'
  let P : K[X] := (X ^ m - C G₁) * (X ^ m - C G₂) * (X ^ m - C 1)
  have hP0 : P ≠ 0 :=
    (((monic_X_pow_sub_C G₁ hm0).mul (monic_X_pow_sub_C G₂ hm0)).mul (monic_X_pow_sub_C 1 hm0)).ne_zero
  haveI : IsGalois K P.SplittingField := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  have hsplit : ∀ Q : K[X], Q ∣ P → (Q.map (algebraMap K P.SplittingField)).Splits := fun Q hQ =>
    (SplittingField.splits P).of_dvd (Polynomial.map_ne_zero hP0) (Polynomial.map_dvd _ hQ)
  haveI := isSplittingField_galoisChart hm G₁ g₁ ζ₁ hζ₁ hg₁ hadj₁
  haveI := isSplittingField_galoisChart hm G₂ g₂ ζ₂ hζ₂ hg₂ hadj₂
  let ψ₁ : L₁ →ₐ[K] P.SplittingField := IsSplittingField.lift L₁ ((X ^ m - C G₁) * (X ^ m - C 1))
    (hsplit _ ⟨X ^ m - C G₂, by simp only [P]; ring⟩)
  let ψ₂ : L₂ →ₐ[K] P.SplittingField := IsSplittingField.lift L₂ ((X ^ m - C G₂) * (X ^ m - C 1))
    (hsplit _ ⟨X ^ m - C G₁, by simp only [P]; ring⟩)
  letI a1 : Algebra L₁ P.SplittingField := ψ₁.toRingHom.toAlgebra
  letI a2 : Algebra L₂ P.SplittingField := ψ₂.toRingHom.toAlgebra
  have t1K : IsScalarTower K L₁ P.SplittingField := IsScalarTower.of_algebraMap_eq fun x => (ψ₁.commutes x).symm
  have t2K : IsScalarTower K L₂ P.SplittingField := IsScalarTower.of_algebraMap_eq fun x => (ψ₂.commutes x).symm
  have t1k : IsScalarTower k L₁ P.SplittingField := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k K P.SplittingField, IsScalarTower.algebraMap_apply k K L₁]
    exact (ψ₁.commutes _).symm
  have t2k : IsScalarTower k L₂ P.SplittingField := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k K P.SplittingField, IsScalarTower.algebraMap_apply k K L₂]
    exact (ψ₂.commutes _).symm
  have hroots : ∀ r ∈ P.rootSet P.SplittingField, r ^ m = algebraMap K P.SplittingField G₁ ∨
      r ^ m = algebraMap K P.SplittingField G₂ ∨ r ^ m = 1 := by
    intro r hr
    rw [mem_rootSet] at hr
    have h := hr.2
    simp only [P, _root_.map_mul, _root_.map_sub, _root_.map_pow, aeval_X, aeval_C, _root_.map_one] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  have hgen₁ : Algebra.adjoin K {r : P.SplittingField | r ^ m = algebraMap K P.SplittingField G₁ ∨
      r ^ m = algebraMap K P.SplittingField G₂ ∨ r ^ m = 1} = ⊤ :=
    eq_top_iff.2 ((SplittingField.adjoin_rootSet P).symm.le.trans (Algebra.adjoin_mono hroots))
  have hgen₂ : Algebra.adjoin K {r : P.SplittingField | r ^ m = algebraMap K P.SplittingField G₂ ∨
      r ^ m = algebraMap K P.SplittingField G₁ ∨ r ^ m = 1} = ⊤ :=
    eq_top_iff.2 ((SplittingField.adjoin_rootSet P).symm.le.trans (Algebra.adjoin_mono fun r hr => by
      rcases hroots r hr with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)))
  have hg₂' : (algebraMap L₂ P.SplittingField g₂) ^ m = algebraMap K P.SplittingField G₂ := by
    rw [← _root_.map_pow, hg₂]; exact ψ₂.commutes G₂
  have hg₁' : (algebraMap L₁ P.SplittingField g₁) ^ m = algebraMap K P.SplittingField G₁ := by
    rw [← _root_.map_pow, hg₁]; exact ψ₁.commutes G₁
  have s1 := exists_etale_awaySubalgebra_integralClosureIn_of_unit_ratio (L'' := P.SplittingField) m A₁ A₀ G₁ G₂ f₁ hA₁fg hA₁fr hA₁ic hf₁ hf₁0 hA₁₀ hG₁0 hG₂0 hu hu'
    g₁ ζ₁ hch₁ _ hg₂' hgen₁
  have s2 := exists_etale_awaySubalgebra_integralClosureIn_of_unit_ratio (L'' := P.SplittingField) m A₂ A₀ G₂ G₁ f₂ hA₂fg hA₂fr hA₂ic hf₂ hf₂0 hA₂₀ hG₂0 hG₁0 hu' hu
    g₂ ζ₂ hch₂ _ hg₁' hgen₂
  exact ⟨P.SplittingField, inferInstance, inferInstance, inferInstance, inferInstance, a1, t1k, t1K, a2, t2k, t2K,
    inferInstance, inferInstance, s1, s2⟩

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

universe u

theorem existsCommonEtaleChart : ExistsCommonEtaleChart.{u} := existsCommonEtaleChart_of_splittingField

end Foliation.Curves.GaloisCharts
