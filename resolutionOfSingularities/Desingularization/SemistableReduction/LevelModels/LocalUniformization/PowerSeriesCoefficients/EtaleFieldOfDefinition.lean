import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentToSubring
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormallyUnramifiedOrderIdeal
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem X_mem_seriesWithCoeffsIn (L : Subfield K) (i : σ) : (X i : MvPowerSeries σ K) ∈ seriesWithCoeffsIn L σ := by
  intro d
  classical
  rw [coeff_X]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem apply_mem_seriesWithCoeffsIn (τ : K →ₐ[k] MvPowerSeries σ K) {A : Subalgebra vk.integer K} {B : Subalgebra vk.integer (MvPowerSeries σ K)}
    (t : MvPolynomial σ A →+* B) (hX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i)
    (hC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a) {L : Subfield K}
    (hτ : ∀ f ∈ L, ∀ d, coeff d (τ f) ∈ L) (p : MvPolynomial σ A) (hp : ∀ m, ((p.coeff m : A) : K) ∈ L) :
    (t p : MvPowerSeries σ K) ∈ seriesWithCoeffsIn L σ := by
  classical
  let Q : Subring (MvPolynomial σ A) := (seriesWithCoeffsIn L σ).comap (B.val.toRingHom.comp t)
  have hQ : ∀ q, q ∈ Q ↔ (t q : MvPowerSeries σ K) ∈ seriesWithCoeffsIn L σ := fun q => Iff.rfl
  rw [← hQ, p.as_sum]
  refine Q.sum_mem fun m _ => ?_
  rw [MvPolynomial.monomial_eq]
  refine Q.mul_mem ?_ (Q.prod_mem fun i _ => Q.pow_mem ?_ _)
  · rw [hQ, hC]
    exact hτ _ (hp m)
  · rw [hQ, hX]
    exact X_mem_seriesWithCoeffsIn L i

theorem exists_fieldOfDefinition_coeff_mem_of_etale (τ : K →ₐ[k] MvPowerSeries σ K) (hL : MapsFieldOfDefinitionToPowerSeries vk τ) {A : Subalgebra vk.integer K}
    {B : Subalgebra vk.integer (MvPowerSeries σ K)} (t : MvPolynomial σ A →+* B)
    (hX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i)
    (hC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a) (he : t.Etale) (F : Finset B) :
    ∃ L : Subfield K, IsFieldOfDefinition vk L ∧ (∀ f ∈ L, ∀ d, coeff d (τ f) ∈ L) ∧ ∀ b ∈ F, ∀ d, coeff d (b : MvPowerSeries σ K) ∈ L := by
  classical
  obtain ⟨S, Y, hS, hY, -, hdesc⟩ := Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.exists_etale_descent_to_subring t he F
  let H : Finset K := (hS.toFinset.biUnion fun p => p.support.image fun m => ((p.coeff m : A) : K)) ∪
    hY.toFinset.image fun y : B => constantCoeff (y : MvPowerSeries σ K)
  obtain ⟨L, hLev, hH, hτ⟩ := exists_isFieldOfDefinition_coeff_mem_of_finset τ hL H
  have hSL : ∀ p ∈ S, ∀ m, ((p.coeff m : A) : K) ∈ L := by
    intro p hp m
    by_cases hm : m ∈ p.support
    · exact hH _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, hS.mem_toFinset.mpr hp, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact zero_mem _
  have hYL : ∀ y ∈ Y, constantCoeff (y : MvPowerSeries σ K) ∈ L := fun y hy =>
    hH _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun y : B => constantCoeff (y : MvPowerSeries σ K)) (hY.mem_toFinset.mpr hy)))
  let P₀ : Subring (MvPolynomial σ A) := Subring.closure S
  have hP₀ : ∀ p : P₀, (t (p : MvPolynomial σ A) : MvPowerSeries σ K) ∈ seriesWithCoeffsIn L σ := by
    intro p
    have hle : P₀ ≤ (seriesWithCoeffsIn L σ).comap (B.val.toRingHom.comp t) :=
      (Subring.closure_le).mpr fun q hq => apply_mem_seriesWithCoeffsIn τ t hX hC hτ q (hSL q hq)
    exact hle p.2
  obtain ⟨B', _, t', φ, het', hcomp, hF, -, hcl⟩ := hdesc P₀ P₀.subtype Subtype.val_injective
    (fun q hq => ⟨⟨q, Subring.subset_closure hq⟩, rfl⟩)
  have h1 : ∀ p d, coeff d ((B.val.toRingHom.comp φ) (t' p)) ∈ L := by
    intro p d
    have e : φ (t' p) = t (p : MvPolynomial σ A) := congrArg (fun f => f p) hcomp
    simp only [RingHom.comp_apply, e]
    exact hP₀ p d
  have h0 : ∀ z, constantCoeff ((B.val.toRingHom.comp φ) z) ∈ L := by
    intro z
    have hle : Subring.closure (Set.range (t.comp P₀.subtype) ∪ Y) ≤
        L.toSubring.comap ((constantCoeff (σ := σ) (R := K)).comp B.val.toRingHom) := by
      refine (Subring.closure_le).mpr ?_
      rintro y (⟨p, rfl⟩ | hy)
      · have := hP₀ p 0
        rw [coeff_zero_eq_constantCoeff_apply] at this
        exact this
      · exact hYL y hy
    exact hle (hcl z)
  refine ⟨L, hLev, hτ, fun b hb d => ?_⟩
  obtain ⟨z, rfl⟩ := hF b hb
  exact Desingularization.SemistableReduction.LevelSubrings.EtaleDescent.coeff_mem_of_formallyUnramified L t' het'.formallyUnramified (B.val.toRingHom.comp φ) h1 h0 z d

theorem hasCoeffsInFieldOfDefinition_of_etale (τ : K →ₐ[k] MvPowerSeries σ K) (hL : MapsFieldOfDefinitionToPowerSeries vk τ) {A : Subalgebra vk.integer K}
    {B : Subalgebra vk.integer (MvPowerSeries σ K)} (t : MvPolynomial σ A →+* B)
    (hX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries σ K) = X i)
    (hC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries σ K) = τ a) (he : t.Etale) :
    ∀ b ∈ B, HasCoeffsInFieldOfDefinition vk b := by
  intro b hb
  obtain ⟨L, hLev, -, h⟩ := exists_fieldOfDefinition_coeff_mem_of_etale τ hL t hX hC he {⟨b, hb⟩}
  exact ⟨L, hLev, h ⟨b, hb⟩ (Finset.mem_singleton_self _)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
