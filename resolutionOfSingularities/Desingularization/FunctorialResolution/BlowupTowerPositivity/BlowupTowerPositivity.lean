import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.LocalBlowupTower.EffectiveCartierSupport
import Desingularization.FunctorialResolution.TowerExtension.ClosedPointFibres
import Desingularization.FunctorialResolution.Ingredients.NormalizationSections
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions Polynomial

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerPositivity

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

variable {k : Type u} [Field k] {j : ℕ}

theorem mem_support_ofIdeal_top_iff (X : Scheme.{u}) [IsAffine X] (I : Ideal Γ(X, ⊤)) (x : X) :
    x ∈ (Scheme.IdealSheafData.ofIdealTop I).support ↔ I ≤ (X.toSpecΓ x).asIdeal := by
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.coe_support_ofIdealTop, ← Scheme.toSpecΓ_preimage_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus (X.toSpecΓ x) _).trans SetLike.coe_subset_coe

theorem exists_point_off_singular_and_support [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (hw : w ∈ R.singularImage W)
    (𝔞 : Ideal Γ(W.scheme, ⊤)) (hN : IsNormalizedTowerCenter R W 𝔞) :
    ∃ x : W.scheme, x ∉ R.singularImage W ∧ x ∉ (Scheme.IdealSheafData.ofIdealTop 𝔞).support := by
  obtain ⟨N, ν, -, -, ⟨U, hUd, hUi, -⟩, hB⟩ := hN
  obtain ⟨Rg, hRg, hT⟩ := R.ok W
  obtain ⟨-, -, -, -, -, hRd, -⟩ := hT j
  obtain ⟨y₀, -, -⟩ := hw
  have : Nonempty ((R.T W).stage j) := ⟨y₀⟩
  obtain ⟨y, hyR, hyU⟩ := hUd.inter_open_nonempty _ ((R.T W).toBase j ⁻¹ᵁ Rg).isOpen hRd.nonempty
  obtain ⟨n, hn⟩ := (ν ∣_ U).surjective ⟨y, hyU⟩
  have hνn : ν n.1 = y := by
    rw [← morphismRestrict_base_coe, hn]
  have hd := Composition.dense_compl_support_of_isNowhereDense _
    (LocalBlowupTower.isNowhereDense_support_of_isEffectiveCartier
      (Composition.isEffectiveCartier_comap_of_isNormalizedBlowup hB))
  obtain ⟨n', hn'O, hn'S⟩ := hd.inter_open_nonempty (ν ⁻¹ᵁ ((R.T W).toBase j ⁻¹ᵁ Rg) : Set N)
    (ν ⁻¹ᵁ ((R.T W).toBase j ⁻¹ᵁ Rg)).isOpen ⟨n.1, show (R.T W).toBase j (ν n.1) ∈ Rg by rw [hνn]; exact hyR⟩
  refine ⟨(R.T W).toBase j (ν n'), ?_, ?_⟩
  · intro hmem
    exact TowerExtension.singularImage_subset_nonRegularLocus R W hmem ((hRg _).mp hn'O)
  · intro hmem
    apply hn'S
    have h2 : (ν ≫ (R.T W).toBase j) n' ∈ ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.scheme) := by
      rw [Scheme.Hom.comp_apply]
      exact hmem
    exact NormalizedBlowupComposition.mem_support_comap_iff.mpr h2

theorem exists_pow_mem_ne_zero [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (x : W.scheme) (hx : x ∉ R.singularImage W)
    (e : ℕ) : ∃ s ∈ singularLocusIdeal R W ^ e, algebraMap Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) s ≠ 0 := by
  have hS : ¬ singularLocusIdeal R W ≤ (W.scheme.toSpecΓ x).asIdeal := fun h =>
    hx ((LocalBlowupTower.mem_support_singularIdeal_iff R W x).mp
      ((mem_support_ofIdeal_top_iff _ _ x).mpr h))
  obtain ⟨f, hf, hfx⟩ := SetLike.not_le_iff_exists.mp hS
  refine ⟨f ^ e, Ideal.pow_mem_pow hf e, fun h0 => hfx ?_⟩
  have hz : f ^ e = 0 :=
    IsFractionRing.injective Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) (by rw [h0, map_zero])
  exact Ideal.IsPrime.mem_of_pow_mem (W.scheme.toSpecΓ x).2 e (by rw [hz]; exact Ideal.zero_mem _)

theorem one_not_mem_integralClosure_bot {C : Type u} [CommRing C] [Nontrivial C] : (1 : C) ∉ integralClosureSet (⊥ : Ideal C) := by
  intro h
  change _root_.IsIntegral (reesAlgebra (⊥ : Ideal C)) (monomial 1 (1 : C)) at h
  rw [Polynomial.monomial_one_one_eq_X] at h
  have : Algebra.IsIntegral C (reesAlgebra (⊥ : Ideal C)) := by
    constructor
    intro q
    have hq : (q : C[X]) = Polynomial.C ((q : C[X]).coeff 0) := by
      ext n
      rcases n with _ | n
      · simp
      · have hc := (mem_reesAlgebra_iff _ _).mp q.2 (n + 1)
        simpa [Polynomial.coeff_C, pow_succ, Ideal.mem_bot] using hc
    have hq' : q = algebraMap C (reesAlgebra (⊥ : Ideal C)) ((q : C[X]).coeff 0) := Subtype.ext hq
    rw [hq']
    exact isIntegral_algebraMap
  exact Polynomial.transcendental_X C (isIntegral_trans (R := C) _ h).isAlgebraic

end Desingularization.FunctorialResolution.BlowupTowerPositivity

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.BlowupTowerPositivity

private theorem eq_zero_of_mem_span_empty {S M : Type*} {_ : Semiring S} {_ : AddCommMonoid M}
    {_ : Module S M} {z : M} (h : z ∈ Submodule.span S (∅ : Set M)) : z = 0 := by
  rwa [Submodule.span_empty, Submodule.mem_bot] at h

theorem blowup_tower_lengths_positive : BlowupTowerLengthsPositive.{u} := by
  intro k _ _ p _ _ j R W hW w 𝔞 m cc mn nnG mJ JG hD
  have := hW
  obtain ⟨hgen, hN, -, -, -, -, -, -, -, -, ⟨N, -, hPN⟩, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, -, -, -, -⟩ := hD
  obtain ⟨x, hx, hxa⟩ := exists_point_off_singular_and_support R W w hgen.1 𝔞 hN
  refine ⟨?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · exfalso
      subst hm
      set P := (W.scheme.toSpecΓ x).asIdeal
      have : P.IsPrime := (W.scheme.toSpecΓ x).2
      have hS : ¬ singularLocusIdeal R W ≤ P := fun h =>
        hx ((LocalBlowupTower.mem_support_singularIdeal_iff R W x).mp
          ((mem_support_ofIdeal_top_iff _ _ x).mpr h))
      obtain ⟨a, ha, hax⟩ := SetLike.not_le_iff_exists.mp
        (fun h => hxa ((mem_support_ofIdeal_top_iff _ _ x).mpr h))
      have hE := hPN P hS
      have htop : Ideal.map (algebraMap Γ(W.scheme, ⊤) (Localization.AtPrime P)) (𝔞 ^ N) = ⊤ := by
        apply Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow ha N))
        rw [map_pow]
        exact (IsLocalization.map_units (Localization.AtPrime P) (⟨a, hax⟩ : P.primeCompl)).pow N
      have h1 : (1 : Localization.AtPrime P) ∈ integralClosureSet
          (Ideal.map (algebraMap Γ(W.scheme, ⊤) (Localization.AtPrime P)) (𝔞 ^ N)) :=
        IdealIntegralClosure.mem_integralClosure_of_mem _ (by rw [htop]; exact Submodule.mem_top)
      rw [← hE] at h1
      simp only [Set.range_eq_empty, Ideal.span_empty, Ideal.map_bot] at h1
      exact one_not_mem_integralClosure_bot h1
    · exact hm
  · intro i
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have : IsEmpty (Fin (mn i)) := ⟨fun a => by have := a.2; omega⟩
    obtain ⟨s, hs, hs0⟩ := exists_pow_mem_ne_zero R W x hx e₁
    have hmem := he₁ i s hs
    simp only [Set.range_eq_empty, Algebra.ofId_apply] at hmem
    exact hs0 (eq_zero_of_mem_span_empty hmem)
  · intro i l
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have : IsEmpty (Fin (mJ i l)) := ⟨fun a => by have := a.2; omega⟩
    obtain ⟨s, hs, hs0⟩ := exists_pow_mem_ne_zero R W x hx e₂
    have hmem := he₂ i l s hs
    simp only [Set.range_eq_empty, Algebra.ofId_apply] at hmem
    exact hs0 (eq_zero_of_mem_span_empty hmem)

end Desingularization.FunctorialResolution
