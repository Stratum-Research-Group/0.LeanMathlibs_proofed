import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InducedSeries
import Desingularization.SemistableReduction.SeriesFamilies.EvalToAdjoin
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
open scoped BigOperators NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MappedSubalgebra
open Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange

section
variable {R₀ K K' : Type u} [CommRing R₀] [Field K] [Algebra R₀ K] [Field K'] {σ : Type}

def liftToSubalgebra (A : Subalgebra R₀ K) (F : MvPowerSeries σ K) (h : ∀ d, coeff d F ∈ A) : MvPowerSeries σ A :=
  fun d => ⟨coeff d F, h d⟩

theorem coeff_liftCoeffs (A : Subalgebra R₀ K) (F : MvPowerSeries σ K) (h : ∀ d, coeff d F ∈ A) (d : σ →₀ ℕ) :
    coeff d (liftToSubalgebra A F h) = ⟨coeff d F, h d⟩ := rfl

theorem liftCoeffs_eq (A : Subalgebra R₀ K) (F : MvPowerSeries σ K) (h : ∀ d, coeff d F ∈ A) (G : MvPowerSeries σ A)
    (hG : MvPowerSeries.map A.val.toRingHom G = F) : liftToSubalgebra A F h = G := by
  ext d
  rw [coeff_liftCoeffs]
  show coeff d F = ((coeff d G : A) : K)
  rw [← hG, coeff_map]
  rfl

theorem map_liftCoeffs (A : Subalgebra R₀ K) (F : MvPowerSeries σ K) (h : ∀ d, coeff d F ∈ A) :
    MvPowerSeries.map A.val.toRingHom (liftToSubalgebra A F h) = F := by
  ext d
  rw [coeff_map, coeff_liftCoeffs]
  rfl

noncomputable def mapCoeffsHom (A : Subalgebra R₀ K) (B : Subalgebra R₀ (MvPowerSeries σ K)) (hB : ∀ b ∈ B, ∀ d, coeff d b ∈ A)
    (φ : A →+* K') : B →+* MvPowerSeries σ K' where
  toFun b := MvPowerSeries.map φ (liftToSubalgebra A b (hB _ b.2))
  map_one' := by
    rw [liftCoeffs_eq A ((1 : B) : MvPowerSeries σ K) _ 1 (by simp), map_one]
  map_mul' b c := by
    rw [liftCoeffs_eq A ((b * c : B) : MvPowerSeries σ K) _ (liftToSubalgebra A b (hB _ b.2) * liftToSubalgebra A c (hB _ c.2))
      (by rw [map_mul, map_liftCoeffs, map_liftCoeffs]; rfl), map_mul]
  map_zero' := by
    rw [liftCoeffs_eq A ((0 : B) : MvPowerSeries σ K) _ 0 (by simp), map_zero]
  map_add' b c := by
    rw [liftCoeffs_eq A ((b + c : B) : MvPowerSeries σ K) _ (liftToSubalgebra A b (hB _ b.2) + liftToSubalgebra A c (hB _ c.2))
      (by rw [map_add, map_liftCoeffs, map_liftCoeffs]; rfl), map_add]

theorem coeff_coeffMap (A : Subalgebra R₀ K) (B : Subalgebra R₀ (MvPowerSeries σ K)) (hB : ∀ b ∈ B, ∀ d, coeff d b ∈ A)
    (φ : A →+* K') (b : B) (d : σ →₀ ℕ) : coeff d (mapCoeffsHom A B hB φ b) = φ ⟨coeff d (b : MvPowerSeries σ K), hB _ b.2 d⟩ := by
  show coeff d (MvPowerSeries.map _ _) = _
  rw [coeff_map, coeff_liftCoeffs]

theorem coeffMap_eq_map (A : Subalgebra R₀ K) (B : Subalgebra R₀ (MvPowerSeries σ K)) (hB : ∀ b ∈ B, ∀ d, coeff d b ∈ A)
    (φ : A →+* K') (b : B) (G : MvPowerSeries σ A) (hG : MvPowerSeries.map A.val.toRingHom G = b) :
    mapCoeffsHom A B hB φ b = MvPowerSeries.map φ G := by
  show MvPowerSeries.map _ (liftToSubalgebra A _ _) = _
  rw [liftCoeffs_eq A _ _ G hG]
end

section
variable {R₀ K K' : Type u} [CommRing R₀] [Field K] [Algebra R₀ K] {kk : Type u} [Field kk] [Field K'] [Algebra kk K'] {σ : Type}
  (A : Subalgebra R₀ K) (B : Subalgebra R₀ (MvPowerSeries σ K)) (hB : ∀ b ∈ B, ∀ d, coeff d b ∈ A)
  (φ : A →+* K') (A' : Subalgebra kk K') (ψ : K' →ₐ[kk] MvPowerSeries σ K')

noncomputable def adjoinImageAndVariables : Subalgebra kk (MvPowerSeries σ K') :=
  Algebra.adjoin kk (Set.range (mapCoeffsHom A B hB φ) ∪ Set.range (fun a : A' => ψ a) ∪ Set.range (X : σ → MvPowerSeries σ K'))

theorem coeffMap_mem_mappedSubalgebra (b : B) : mapCoeffsHom A B hB φ b ∈ adjoinImageAndVariables A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, rfl⟩))

theorem expansion_mem_mappedSubalgebra (a : A') : ψ a ∈ adjoinImageAndVariables A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))

theorem X_mem_mappedSubalgebra (i : σ) : (X i : MvPowerSeries σ K') ∈ adjoinImageAndVariables A B hB φ A' ψ :=
  Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

noncomputable def mapCoeffsToAdjoin : B →+* adjoinImageAndVariables A B hB φ A' ψ :=
  (mapCoeffsHom A B hB φ).codRestrict (adjoinImageAndVariables A B hB φ A' ψ) (coeffMap_mem_mappedSubalgebra A B hB φ A' ψ)

noncomputable def polynomialToAdjoin : MvPolynomial σ A' →+* adjoinImageAndVariables A B hB φ A' ψ :=
  MvPolynomial.eval₂Hom ((ψ.toRingHom.comp A'.val.toRingHom).codRestrict (adjoinImageAndVariables A B hB φ A' ψ)
    (fun a => expansion_mem_mappedSubalgebra A B hB φ A' ψ a)) (fun i => ⟨X i, X_mem_mappedSubalgebra A B hB φ A' ψ i⟩)

theorem polynomialMap_C (a : A') : (polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.C a) : MvPowerSeries σ K') = ψ a := by
  simp [polynomialToAdjoin]

theorem polynomialMap_X (i : σ) : (polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.X i) : MvPowerSeries σ K') = X i := by
  simp [polynomialToAdjoin]

theorem coe_coeffMapRestrict (b : B) : (mapCoeffsToAdjoin A B hB φ A' ψ b : MvPowerSeries σ K') = mapCoeffsHom A B hB φ b := rfl

theorem polynomialMap_generates : IsGeneratedByImages (polynomialToAdjoin A B hB φ A' ψ) (mapCoeffsToAdjoin A B hB φ A' ψ) := by
  intro T hβ hs
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with (⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩
    · exact hβ b
    · have : (⟨ψ a, expansion_mem_mappedSubalgebra A B hB φ A' ψ a⟩ : adjoinImageAndVariables A B hB φ A' ψ) = polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.C a) :=
        Subtype.ext (polynomialMap_C A B hB φ A' ψ a).symm
      rw [this]; exact hs _
    · have : (⟨X i, X_mem_mappedSubalgebra A B hB φ A' ψ i⟩ : adjoinImageAndVariables A B hB φ A' ψ) = polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.X i) :=
        Subtype.ext (polynomialMap_X A B hB φ A' ψ i).symm
      rw [this]; exact hs _
  | algebraMap r =>
    have : (⟨algebraMap kk _ r, Subalgebra.algebraMap_mem _ r⟩ : adjoinImageAndVariables A B hB φ A' ψ) =
        polynomialToAdjoin A B hB φ A' ψ (MvPolynomial.C (algebraMap kk A' r)) := by
      apply Subtype.ext
      rw [polynomialMap_C]
      exact (ψ.commutes r).symm
    rw [this]; exact hs _
  | add x y hx hy ihx ihy => exact T.add_mem ihx ihy
  | mul x y hx hy ihx ihy => exact T.mul_mem ihx ihy

theorem coeffIn_of_mem_mappedSubalgebra (hφ : ∀ a, φ a ∈ A') (hψ : ∀ a : A', Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A' : Set K') (ψ a)) :
    ∀ b ∈ adjoinImageAndVariables A B hB φ A' ψ, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A' : Set K') b := by
  have : adjoinImageAndVariables A B hB φ A' ψ ≤ coeffSubalgebra A' := by
    apply Algebra.adjoin_le
    rintro y ((⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
    · intro d; rw [coeff_coeffMap]; exact hφ _
    · exact hψ a
    · classical
      intro d
      show coeff d (X i) ∈ A'
      rw [coeff_X]; split_ifs
      · exact A'.one_mem
      · exact A'.zero_mem
  exact fun b hb => this hb

theorem factorsThrough_polynomialMap (hφ : ∀ a, φ a ∈ A') (hψ : ∀ a : A', Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A' : Set K') (ψ a)) :
    Desingularization.SemistableReduction.BallFamilies.IsStructureMapVia (⇑ψ) A' (adjoinImageAndVariables A B hB φ A' ψ) (polynomialToAdjoin A B hB φ A' ψ) :=
  ⟨coeffIn_of_mem_mappedSubalgebra A B hB φ A' ψ hφ hψ, polynomialMap_X A B hB φ A' ψ, polynomialMap_C A B hB φ A' ψ⟩

def codRestrictSubalgebra (hφ : ∀ a, φ a ∈ A') : A →+* A' := φ.codRestrict A'.toSubring hφ

theorem coeffMapRestrict_comp_eq (hφ : ∀ a, φ a ∈ A') (s : MvPolynomial σ A →+* B)
    (hsC : ∀ a : A, mapCoeffsHom A B hB φ (s (MvPolynomial.C a)) = ψ (φ a))
    (hsX : ∀ i, mapCoeffsHom A B hB φ (s (MvPolynomial.X i)) = X i) :
    (mapCoeffsToAdjoin A B hB φ A' ψ).comp s = (polynomialToAdjoin A B hB φ A' ψ).comp (MvPolynomial.map (codRestrictSubalgebra A φ A' hφ)) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    apply Subtype.ext
    simp only [RingHom.comp_apply, MvPolynomial.map_C, coe_coeffMapRestrict, polynomialMap_C, hsC]
    rfl
  · intro i
    apply Subtype.ext
    simp only [RingHom.comp_apply, MvPolynomial.map_X, coe_coeffMapRestrict, polynomialMap_X, hsX]

theorem isAffineAwayFrom_mappedSubalgebra (hφ : ∀ a, φ a ∈ A') (s : MvPolynomial σ A →+* B)
    (hc : (mapCoeffsToAdjoin A B hB φ A' ψ).comp s = (polynomialToAdjoin A B hB φ A' ψ).comp (MvPolynomial.map (codRestrictSubalgebra A φ A' hφ)))
    (T : K) (T' : K') (hT : ∀ b : B, (b : MvPowerSeries σ K) = C T → mapCoeffsHom A B hB φ b = C T')
    (hres : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries σ K) = C T → b ∈ q) → ∀ b : B,
      ∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) :
    Desingularization.SemistableReduction.BallFamilies.AffineAwayFromUnitSection T' A' (adjoinImageAndVariables A B hB φ A' ψ) (polynomialToAdjoin A B hB φ A' ψ) := by
  refine ⟨1, by simp, ?_⟩
  intro q hq _ hZ
  exact exists_mul_sub_mem_of_comp_eq_of_isGeneratedByImages s (polynomialToAdjoin A B hB φ A' ψ) (MvPolynomial.map (codRestrictSubalgebra A φ A' hφ)) (mapCoeffsToAdjoin A B hB φ A' ψ) hc
    (polynomialMap_generates A B hB φ A' ψ) {b | (b : MvPowerSeries σ K) = C T} (fun q hq hz => hres q hq hz) q hq
    (fun b hb => hZ _ (by rw [coe_coeffMapRestrict]; exact hT b hb))
end

section
variable {R₀ K K' : Type u} [CommRing R₀] [Field K] [Algebra R₀ K] {kk : Type u} [Field kk] [Field K'] [Algebra kk K'] {σ : Type}
  (A : Subalgebra R₀ K) (B : Subalgebra R₀ (MvPowerSeries σ K)) (hB : ∀ b ∈ B, ∀ d, coeff d b ∈ A)
  (φ : A →+* K') (A' : Subalgebra kk K')

theorem mappedSubalgebra_le_fractionSubalgebra (ψ₁ ψ₂ : K' →ₐ[kk] MvPowerSeries σ K') (hid₁ : ∀ f, constantCoeff (ψ₁ f) = f)
    (hφ₁ : ∀ a, ∃ b : B, ψ₁ (φ a) = mapCoeffsHom A B hB φ b) (hfrac : ∀ y : K', ∃ a b : A, φ b ≠ 0 ∧ y = φ a / φ b) :
    adjoinImageAndVariables A B hB φ A' ψ₁ ≤ fractionSubalgebra (adjoinImageAndVariables A B hB φ A' ψ₂) := by
  have htop : IntermediateField.adjoin kk (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨a, b, -, rfl⟩ := hfrac y
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
  have hall : ∀ f, ψ₁ f ∈ fractionSubalgebra (adjoinImageAndVariables A B hB φ A' ψ₂) := by
    apply forall_mem_fractionSubalgebra_of_adjoin_eq_top _ ψ₁ (fun f hf h0 => hf (by rw [← hid₁ f, h0, map_zero])) _ _ htop
    rintro f ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := hφ₁ a
    rw [hb]; exact le_fractionSubalgebra _ (coeffMap_mem_mappedSubalgebra A B hB φ A' ψ₂ b)
  apply Algebra.adjoin_le
  rintro y ((⟨b, rfl⟩ | ⟨a, rfl⟩) | ⟨i, rfl⟩)
  · exact le_fractionSubalgebra _ (coeffMap_mem_mappedSubalgebra A B hB φ A' ψ₂ b)
  · exact hall a
  · exact le_fractionSubalgebra _ (X_mem_mappedSubalgebra A B hB φ A' ψ₂ i)
end

end Desingularization.SemistableReduction.LevelIdeals.MappedSubalgebra

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.MappedSubalgebra

set_option maxHeartbeats 800000 in
theorem residueAlgebraBaseChange (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : CarrierBaseChange kk := by
  intro k _ vk _ K _ _ K' _ _ A A' φ p p' hAlg hChart hφ hInd hfrac hKeep
  have h2 : Desingularization.SemistableReduction.BallFamilies.CarrierOfBirationalCharts kk := ChartAxioms.carrierOfBirationalCharts kk
  rcases p' with ⟨N', τ', id0', T', ε', fixT'⟩
  obtain ⟨hN, -⟩ := id hInd
  dsimp only at hN
  subst hN
  rw [InducedSeries.isInducedPresentation_mk_iff] at hInd
  obtain ⟨-, ⟨t0, ht0, hT'⟩, hIS⟩ := hInd
  obtain ⟨-, B, s, t, hBc, hsX, htX, hsC, htC, hse, hte, hres⟩ := hAlg
  have hBc' : ∀ b ∈ B, ∀ d, coeff d b ∈ A := fun b hb => hBc b hb
  have hT'A : T' ∈ A' := by rw [hT']; exact hφ _
  have hτ'A : ∀ a : A', Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A' : Set K') (τ' a) := fun a => hKeep a a.2
  have hcA : ∀ a : A', Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (A' : Set K') (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N) (a : K')) := by
    classical
    intro a d
    rw [Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom_apply, coeff_C]
    split_ifs
    · exact a.2
    · exact A'.zero_mem
  have hs1C : ∀ a : A, mapCoeffsHom A B hBc' φ (s (MvPolynomial.C a)) = Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (φ a) := by
    intro a
    rw [Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom_apply, coeffMap_eq_map A B hBc' φ _ (C a) (by rw [map_C, hsC]; rfl), map_C]
  have hs1X : ∀ i, mapCoeffsHom A B hBc' φ (s (MvPolynomial.X i)) = X i := by
    intro i
    rw [coeffMap_eq_map A B hBc' φ _ (X i) (by rw [map_X, hsX]), map_X]
  have ht2C : ∀ a : A, mapCoeffsHom A B hBc' φ (t (MvPolynomial.C a)) = τ' (φ a) := by
    intro a
    obtain ⟨G, hG1, hG2⟩ := hIS a
    rw [coeffMap_eq_map A B hBc' φ _ G (by rw [hG1, htC]; rfl), hG2]
  have ht2X : ∀ i, mapCoeffsHom A B hBc' φ (t (MvPolynomial.X i)) = X i := by
    intro i
    rw [coeffMap_eq_map A B hBc' φ _ (X i) (by rw [map_X, htX]), map_X]
  have hTb : ∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → mapCoeffsHom A B hBc' φ b = C T' := by
    intro b hb
    rw [coeffMap_eq_map A B hBc' φ b (C t0) (by rw [map_C, hb, ← ht0]), map_C, hT']
  have hsf : s.FiniteType := by
    letI := s.toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin p.N) A) B := hse
    exact (inferInstance : Algebra.FiniteType (MvPolynomial (Fin p.N) A) B)
  have htf : t.FiniteType := by
    letI := t.toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin p.N) A) B := hte
    exact (inferInstance : Algebra.FiniteType (MvPolynomial (Fin p.N) A) B)
  have hc1 := coeffMapRestrict_comp_eq A B hBc' φ A' (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N)) hφ s hs1C hs1X
  have hc2 := coeffMapRestrict_comp_eq A B hBc' φ A' τ' hφ t ht2C ht2X
  have hid₁ : ∀ f : K', constantCoeff (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N) f) = f := fun f => by
    rw [Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom_apply, constantCoeff_C]
  exact h2 A' ⟨p.N, τ', id0', T', ε', fixT'⟩ (Desingularization.SemistableReduction.LevelIdeals.MappedSubalgebra.adjoinImageAndVariables A B hBc' φ A' (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N))) (Desingularization.SemistableReduction.LevelIdeals.MappedSubalgebra.adjoinImageAndVariables A B hBc' φ A' τ')
    (polynomialToAdjoin A B hBc' φ A' (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N))) (polynomialToAdjoin A B hBc' φ A' τ') hChart hKeep hT'A
    ⟨coeffIn_of_mem_mappedSubalgebra A B hBc' φ A' _ hφ hcA, polynomialMap_X A B hBc' φ A' _,
      fun a => (polynomialMap_C A B hBc' φ A' _ a).trans (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom_apply _)⟩
    (factorsThrough_polynomialMap A B hBc' φ A' τ' hφ hτ'A)
    (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.formallyUnramified_of_comp_eq_of_isGeneratedByImages s _ _ _ hc1 hse.formallyUnramified (polynomialMap_generates A B hBc' φ A' _))
    (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.finiteType_of_comp_eq_of_isGeneratedByImages s _ _ _ hc1 hsf (polynomialMap_generates A B hBc' φ A' _))
    (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.formallyUnramified_of_comp_eq_of_isGeneratedByImages t _ _ _ hc2 hte.formallyUnramified (polynomialMap_generates A B hBc' φ A' _))
    (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.finiteType_of_comp_eq_of_isGeneratedByImages t _ _ _ hc2 htf (polynomialMap_generates A B hBc' φ A' _))
    (fun b hb => mappedSubalgebra_le_fractionSubalgebra A B hBc' φ A' (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N)) τ' hid₁ (fun a => ⟨s (MvPolynomial.C a), (hs1C a).symm⟩) hfrac hb)
    (fun b hb => mappedSubalgebra_le_fractionSubalgebra A B hBc' φ A' τ' (Desingularization.SemistableReduction.BallFamilies.CarrierBaseChange.constantAlgHom (k := kk) (σ := Fin p.N)) id0' (fun a => ⟨t (MvPolynomial.C a), (ht2C a).symm⟩) hfrac hb)
    (isAffineAwayFrom_mappedSubalgebra A B hBc' φ A' _ hφ s hc1 p.T T' hTb (fun q hq hz b => (hres q hq hz b).1))
    (isAffineAwayFrom_mappedSubalgebra A B hBc' φ A' _ hφ t hc2 p.T T' hTb (fun q hq hz b => (hres q hq hz b).2))

end Desingularization.SemistableReduction.LevelIdeals
