import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.Statement.RestatedLocalReduction

universe u

namespace Foliation.Statement.Restated

open IsLocalRing

section Sub
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isUnit_iff_isUnitIn (R : Subalgebra k E) (w : R) :
    IsUnit w ↔ IsUnitIn R (w : E) := by
  constructor
  · rintro ⟨⟨a, b, hab, hba⟩, rfl⟩
    have h1 : (a : E) * (b : E) = 1 := by simpa using congrArg (fun z : R => (z : E)) hab
    have ha : (a : E) ≠ 0 := left_ne_zero_of_mul_eq_one h1
    refine ⟨a.2, ha, ?_⟩
    have : (a : E)⁻¹ = (b : E) := inv_eq_of_mul_eq_one_right h1
    rw [this]; exact b.2
  · rintro ⟨_, h0, hinv⟩
    refine ⟨⟨w, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩
    · ext; simp [mul_inv_cancel₀ h0]
    · ext; simp [inv_mul_cancel₀ h0]

theorem isUnitIn_iff (R : Subalgebra k E) (v : E) :
    IsUnitIn R v ↔ ∃ w : R, IsUnit w ∧ (w : E) = v := by
  constructor
  · intro h; exact ⟨⟨v, h.1⟩, (isUnit_iff_isUnitIn R ⟨v, h.1⟩).2 h, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact (isUnit_iff_isUnitIn R w).1 hw

end Sub

section Chart
variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : RationalCharts.UniformizationData k Ω E} (C : RationalCharts.RationalChart D)

theorem laurentMonomial_eq_laurentMonomial (b : Fin C.r → ℤ) : C.laurentMonomial b = laurentMonomial C.xPrimeE b := rfl
theorem monomial_eq_natMonomial (b : Fin C.r → ℕ) : C.monomial b = natMonomial C.xPrimeE b := rfl

theorem isUnitMulMonomial_iff_isUnitTimesMonomial (z : E) : C.IsUnitMulMonomial z ↔ IsUnitTimesMonomial C.R C.xPrimeE z := by
  constructor
  · rintro ⟨w, hw, b, rfl⟩; exact ⟨w, (isUnit_iff_isUnitIn _ w).1 hw, b, rfl⟩
  · rintro ⟨v, hv, b, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (isUnitIn_iff _ v).1 hv
    exact ⟨w, hw, b, rfl⟩

theorem isUnitMulLaurentMonomial_iff_isUnitTimesLaurentMonomial (z : E) : C.IsUnitMulLaurentMonomial z ↔ IsUnitTimesLaurentMonomial C.R C.xPrimeE z := by
  constructor
  · rintro ⟨w, hw, b, rfl⟩; exact ⟨w, (isUnit_iff_isUnitIn _ w).1 hw, b, rfl⟩
  · rintro ⟨v, hv, b, rfl⟩
    obtain ⟨w, hw, rfl⟩ := (isUnitIn_iff _ v).1 hv
    exact ⟨w, hw, b, rfl⟩

theorem memLocalizationAwayXPrime_iff_memAwayProduct (z : E) : C.MemLocalizationAwayXPrime z ↔ MemAwayProduct C.R C.xPrimeE z := Iff.rfl

end Chart

section Data
variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable (D : RationalCharts.UniformizationData k Ω E)

theorem isHomog_iff_isHomogeneous (z : E) : D.IsHomogeneous z ↔ IsKummerHomogeneous D.K D.n z := Iff.rfl

theorem residueFieldOfCentre_eq : residueFieldOfCentre D.ρ = D.residueField := rfl

theorem negLogNorm_eq (a : Ω) : negLogNorm a = Curves.Local.Derivations.addValReal a := rfl

theorem rationalValueGroup_eq : Curves.Local.Derivations.divisibleValueGroup D.residueField = rationalValueGroup D.ρ := by
  apply le_antisymm
  · rw [Curves.Local.Derivations.divisibleValueGroup, Submodule.span_le]
    rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have hle : Algebra.adjoin k (Set.range D.ρ) ≤ D.ρ.range :=
      Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    obtain ⟨x, rfl⟩ := hle hr
    obtain ⟨y, rfl⟩ := hle hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    have hx : D.ρ x ≠ 0 := by rintro h; simp [h] at ha0
    have hy : D.ρ y ≠ 0 := by rintro h; simp [h] at ha0
    have hmx : Curves.Local.Derivations.addValReal (D.ρ x) ∈ rationalValueGroup D.ρ :=
      Submodule.subset_span ⟨D.ρ x, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
    have hmy : Curves.Local.Derivations.addValReal (D.ρ y) ∈ rationalValueGroup D.ρ :=
      Submodule.subset_span ⟨D.ρ y, ⟨⟨y, rfl⟩, hy⟩, rfl⟩
    have : Curves.Local.Derivations.addValReal (D.ρ x / D.ρ y) = Curves.Local.Derivations.addValReal (D.ρ x) - Curves.Local.Derivations.addValReal (D.ρ y) := by
      simp only [Curves.Local.Derivations.addValReal, norm_div]
      rw [Real.log_div (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]; ring
    rw [this]; exact Submodule.sub_mem _ hmx hmy
  · rw [rationalValueGroup, Submodule.span_le]
    rintro _ ⟨a, ⟨ha, ha0⟩, rfl⟩
    exact Submodule.subset_span ⟨a, ⟨IntermediateField.subset_adjoin _ _ ha, ha0⟩, rfl⟩

theorem exists_norm_ne_one_iff (hint : ∀ a, ‖D.ρ a‖ ≤ 1) :
    (∃ a ∈ D.residueField, a ≠ 0 ∧ ‖a‖ ≠ 1) ↔ ∃ a, D.ρ a ≠ 0 ∧ ‖D.ρ a‖ < 1 := by
  constructor
  · rintro ⟨a, ha, ha0, ha1⟩
    by_contra hne
    push Not at hne
    have hone : ∀ x, D.ρ x ≠ 0 → ‖D.ρ x‖ = 1 := fun x hx => le_antisymm (hint x) (hne x hx)
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
    have hle : Algebra.adjoin k (Set.range D.ρ) ≤ D.ρ.range :=
      Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    obtain ⟨x, rfl⟩ := hle hr
    obtain ⟨y, rfl⟩ := hle hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at *
    have hx : D.ρ x ≠ 0 := by rintro h; simp [h] at ha0
    have hy : D.ρ y ≠ 0 := by rintro h; simp [h] at ha0
    exact ha1 (by rw [norm_div, hone x hx, hone y hy, div_one])
  · rintro ⟨a, ha0, ha1⟩
    exact ⟨D.ρ a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩, ha0, ne_of_lt ha1⟩

theorem dense_algebraicClosure_iff : Dense ((Curves.Local.Derivations.relAlgClosure D.residueField : IntermediateField k Ω) : Set Ω) ↔
    Dense {z : Ω | IsAlgebraic (residueFieldOfCentre D.ρ) z} := by
  have : ((Curves.Local.Derivations.relAlgClosure D.residueField : IntermediateField k Ω) : Set Ω) = {z : Ω | IsAlgebraic (residueFieldOfCentre D.ρ) z} := by
    ext z
    show z ∈ (algebraicClosure (residueFieldOfCentre D.ρ) Ω) ↔ _
    exact mem_algebraicClosure_iff
  rw [this]

end Data

section Frames
open Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem valuationsOnFrame_eq (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β) :
    valuationsOnFrame W β = (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints := rfl

end Frames

section Boundary
variable {O : Type*} [CommRing O] [IsRegularLocalRing O]

theorem span_iff_cotangent {κ : Type*} (v : κ → maximalIdeal O) :
    Ideal.span (Set.range (fun t => (v t : O))) = maximalIdeal O ↔
      Submodule.span (ResidueField O) (Set.range (fun t => (maximalIdeal O).toCotangent (v t))) = ⊤ := by
    have h1 : Set.range (fun t => (maximalIdeal O).toCotangent (v t)) =
        (maximalIdeal O).toCotangent '' Set.range v := by rw [← Set.range_comp]; rfl
    rw [h1, IsLocalRing.CotangentSpace.span_image_eq_top_iff]
    have h2 : Set.range (fun t => (v t : O)) = (maximalIdeal O).subtype '' Set.range v := by
      rw [← Set.range_comp]; rfl
    rw [h2, Ideal.span, Submodule.span_image]
    constructor
    · intro h
      apply Submodule.map_injective_of_injective (maximalIdeal O).injective_subtype
      rw [h, Submodule.map_top, Submodule.range_subtype]
    · intro h; rw [h, Submodule.map_top, Submodule.range_subtype]

theorem isPartOfRegularSystem_iff {ι : Type*} [Fintype ι] (nb : ι → O) :
    CodimOne.Local.Statement.IsPartOfRegularSystem nb ↔ ∃ nb' : ι → maximalIdeal O, (∀ i, (nb' i : O) = nb i) ∧
      LinearIndependent (ResidueField O) (fun i => (maximalIdeal O).toCotangent (nb' i)) := by
  classical
  have hdim : (Module.finrank (ResidueField O) (CotangentSpace O) : WithBot ℕ∞) = ringKrullDim O :=
    (IsRegularLocalRing.iff_finrank_cotangentSpace O).1 inferInstance
  constructor
  · rintro ⟨e, nl, hspan, hcard⟩
    have hmem : ∀ x ∈ Set.range nb ∪ Set.range nl, x ∈ maximalIdeal O := fun x hx => hspan ▸ Ideal.subset_span hx
    let v : ι ⊕ Fin e → maximalIdeal O :=
      Sum.elim (fun i => ⟨nb i, hmem _ (Or.inl ⟨i, rfl⟩)⟩) (fun t => ⟨nl t, hmem _ (Or.inr ⟨t, rfl⟩)⟩)
    have hrange : Set.range (fun t => (v t : O)) = Set.range nb ∪ Set.range nl := by
      ext x; simp [v, Sum.exists]
    have htop := (span_iff_cotangent v).1 (by rw [hrange, hspan])
    have hcard' : Fintype.card (ι ⊕ Fin e) = Module.finrank (ResidueField O) (CotangentSpace O) := by
      have : ((Fintype.card ι + e : ℕ) : WithBot ℕ∞) = (Module.finrank (ResidueField O) (CotangentSpace O) : WithBot ℕ∞) := by
        rw [hdim, ← hcard]; rfl
      simp only [Fintype.card_sum, Fintype.card_fin]
      exact_mod_cast this
    have hli := linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard'
    exact ⟨fun i => v (Sum.inl i), fun i => rfl, hli.comp _ Sum.inl_injective⟩
  · rintro ⟨nb', hnb', hli⟩
    let f : ι → CotangentSpace O := fun i => (maximalIdeal O).toCotangent (nb' i)
    let W := Submodule.span (ResidueField O) (Set.range f)
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
    let e := Module.finrank (ResidueField O) W'
    let bW := Module.finBasis (ResidueField O) W'
    let c : Fin e → CotangentSpace O := fun t => (bW t : CotangentSpace O)
    choose nl hnl using fun t => Ideal.toCotangent_surjective (maximalIdeal O) (c t)
    let v : ι ⊕ Fin e → maximalIdeal O := Sum.elim nb' nl
    have hspanV : Submodule.span (ResidueField O) (Set.range (fun t => (maximalIdeal O).toCotangent (v t))) = ⊤ := by
      have hr : Set.range (fun t => (maximalIdeal O).toCotangent (v t)) = Set.range f ∪ Set.range c := by
        ext x; simp [v, f, hnl, Sum.exists]
      have hc : Submodule.span (ResidueField O) (Set.range c) = W' := by
        have : Set.range c = W'.subtype '' Set.range bW := by rw [← Set.range_comp]; rfl
        rw [this, Submodule.span_image, bW.span_eq, Submodule.map_top, Submodule.range_subtype]
      rw [hr, Submodule.span_union, hc]
      exact hW'.sup_eq_top
    have hI := (span_iff_cotangent v).2 hspanV
    have hrange : Set.range (fun t => (v t : O)) = Set.range nb ∪ Set.range (fun t => (nl t : O)) := by
      ext x; simp [v, hnb', Sum.exists]
    refine ⟨e, fun t => (nl t : O), by rw [← hrange, hI], ?_⟩
    have h1 : Module.finrank (ResidueField O) W = Fintype.card ι := finrank_span_eq_card hli
    have h2 := Submodule.finrank_add_eq_of_isCompl hW'
    rw [← hdim, ← h2, h1]
    norm_cast

end Boundary

end Foliation.Statement.Restated
