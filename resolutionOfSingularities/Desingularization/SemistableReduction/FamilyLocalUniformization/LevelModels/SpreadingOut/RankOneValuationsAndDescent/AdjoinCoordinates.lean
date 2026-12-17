import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PolynomialLineEvaluation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def adjoinCoordinates {F : Type u} [Field F] [Algebra kk F] {c d : ℕ} (C₁ : Subalgebra kk F) (ys : Fin c → F) (Ws : Fin d → F) (Ys : Finset F) :
    Subalgebra kk F :=
  Algebra.adjoin kk ((C₁ : Set F) ∪ Set.range ys ∪ Set.range Ws ∪ (Ys : Set F))

theorem adjoinCoordinates_fg {F : Type u} [Field F] [Algebra kk F] {c d : ℕ} (C₁ : Subalgebra kk F) (hfg : C₁.FG) (ys : Fin c → F) (Ws : Fin d → F)
    (Ys : Finset F) : (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys).FG := by
  have h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys = C₁ ⊔ Algebra.adjoin kk (Set.range ys ∪ Set.range Ws ∪ (Ys : Set F)) := by
    unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates
    rw [Set.union_assoc, Set.union_assoc, Algebra.adjoin_union, Algebra.adjoin_eq, ← Set.union_assoc]
  rw [h]
  have hf : (Set.range ys ∪ Set.range Ws ∪ (Ys : Set F)).Finite :=
    ((Set.finite_range ys).union (Set.finite_range Ws)).union Ys.finite_toSet
  exact hfg.sup ⟨hf.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem radical_uniformizerIdeal_eq_radical_one (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra kk L.formField} (hp : L.formUniformizer ∈ R) (hpi : L.formUniformizer⁻¹ ∈ R) :
    Desingularization.LogRegularModels.radical R (L.uniformizerIdeal R) = Desingularization.LogRegularModels.radical R {(1 : L.formField)} := by
  have hp0 : L.formUniformizer ≠ 0 := L.formUniformizer_ne_zero_of_form
  ext f
  constructor
  · rintro ⟨hf, -⟩
    refine ⟨hf, 1, ?_⟩
    have : f ^ 1 = (⟨f, hf⟩ : R) • (1 : L.formField) := by rw [pow_one]; show f = f * 1; rw [mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro ⟨hf, -⟩
    refine ⟨hf, 1, ?_⟩
    have : f ^ 1 = (⟨f * L.formUniformizer⁻¹, mul_mem hf hpi⟩ : R) • L.formUniformizer := by
      rw [pow_one]; show f = f * L.formUniformizer⁻¹ * L.formUniformizer; field_simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span rfl))

theorem isEtaleLogChart_adjoinCoordinates (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {c d : ℕ} (ys : Fin c → L.formField) (Ws : Fin d → L.formField) (C₁ : Subalgebra kk L.formField)
    (hC : ∀ z ∈ C₁, z ∈ L.familyConstants) (hfg : C₁.FG) (x : L.formField) (hx : Transcendental kk x) (h : Algebra.adjoin kk {x} ≤ C₁)
    (het : (Subalgebra.inclusion h).toRingHom.Etale) (Ys : Finset L.formField)
    (hind : LinearIndependent g.Eb (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim (L.incl ∘ ys) (L.incl ∘ Ws) i ^ n))
    {B' : Type u} [CommRing B'] (t' : MvPolynomial (Fin c ⊕ Fin d) C₁ →+* B') (ht' : t'.Etale) (φK : B' →+* K)
    (hφ : Function.Injective φK) (hφt : φK.comp t' = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁)
    (hrange : ∀ z : K, z ∈ Set.range φK ↔ ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys, L.incl a = z) (hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys))
    (hp : L.formUniformizer ∈ C₁) (hpi : L.formUniformizer⁻¹ ∈ C₁) (e0 : Fin 0 → L.formFieldˣ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys) e0 ⊤ ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws) 0 := by
  set A2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys with hA2
  have hC₁A : C₁ ≤ A2 := fun z hz => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hz)))
  obtain ⟨e, he⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_ringEquiv_of_range_eq (Polynomial.aeval x : Polynomial kk →ₐ[kk] L.formField).toRingHom (Algebra.adjoin kk {x}).val.toRingHom
    (transcendental_iff_injective.1 hx) Subtype.val_injective (fun z => by
      have h1 := Algebra.adjoin_singleton_eq_range_aeval kk x
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨⟨_, Polynomial.aeval_mem_adjoin_singleton kk x⟩, rfl⟩
      · rintro ⟨w, rfl⟩
        exact h1.le w.2)
  set a : Polynomial kk →+* C₁ := (Subalgebra.inclusion h).toRingHom.comp e.toRingHom with ha
  have hav : ∀ p, ((a p : C₁) : L.formField) = Polynomial.aeval x p := fun p => he p
  have haE : a.Etale := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective) het
  have hainj : Function.Injective a := fun p q hpq => transcendental_iff_injective.1 hx (by
    rw [← hav, ← hav, hpq])
  set b := (MvPolynomial.map a : MvPolynomial (Fin c ⊕ Fin d) (Polynomial kk) →+* MvPolynomial (Fin c ⊕ Fin d) C₁) with hb
  have hbE : b.Etale := Desingularization.SemistableReduction.LevelSubrings.mvPolynomial_map_etale _ a haE
  have hbinj : Function.Injective b := MvPolynomial.map_injective a hainj
  have hh'E : (t'.comp b).Etale := RingHom.Etale.stableUnderComposition _ _ hbE ht'
  set α : MvPolynomial (Fin c ⊕ Fin d) (Polynomial kk) →+* K := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁).comp b with hα
  have hαinj : Function.Injective α := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_injective L ys Ws C₁ hC hind).comp hbinj
  have hαTh : α = L.incl.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws) := by
    apply MvPolynomial.ringHom_ext
    · intro p
      simp [hα, hb, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval, hav]
    · intro j
      simp [hα, hb, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval]
  have hThinj : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws) := by
    have : Function.Injective (L.incl ∘ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.polynomialLineEval (kk := kk) x ys Ws) := by
      have h2 := hαinj
      rw [hαTh] at h2
      exact h2
    exact this.of_comp
  have hPA : ∀ z : K, z ∈ Set.range α ↔ ∃ w ∈ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) e0 ⊤ ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws), L.incl w = z := by
    intro z
    rw [hαTh]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_polynomialLineEval_iff e0 x ys Ws _).1 ⟨p, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_polynomialLineEval_iff e0 x ys Ws w).2 hw
      exact ⟨p, rfl⟩
  have hle : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) e0 ⊤ ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws) ≤ A2 := by
    refine Algebra.adjoin_le ?_
    rintro w ((⟨q, -, rfl⟩ | ⟨i, rfl⟩) | ⟨k, rfl⟩)
    · have : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e0 q = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
      rw [this]; exact one_mem _
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    · induction k using Fin.cases with
      | zero => exact hC₁A (h (Algebra.subset_adjoin rfl))
      | succ k => exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, rfl⟩))
  have hcomp : φK.comp (t'.comp b) = α := by rw [← RingHom.comp_assoc, hφt]
  have hEt := Desingularization.SemistableReduction.LevelSubrings.inclusion_etale_of_etale_of_range_eq L.incl L.incl.injective (t'.comp b) hh'E α φK hαinj hφ hcomp _ A2 hPA hrange hle
  obtain ⟨e₂, he₂⟩ := Desingularization.SemistableReduction.LevelSubrings.exists_ringEquiv_of_range_eq φK (L.incl.comp A2.val.toRingHom) hφ (L.incl.injective.comp Subtype.val_injective) (fun z => by
    rw [hrange]
    exact ⟨fun ⟨w, hw, hz⟩ => ⟨⟨w, hw⟩, hz⟩, fun ⟨w, hz⟩ => ⟨w, w.2, hz⟩⟩)
  set χ : B' →+* L.formField := A2.val.toRingHom.comp e₂.toRingHom with hχ
  have hχφ : ∀ z, L.incl (χ z) = φK z := he₂
  have hχinj : Function.Injective (χ.comp (t'.comp b)) := by
    have : Function.Injective (L.incl ∘ (χ.comp (t'.comp b))) := by
      have h3 : (L.incl ∘ (χ.comp (t'.comp b))) = α := by
        funext p
        show L.incl (χ (t' (b p))) = α p
        rw [hχφ, ← hcomp]; rfl
      rw [h3]; exact hαinj
    exact this.of_comp
  have hχr : ∀ w ∈ A2, ∃ z, χ z = w := fun w hw => ⟨e₂.symm ⟨w, hw⟩, by simp [hχ]⟩
  have hnormal : ∀ w : L.formField, IsIntegral A2 w → w ∈ A2 := by
    intro w hw
    have hI : χ.IsIntegralElem w := by
      obtain ⟨p, hpm, hpw⟩ := hw
      refine ⟨p.map e₂.symm.toRingHom, hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have : χ.comp e₂.symm.toRingHom = algebraMap A2 L.formField := by
        ext z; simp [hχ]
      rw [this]; exact hpw
    obtain ⟨z, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_of_isIntegralElem_of_etale (t'.comp b) hh'E χ hχinj (fun v => by
      obtain ⟨p, hp', q, hq', hq0, rfl⟩ := hfrac v
      obtain ⟨p', rfl⟩ := hχr p hp'
      obtain ⟨q', rfl⟩ := hχr q hq'
      exact ⟨p', q', hq0, rfl⟩) w hI
    exact (e₂ z).2
  refine ⟨⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates_fg C₁ hfg ys Ws Ys, hfrac, hnormal⟩, (AddSubmonoid.fg_iff (⊤ : AddSubmonoid (Fin 0 → ℤ))).2 ⟨∅, ?_, Set.finite_empty⟩, fun _ _ _ _ => AddSubmonoid.mem_top _, ?_, ⟨hle, hEt⟩,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialsLinearIndependent_of_algebraicIndependent e0 ys (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.consCoordinate x Ws) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraicIndependent_of_polynomialLineEval_injective x ys Ws hThinj), AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩, ?_⟩
  · rw [AddSubmonoid.closure_empty]
    ext q
    rw [Subsingleton.elim q 0]
    simp
  · exact eq_top_iff.2 fun q _ => AddSubgroup.subset_closure (AddSubmonoid.mem_top q)
  · intro R hR
    have h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e0 0 = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
    rw [h1]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.radical_uniformizerIdeal_eq_radical_one L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR (hC₁A hp)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec_subfield hR (hC₁A hpi))

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
