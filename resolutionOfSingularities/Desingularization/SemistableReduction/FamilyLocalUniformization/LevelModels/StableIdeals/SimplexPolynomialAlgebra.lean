import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ComplementCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtaleOfUnramified
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidTermAlgebraNormality
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleOfRangeEq
open scoped NNReal BigOperators TensorProduct
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

theorem exists_tensorProduct_algHom_tmul {P0 LeftFactor P1 A2 : Type u} [CommRing P0] [CommRing LeftFactor] [CommRing P1] [CommRing A2] [Algebra P0 LeftFactor] [Algebra P0 P1]
    [Algebra P1 A2] (j : LeftFactor →+* A2) (hj : ∀ z : P0, j (algebraMap P0 LeftFactor z) = algebraMap P1 A2 (algebraMap P0 P1 z)) :
    ∃ χ : P1 ⊗[P0] LeftFactor →ₐ[P1] A2, ∀ p a, χ (p ⊗ₜ a) = algebraMap P1 A2 p * j a := by
  letI : Algebra P0 A2 := ((algebraMap P1 A2).comp (algebraMap P0 P1)).toAlgebra
  haveI : IsScalarTower P0 P1 A2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let gj : LeftFactor →ₐ[P0] A2 := { j with commutes' := fun z => hj z }
  exact ⟨Algebra.TensorProduct.lift (Algebra.ofId P1 A2) gj (fun _ _ => Commute.all _ _), fun p a => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl⟩

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable abbrev simplexPolynomialAlgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ρ c d : ℕ} (x : Fin ρ → L.formFieldˣ) (a : Fin ρ → ℕ) (i₁ : Fin ρ) (y : Fin c → L.formField) (W : Fin d → L.formField) :
    Subalgebra g.vE.integer K :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := g.vE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexMonoid L.toDiscretelyValuedSubfield a i₁) (L.incl ∘ y) (L.incl ∘ W)

variable {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {S A' : Subalgebra kk L.formField} {ρ c d : ℕ}
    {x : Fin ρ → L.formFieldˣ} {Q₀ : AddSubmonoid (Fin ρ → ℤ)} {y : Fin c → L.formField} {W : Fin d → L.formField} {a : Fin ρ → ℕ}

theorem embedding_mem_simplexPolynomialAlgebra (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) (ha : a i₁ = 1) (i : Fin ρ) :
    L.incl (x i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W := by
  classical
  by_cases hi : i = i₁
  · subst hi
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_coord_eq_term L x a i ha h.pi]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_neg_exponents_mem_simplexMonoid _ a h.pos i, rfl⟩))
  · obtain ⟨j, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_skipIndex_eq_of_ne i₁ hi
    refine Algebra.subset_adjoin (Or.inl (Or.inl ⟨(1, Pi.single j 1), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.single_mem_simplexMonoid _ a h.pos i₁ j, ?_⟩))
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.term_eq_algebraMap_mul_monomial, map_one, one_mul]
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial
    rw [Finset.prod_eq_single j]
    · simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coe_simplexUnits_apply]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · intro hh; exact absurd (Finset.mem_univ _) hh

theorem monomialSubalgebra_le_comapSubalgebra (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) (ha : a i₁ = 1) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) x Q₀ y W ≤ L.comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W) := by
  refine Algebra.adjoin_le ?_
  rintro z ((⟨b, hb, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · show L.incl (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x b) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W
    have hb' := (h.nn b).1 hb
    have : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial x b = ∏ i, (x i : L.formField) ^ (b i).toNat := by
      unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
      rw [Units.coe_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      conv_lhs => rw [← Int.toNat_of_nonneg (hb' i)]
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rw [this, map_prod]
    exact Subalgebra.prod_mem _ fun i _ => by rw [map_pow]; exact pow_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_simplexPolynomialAlgebra h i₁ ha i) _
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem simplexPolynomialAlgebra_le_simplexChartAlgebra (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ := by
  obtain ⟨hPA, -⟩ := h.et
  refine Algebra.adjoin_le ?_
  rintro z ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨y i, hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))), rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl ⟨W i, hPA (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)), rfl⟩)

theorem simplexPolynomialAlgebra_fg (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (x : Fin ρ → L.formFieldˣ) (a : Fin ρ → ℕ) (i₁ : Fin ρ) (y : Fin c → L.formField) (W : Fin d → L.formField) :
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W).FG := by
  obtain ⟨G, hG1, hG2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents.exists_finset_monomialTerm_generating hM1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.complementCoordinates L x i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOMonoid_simplexMonoid L.toDiscretelyValuedSubfield a i₁)
  have : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W = Algebra.adjoin g.vE.integer ((G : Set K) ∪ Set.range (L.incl ∘ y) ∪ Set.range (L.incl ∘ W)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro z ((⟨q, hq, rfl⟩ | hz) | hz)
      · exact hG2 _ (fun t ht => Algebra.subset_adjoin (Or.inl (Or.inl ht))) q hq
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hz))
      · exact Algebra.subset_adjoin (Or.inr hz)
    · rintro z ((hz | hz) | hz)
      · obtain ⟨q, hq, rfl⟩ := hG1 z hz
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr hz))
      · exact Algebra.subset_adjoin (Or.inr hz)
  exact Subalgebra.fg_def.2 ⟨_, ((Finset.finite_toSet G).union (Set.finite_range _)).union (Set.finite_range _), this.symm⟩

theorem isEtaleInclusion_simplexChartAlgebra_and_integrallyClosed [IsAlgClosed kk] (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsLevelChart L X S A' x Q₀ y W a) (i₁ : Fin ρ) (ha : a i₁ = 1)
    (hfrac : ∀ z : K, ∃ u ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁, ∃ w ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁, w ≠ 0 ∧ z = u / w) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra_le_simplexChartAlgebra h i₁) ∧
      ∀ z : K, IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁) z → z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ := by
  obtain ⟨hPA, hE⟩ := h.et
  haveI := g.ground.1
  set P0 := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := kk) x Q₀ y W with hP0
  set P' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra L x a i₁ y W with hP'
  set A'' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexChartAlgebra L A' x a i₁ with hA''
  letI i1 : Algebra P0 A' := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  letI i2 : Algebra P0 P' := ((L.comapSubalgebraHom P').comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialSubalgebra_le_comapSubalgebra h i₁ ha)).toRingHom).toAlgebra
  letI i3 : Algebra P' A'' := (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra_le_simplexChartAlgebra h i₁)).toRingHom.toAlgebra
  haveI hE' : Algebra.Etale P0 A' := hE
  let j : A' →+* A'' :=
    { toFun := fun w => ⟨L.incl w, Algebra.subset_adjoin (Or.inl ⟨w, w.2, rfl⟩)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun _ _ => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ => Subtype.ext (by simp) }
  obtain ⟨χ, hχ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_tensorProduct_algHom_tmul (P0 := P0) (LeftFactor := A') (P1 := P') (A2 := A'') j (fun z => Subtype.ext rfl)
  have hs' : ∀ z ∈ A'', ∃ b, (χ b : K) = z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨w, hw, rfl⟩ | ⟨q, hq, rfl⟩
      · exact ⟨1 ⊗ₜ ⟨w, hw⟩, by rw [hχ, map_one, one_mul]; rfl⟩
      · exact ⟨(⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))⟩ : P') ⊗ₜ 1, by rw [hχ, map_one, mul_one]; rfl⟩
    | algebraMap r => exact ⟨algebraMap g.vE.integer P' r ⊗ₜ 1, by rw [hχ, map_one, mul_one]; rfl⟩
    | add z w _ _ hz hw =>
      obtain ⟨b1, rfl⟩ := hz
      obtain ⟨b2, rfl⟩ := hw
      exact ⟨b1 + b2, by rw [map_add]; rfl⟩
    | mul z w _ _ hz hw =>
      obtain ⟨b1, rfl⟩ := hz
      obtain ⟨b2, rfl⟩ := hw
      exact ⟨b1 * b2, by rw [map_mul]; rfl⟩
  have hs : Function.Surjective χ := fun z => by
    obtain ⟨b, hb⟩ := hs' z z.2
    exact ⟨b, Subtype.ext hb⟩
  haveI hIC : IsIntegrallyClosed P' :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebraIsIntegrallyClosed_of_perfectBaseField g.Eb (vk := g.vE) K _ _ _ _ _ _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isOMonoid_simplexMonoid L.toDiscretelyValuedSubfield a i₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.logMonomialsLinearIndependent_complementCoordinates h i₁ ha _)
  haveI hFT : Algebra.FiniteType g.vE.integer P' := (Subalgebra.fg_iff_finiteType _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.simplexPolynomialAlgebra_fg hM1 L x a i₁ y W)
  haveI hEB : Algebra.Etale P' (P' ⊗[P0] A') := inferInstance
  haveI hU : Algebra.FormallyUnramified P' A'' := Algebra.FormallyUnramified.of_surjective χ hs
  haveI hF2 : Algebra.FiniteType P' A'' := Algebra.FiniteType.of_surjective χ hs
  have hinj : Function.Injective (algebraMap P' A'') := fun z w hzw =>
    Subtype.ext (congrArg (fun t : A'' => (t : K)) hzw)
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective g.vE P' A'' hinj hU, ?_⟩
  intro z hz
  let vK : A'' →ₐ[P'] K := { toRingHom := A''.val.toRingHom, commutes' := fun _ => rfl }
  let χK : P' ⊗[P0] A' →ₐ[P'] K := vK.comp χ
  have hχK : ∀ b, χK b = (χ b : K) := fun _ => rfl
  have hrange : ∀ t : K, t ∈ χK.range ↔ t ∈ A'' := fun t =>
    ⟨by rintro ⟨b, rfl⟩; exact (χ b).2, fun ht => by obtain ⟨b, hb⟩ := hs' t ht; exact ⟨b, hb⟩⟩
  let ψ : A'' →+* χK.range :=
    { toFun := fun t => ⟨t, (hrange _).2 t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hz' : IsIntegral χK.range z := by
    obtain ⟨p, hm, hp⟩ := hz
    refine ⟨p.map ψ, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp
  refine (hrange z).1 (Desingularization.SemistableReduction.LevelSubrings.mem_algHom_range_of_isIntegral_of_etale χK (fun z w hzw => Subtype.ext hzw) ?_ z hz')
  intro t
  obtain ⟨u, hu, w, hw, hw0, rfl⟩ := hfrac t
  obtain ⟨b1, hb1⟩ := hs' u hu
  obtain ⟨b2, hb2⟩ := hs' w hw
  exact ⟨b1, b2, by rw [hχK, hb2]; exact hw0, by rw [hχK, hχK, hb1, hb2]⟩
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
