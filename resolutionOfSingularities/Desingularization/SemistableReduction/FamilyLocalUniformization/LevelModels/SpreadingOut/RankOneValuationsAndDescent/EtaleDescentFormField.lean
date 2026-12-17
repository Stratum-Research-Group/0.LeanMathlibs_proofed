import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleCoeffRange
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GeneratedSubring
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RingHomLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def inclusionHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A₀ : Subalgebra g.vE.integer K) (B₁ : Subalgebra kk L.formField) (hle : B₁ ≤ L.comapSubalgebra A₀) : B₁ →+* A₀ :=
  (L.comapSubalgebraHom A₀).comp (Subalgebra.inclusion hle).toRingHom

theorem coe_inclusionHom_apply (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A₀ : Subalgebra g.vE.integer K) (B₁ : Subalgebra kk L.formField) (hle : B₁ ≤ L.comapSubalgebra A₀) (r : B₁) :
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle r : A₀) : K) = L.incl r := rfl

theorem inclusionHom_injective (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A₀ : Subalgebra g.vE.integer K) (B₁ : Subalgebra kk L.formField) (hle : B₁ ≤ L.comapSubalgebra A₀) :
    Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) := fun _ _ hab =>
  Subtype.ext (L.incl.injective (congrArg (fun z : A₀ => (z : K)) hab))

theorem algebraMap_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (c : kk) : algebraMap kk L.formField c ∈ L.subfieldIntegers :=
  ⟨algebraMap kk g.Eb c, L.E.algebraMap_mem c, g.valuation_algebraMap_le_one c, L.compat c⟩

def generatorSet (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B₁ : Subalgebra kk L.formField) (s₀ : Finset K) : Set L.formField :=
  {y | y ∈ L.subfieldIntegers ∧ y ∈ B₁} ∪ {y | L.incl y ∈ s₀}

theorem exists_etale_descent_to_formField (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (A₀ : Subalgebra g.vE.integer K)
    (Bc : Subalgebra g.vE.integer (MvPowerSeries (Fin p.N) K)) (s t : MvPolynomial (Fin p.N) A₀ →+* Bc)
    (hsX : ∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i)
    (htX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i)
    (hsC : ∀ a : A₀, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K))
    (htC : ∀ a : A₀, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a) (hsE : s.Etale) (htE : t.Etale)
    (hco : ∀ b ∈ Bc, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A₀ : Set K) b) (s₀ : Finset K) (hs₀A : ∀ x ∈ s₀, x ∈ A₀) :
    ∃ (F : Finset K) (Y : Set Bc), (∀ x ∈ s₀, x ∈ F) ∧ (∀ x ∈ F, x ∈ A₀) ∧ Subring.closure (Set.range s ∪ Y) = ⊤ ∧
      ∀ (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B₁ : Subalgebra kk L.formField) (hle : B₁ ≤ L.comapSubalgebra A₀), (∀ x ∈ F, ∃ r ∈ B₁, L.incl r = x) →
        (∀ r ∈ B₁, r ∈ Algebra.adjoin kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.generatorSet L B₁ s₀)) →
        ∃ (s₁ t₁ : MvPolynomial (Fin p.N) B₁ →+* Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.generatedSubring s Y (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle))), s₁.Etale ∧ t₁.Etale ∧
          (∀ q, (s₁ q : Bc) = s (MvPolynomial.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) q)) ∧
          (∀ q, (t₁ q : Bc) = t (MvPolynomial.map (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle) q)) ∧
          ∀ (w : Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.generatedSubring s Y (Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle))) (d : Fin p.N →₀ ℕ),
            ∃ r ∈ B₁, L.incl r = coeff d ((w : Bc) : MvPowerSeries (Fin p.N) K) := by
  classical
  obtain ⟨Sg, Y, hSg, hY, htop, hdesc⟩ := Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.exists_etale_descent_pair_of_map_X_eq s t hsE htE
    (fun i => Subtype.ext (by rw [htX, hsX])) (s₀.subtype (· ∈ A₀))
  refine ⟨s₀ ∪ hSg.toFinset.image (fun a : A₀ => (a : K)) ∪
    hY.toFinset.image (fun y : Bc => constantCoeff (y : MvPowerSeries (Fin p.N) K)), Y,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx), ?_, htop, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hx with hx | hx
      · exact hs₀A x hx
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx
        exact a.2
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hx
      have := hco y y.2 0
      rwa [coeff_zero_eq_constantCoeff_apply] at this
  intro L B₁ hle hF hgen
  set ι := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom L A₀ B₁ hle with hι
  have hιi := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.inclusionHom_injective L A₀ B₁ hle
  have hs₀B : ∀ y, L.incl y ∈ s₀ → y ∈ B₁ := by
    intro y hy
    obtain ⟨r, hr, hry⟩ := hF _ (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
    rwa [← L.incl.injective hry]
  have hsub : Algebra.adjoin kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.generatorSet L B₁ s₀) ≤ B₁ := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · exact hy.2
    · exact hs₀B y hy
  have hSgι : Sg ⊆ Set.range ι := by
    intro a ha
    obtain ⟨r, hr, hra⟩ := hF (a : K) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨a, hSg.mem_toFinset.mpr ha, rfl⟩)))
    exact ⟨⟨r, hr⟩, Subtype.ext hra⟩
  let Z : Set A₀ := {a | ∃ y ∈ L.subfieldIntegers, y ∈ B₁ ∧ (a : K) = L.incl y}
  have hZ : ∀ a ∈ Z, t (MvPolynomial.C a) = s (MvPolynomial.C a) := by
    rintro a ⟨y, ⟨x, -, -, hx⟩, -, hay⟩
    apply Subtype.ext
    rw [htC, hsC, hay, hx, p.τ.commutes, MvPowerSeries.algebraMap_apply]
  have hrange : ι.range = Subring.closure (Z ∪ ((s₀.subtype (· ∈ A₀) : Finset A₀) : Set A₀)) := by
    apply le_antisymm
    · rintro _ ⟨r, rfl⟩
      obtain ⟨y, hy⟩ := r
      have hy' := hgen y hy
      revert hy
      refine Algebra.adjoin_induction (p := fun y _ => ∀ hy : y ∈ B₁, ι ⟨y, hy⟩ ∈
        Subring.closure (Z ∪ ((s₀.subtype (· ∈ A₀) : Finset A₀) : Set A₀))) ?_ ?_ ?_ ?_ hy'
      · rintro y (hyO | hys) hy
        · exact Subring.subset_closure (Or.inl ⟨y, hyO.1, hy, rfl⟩)
        · exact Subring.subset_closure (Or.inr (Finset.mem_coe.2 (Finset.mem_subtype.2 hys)))
      · intro c hy
        exact Subring.subset_closure (Or.inl ⟨_, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.algebraMap_mem_subfieldIntegers L c, hy, rfl⟩)
      · intro x y hx' hy' ihx ihy hxy
        have := add_mem (ihx (hsub hx')) (ihy (hsub hy'))
        rwa [← map_add] at this
      · intro x y hx' hy' ihx ihy hxy
        have := mul_mem (ihx (hsub hx')) (ihy (hsub hy'))
        rwa [← map_mul] at this
    · rw [Subring.closure_le]
      rintro a (⟨y, -, hyB, hay⟩ | ha)
      · exact ⟨⟨y, hyB⟩, Subtype.ext hay.symm⟩
      · have ha' : (a : K) ∈ s₀ := Finset.mem_subtype.1 (Finset.mem_coe.1 ha)
        obtain ⟨r, hr, hra⟩ := hF _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha'))
        exact ⟨⟨r, hr⟩, Subtype.ext hra⟩
  obtain ⟨s₁, t₁, hs₁E, ht₁E, hs₁, ht₁⟩ := hdesc B₁ ι hιi hSgι ⟨Z, hZ, hrange⟩
  refine ⟨s₁, t₁, hs₁E, ht₁E, hs₁, ht₁, ?_⟩
  let ιK : B₁ →+* K := L.incl.comp B₁.val.toRingHom
  have hιK : Function.Injective ιK := L.incl.injective.comp Subtype.val_injective
  let φ : Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.generatedSubring s Y (Set.range ι) →+* MvPowerSeries (Fin p.N) K := Bc.val.toRingHom.comp (Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.generatedSubring s Y (Set.range ι)).subtype
  have hφ : ∀ q : MvPolynomial (Fin p.N) B₁, φ (s₁ q) = MvPowerSeries.map ιK (q : MvPowerSeries (Fin p.N) B₁) := by
    intro q
    show ((s₁ q : Bc) : MvPowerSeries (Fin p.N) K) = _
    rw [hs₁]
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.map_C, hsC, MvPolynomial.coe_C, MvPowerSeries.map_C]; rfl
    | add q q' hq hq' => rw [RingHom.map_add, RingHom.map_add, MvPolynomial.coe_add, RingHom.map_add, ← hq, ← hq']; rfl
    | mul_X q j hq =>
      rw [map_mul, map_mul, MvPolynomial.coe_mul, map_mul, ← hq, MvPolynomial.map_X, MvPolynomial.coe_X, MvPowerSeries.map_X, ← hsX j]
      rfl
  have hc : ∀ w, (constantCoeff.comp φ) w ∈ Set.range ιK := by
    intro w
    have hle' : Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.generatedSubring s Y (Set.range ι) ≤ ιK.range.comap ((constantCoeff (σ := Fin p.N) (R := K)).comp Bc.val.toRingHom) := by
      refine Subring.closure_le.mpr ?_
      rintro _ (⟨_, ⟨r, rfl⟩, rfl⟩ | ⟨j, rfl⟩ | hy)
      · refine ⟨r, ?_⟩
        show L.incl r = constantCoeff ((s (MvPolynomial.C (ι r)) : Bc) : MvPowerSeries (Fin p.N) K)
        rw [hsC]; simp [hι, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.coe_inclusionHom_apply]
      · refine ⟨0, ?_⟩
        show ιK 0 = constantCoeff ((s (MvPolynomial.X j) : Bc) : MvPowerSeries (Fin p.N) K)
        rw [hsX]; simp
      · rename_i y
        obtain ⟨r, hr, hry⟩ := hF _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hY.mem_toFinset.mpr hy, rfl⟩))
        exact ⟨⟨r, hr⟩, hry⟩
    exact hle' w.2
  obtain ⟨c₀, hc₀⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift.exists_ringHom_lift_of_mem_range ιK hιK _ hc
  intro w d
  obtain ⟨r, hr⟩ := Desingularization.SemistableReduction.LevelSubrings.EtaleChartLift.coeff_mem_range_of_etale ιK hιK s₁ hs₁E φ hφ c₀ (fun z => (hc₀ z).symm) w d
  exact ⟨r, r.2, hr⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EtaleChartLift
