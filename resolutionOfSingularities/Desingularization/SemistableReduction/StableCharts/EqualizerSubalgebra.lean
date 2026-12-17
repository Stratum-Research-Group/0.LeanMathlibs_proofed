import Desingularization.SemistableReduction.StableCharts.CenteredPointsInUnitBall
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

section
variable {B : Subalgebra k Ω} (π π' : B →ₐ[k] Ω)

def equalizerSubalgebra : Subalgebra k Ω := (AlgHom.equalizer π π').map B.val

theorem mem_equalizerSubalgebra {z : Ω} : z ∈ equalizerSubalgebra π π' ↔ ∃ hz : z ∈ B, π ⟨z, hz⟩ = π' ⟨z, hz⟩ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hz, h⟩
    exact ⟨⟨z, hz⟩, h, rfl⟩

theorem mem_equalizerSubalgebra_of_mul_mem {f g : Ω} (hf : f ∈ B) (hg : g ∈ equalizerSubalgebra π π') (hfg : f * g ∈ equalizerSubalgebra π π')
    (hne : ∀ hg' : g ∈ B, π ⟨g, hg'⟩ ≠ 0) : f ∈ equalizerSubalgebra π π' := by
  obtain ⟨hgB, hg⟩ := (mem_equalizerSubalgebra π π').1 hg
  obtain ⟨hfgB, hfg⟩ := (mem_equalizerSubalgebra π π').1 hfg
  refine (mem_equalizerSubalgebra π π').2 ⟨hf, ?_⟩
  have e : (⟨f * g, hfgB⟩ : B) = ⟨f, hf⟩ * ⟨g, hgB⟩ := rfl
  rw [e, map_mul, map_mul, ← hg] at hfg
  exact mul_right_cancel₀ (hne hgB) hfg

theorem mem_equalizerSubalgebra_of_eq_centerSubalgebra {S : Subalgebra k Ω} (hB : B = localizationAtCenterSubalgebra (normValuation Ω) S) (hS : S ≤ equalizerSubalgebra π π') :
    ∀ z ∈ B, z ∈ equalizerSubalgebra π π' := by
  intro z hz
  have hz' := hz
  rw [hB] at hz'
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz'
  have hh1 : ‖h‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) h1
    simpa [normValuation_apply] using this
  have hh0 : h ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hh1
    exact zero_ne_one hh1
  have hinv : h⁻¹ ∈ B := by
    rw [hB]
    exact inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra S hh) h1
  refine mem_equalizerSubalgebra_of_mul_mem π π' hz (hS hh) ?_ (fun hg' => apply_ne_zero_of_inv_mem π ⟨h, hg'⟩ hinv hh0)
  rw [div_mul_cancel₀ g hh0]
  exact hS hg
end

theorem chart_le_productChartRing (Z : LaterGaussExtension Y) : Z.R₁.R ≤ productChartRing Z.R₁ a := le_trans le_sup_left (le_localizationAtCenterSubalgebra _)
theorem firstChart_le_productChartRing (X : ChartTowerData p K a FF ℓA) : X.C₁.R ≤ productChartRing X.C₁ a := le_trans le_sup_left (le_localizationAtCenterSubalgebra _)
theorem tuple_mem_productChartRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (i : Fin N) : a i ∈ productChartRing C a :=
  le_localizationAtCenterSubalgebra _ ((le_sup_right (a := C.R) (b := Algebra.adjoin k (Set.range a)))
    (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem parameter_mem_adjoinTuple (Z : LaterGaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))
theorem gaussVariables_mem_adjoinTuple (Z : LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
theorem le_adjoinTuple_gaussVariables (Z : LaterGaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  le_trans (le_sup_left : K ≤ adjoinTuple K ![Y.u]) le_sup_left

theorem extendedEmbedding_parameter (Z : LaterGaussExtension Y) : Z.Qb ⟨Y.u, parameter_mem_adjoinTuple Z⟩ = Y.u := by
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  rw [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl]
  exact Y.Q_u _ rfl

theorem variables_zero (Z : LaterGaussExtension Y) : parameterAndGaussVariables Z 0 = Y.u := by simp [parameterAndGaussVariables]
theorem variables_succ (Z : LaterGaussExtension Y) (i : Fin Z.m) : parameterAndGaussVariables Z i.succ = Z.b i := by simp [parameterAndGaussVariables]

abbrev denominatorRing (Z : LaterGaussExtension Y) : Subalgebra k Ω :=
  ((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb

theorem denominatorRing_le_equalizerSubalgebra (Z : LaterGaussExtension Y) (π π' : productChartRing Z.R₁ a →ₐ[k] Ω) (P : Point Z) (h : LiesOver Z π P) (h' : LiesOver Z π' P) :
    denominatorRing Z ≤ equalizerSubalgebra π π' := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ productChartRing Z.R₁ a := fun f hf => chart_le_productChartRing Z (Z.den.1 ⟨f, hf, rfl⟩)
  set T : Subalgebra k Ω := ((equalizerSubalgebra π π').comap Z.Qb).map F.val
  have hT : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ T := by
    refine sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)
    · have gK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
      have gF : g ∈ F := le_adjoinTuple_gaussVariables Z gK
      refine ⟨⟨g, gF⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ (le_sup_left (a := Z.A₁) hg), ?_⟩, rfl⟩
      have hC : g ∈ X.C₁.R := by
        show g ∈ (X.C₁.R : Set Ω)
        rw [Z.hA₁.2]
        exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩
      have e1 := h.1.1 ⟨g, gF⟩ ⟨g, firstChart_le_productChartRing X hC⟩ ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      have e2 := h'.1.1 ⟨g, gF⟩ ⟨g, firstChart_le_productChartRing X hC⟩ ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      exact e1.symm.trans e2
    · rintro z (rfl | ⟨i, rfl⟩)
      · have hm : Y.u ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) :=
          (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
            (Algebra.subset_adjoin (Set.mem_insert _ _))
        refine ⟨⟨Y.u, parameter_mem_adjoinTuple Z⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ hm, ?_⟩, rfl⟩
        have hv : (⟨_, hD ⟨_, parameter_mem_adjoinTuple Z⟩ hm⟩ : productChartRing Z.R₁ a).1 = parameterAndGaussVariables Z 0 := by
          rw [variables_zero]
          exact extendedEmbedding_parameter Z
        exact (h.2 0 _ hv).trans (h'.2 0 _ hv).symm
      · have hm : Z.b i ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) :=
          (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
            (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
        refine ⟨⟨Z.b i, gaussVariables_mem_adjoinTuple Z i⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ hm, ?_⟩, rfl⟩
        have hv : (⟨_, hD ⟨_, gaussVariables_mem_adjoinTuple Z i⟩ hm⟩ : productChartRing Z.R₁ a).1 = parameterAndGaussVariables Z i.succ := by
          rw [variables_succ]
          exact Z.Qb_b i _ rfl
        exact (h.2 _ _ hv).trans (h'.2 _ _ hv).symm
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', hff⟩ := hT hf
  have : f' = f := Subtype.ext hff
  subst this
  exact hf'

theorem inv_mem_productChartRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ productChartRing C a := by
  intro e he h1
  have hw : normValuation Ω e = 1 := by
    rw [normValuation_apply]
    ext
    simpa using h1
  exact inv_mem_localizationAtCenterSubalgebra (le_localizationAtCenterSubalgebra _ ((le_sup_left (a := C.R) (b := Algebra.adjoin k (Set.range a))) he)) hw

theorem eq_of_liesOver (Z : LaterGaussExtension Y) (π π' : productChartRing Z.R₁ a →ₐ[k] Ω)
    (hπ : ∀ i (f : productChartRing Z.R₁ a), (f : Ω) = Z.R₁.x i → ‖π f‖ = ‖Z.R₁.x i‖) (P : Point Z)
    (h : LiesOver Z π P) (h' : LiesOver Z π' P) : π = π' := by
  have hDl := denominatorRing_le_equalizerSubalgebra Z π π' P h h'
  have hR : Z.R₁.R ≤ equalizerSubalgebra π π' := by
    intro f hf
    obtain ⟨b', hb'D, hm, hfb⟩ := Z.den.2 f hf
    exact mem_equalizerSubalgebra_of_mul_mem π π' (chart_le_productChartRing Z hf) (hDl hb'D) (hDl hfb)
      (fun hg' => apply_ne_zero_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π hπ ⟨b', hg'⟩ hm)
  have ha : Algebra.adjoin k (Set.range a) ≤ equalizerSubalgebra π π' := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine (mem_equalizerSubalgebra π π').2 ⟨tuple_mem_productChartRing Z.R₁ i, ?_⟩
    exact (h.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl).symm.trans
      (h'.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl)
  have hall := mem_equalizerSubalgebra_of_eq_centerSubalgebra π π' rfl (sup_le hR ha)
  ext z
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra π π').1 (hall z z.2)
  exact e

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
