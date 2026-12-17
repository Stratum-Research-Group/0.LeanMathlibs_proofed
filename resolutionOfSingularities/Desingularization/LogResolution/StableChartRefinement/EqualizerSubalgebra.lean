import Desingularization.LogResolution.StableChartRefinement.UnitBallRelation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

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

theorem mem_equalizerSubalgebra_of_centerSubalgebra {S : Subalgebra k Ω} (hB : B = centerSubalgebra (normValuation Ω) S) (hS : S ≤ equalizerSubalgebra π π') :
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
    exact inv_mem_centerSubalgebra (le_centerSubalgebra S hh) h1
  refine mem_equalizerSubalgebra_of_mul_mem π π' hz (hS hh) ?_ (fun hg' => map_ne_zero_of_inv_mem π ⟨h, hg'⟩ hinv hh0)
  rw [div_mul_cancel₀ g hh0]
  exact hS hg
end

theorem centerRing_chart_le_centerSubalgebraAdjoin (Z : GaussExtension Y) : Z.R₁.R ≤ centerSubalgebraSupAdjoin Z.R₁ a := le_trans le_sup_left (le_centerSubalgebra _)
theorem centerRing_firstChart_le_centerSubalgebraAdjoin (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := le_trans le_sup_left (le_centerSubalgebra _)
theorem apply_mem_centerSubalgebraAdjoin {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (i : Fin N) : a i ∈ centerSubalgebraSupAdjoin C a :=
  le_centerSubalgebra _ ((le_sup_right (a := C.R) (b := Algebra.adjoin k (Set.range a)))
    (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem gaussVariable_mem_adjoinTuple (Z : GaussExtension Y) : Y.u ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))
theorem gaussVars_mem_adjoinTuple (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_right : _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
theorem le_adjoinTuple_gaussVariable_gaussVars (Z : GaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  le_trans (le_sup_left : K ≤ adjoinTuple K ![Y.u]) le_sup_left

theorem extendedPoint_gaussVariable (Z : GaussExtension Y) : Z.Qb ⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩ = Y.u := by
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  rw [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl]
  exact Y.Q_u _ rfl

theorem variables_zero (Z : GaussExtension Y) : allGaussVars Z 0 = Y.u := by simp [allGaussVars]
theorem variables_succ (Z : GaussExtension Y) (i : Fin Z.m) : allGaussVars Z i.succ = Z.b i := by simp [allGaussVars]

abbrev denominatorRing (Z : GaussExtension Y) : Subalgebra k Ω :=
  ((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb

theorem denominatorRing_le_equalizerSubalgebra (Z : GaussExtension Y) (π π' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (P : Point Z) (h : LiesOver Z π P) (h' : LiesOver Z π' P) :
    denominatorRing Z ≤ equalizerSubalgebra π π' := by
  set F := adjoinTuple (adjoinTuple K ![Y.u]) Z.b
  have hD : ∀ f : F, (f : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) →
      Z.Qb f ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun f hf => centerRing_chart_le_centerSubalgebraAdjoin Z (Z.den.1 ⟨f, hf, rfl⟩)
  set T : Subalgebra k Ω := ((equalizerSubalgebra π π').comap Z.Qb).map F.val
  have hT : Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) ≤ T := by
    refine sup_le (fun g hg => ?_) (Algebra.adjoin_le ?_)
    · have gK : g ∈ K := Z.hA₁.1.le_toSubalgebra hg
      have gF : g ∈ F := le_adjoinTuple_gaussVariable_gaussVars Z gK
      refine ⟨⟨g, gF⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ (le_sup_left (a := Z.A₁) hg), ?_⟩, rfl⟩
      have hC : g ∈ X.C₁.R := by
        show g ∈ (X.C₁.R : Set Ω)
        rw [Z.hA₁.2]
        exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩
      have e1 := h.1.1 ⟨g, gF⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩ ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      have e2 := h'.1.1 ⟨g, gF⟩ ⟨g, centerRing_firstChart_le_centerSubalgebraAdjoin X hC⟩ ⟨_, hD _ (le_sup_left (a := Z.A₁) hg)⟩ hC rfl rfl
      exact e1.symm.trans e2
    · rintro z (rfl | ⟨i, rfl⟩)
      · have hm : Y.u ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) :=
          (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
            (Algebra.subset_adjoin (Set.mem_insert _ _))
        refine ⟨⟨Y.u, gaussVariable_mem_adjoinTuple Z⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ hm, ?_⟩, rfl⟩
        have hv : (⟨_, hD ⟨_, gaussVariable_mem_adjoinTuple Z⟩ hm⟩ : centerSubalgebraSupAdjoin Z.R₁ a).1 = allGaussVars Z 0 := by
          rw [variables_zero]
          exact extendedPoint_gaussVariable Z
        exact (h.2 0 _ hv).trans (h'.2 0 _ hv).symm
      · have hm : Z.b i ∈ Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b)) :=
          (le_sup_right (a := Z.A₁) (b := Algebra.adjoin k (insert Y.u (Set.range Z.b))))
            (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
        refine ⟨⟨Z.b i, gaussVars_mem_adjoinTuple Z i⟩, (mem_equalizerSubalgebra π π').2 ⟨hD _ hm, ?_⟩, rfl⟩
        have hv : (⟨_, hD ⟨_, gaussVars_mem_adjoinTuple Z i⟩ hm⟩ : centerSubalgebraSupAdjoin Z.R₁ a).1 = allGaussVars Z i.succ := by
          rw [variables_succ]
          exact Z.Qb_b i _ rfl
        exact (h.2 _ _ hv).trans (h'.2 _ _ hv).symm
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨f', hf', hff⟩ := hT hf
  have : f' = f := Subtype.ext hff
  subst this
  exact hf'

theorem inv_mem_centerSubalgebraAdjoin {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) : ∀ e ∈ C.R, ‖e‖ = 1 → e⁻¹ ∈ centerSubalgebraSupAdjoin C a := by
  intro e he h1
  have hw : normValuation Ω e = 1 := by
    rw [normValuation_apply]
    ext
    simpa using h1
  exact inv_mem_centerSubalgebra (le_centerSubalgebra _ ((le_sup_left (a := C.R) (b := Algebra.adjoin k (Set.range a))) he)) hw

theorem eq_of_liesOver (Z : GaussExtension Y) (π π' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)
    (hπ : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = Z.R₁.x i → ‖π f‖ = ‖Z.R₁.x i‖) (P : Point Z)
    (h : LiesOver Z π P) (h' : LiesOver Z π' P) : π = π' := by
  have hDl := denominatorRing_le_equalizerSubalgebra Z π π' P h h'
  have hR : Z.R₁.R ≤ equalizerSubalgebra π π' := by
    intro f hf
    obtain ⟨b', hb'D, hm, hfb⟩ := Z.den.2 f hf
    exact mem_equalizerSubalgebra_of_mul_mem π π' (centerRing_chart_le_centerSubalgebraAdjoin Z hf) (hDl hb'D) (hDl hfb)
      (fun hg' => map_ne_zero_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π hπ ⟨b', hg'⟩ hm)
  have ha : Algebra.adjoin k (Set.range a) ≤ equalizerSubalgebra π π' := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine (mem_equalizerSubalgebra π π').2 ⟨apply_mem_centerSubalgebraAdjoin Z.R₁ i, ?_⟩
    exact (h.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl).symm.trans
      (h'.1.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl)
  have hall := mem_equalizerSubalgebra_of_centerSubalgebra π π' rfl (sup_le hR ha)
  ext z
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra π π').1 (hall z z.2)
  exact e
