import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorsorLaurentChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem extendWeight_zero (jj r : ℕ) : extendWeight jj r 0 = 0 := by
  funext l; simp [extendWeight]

theorem isLocalEquationChart_away [FaithfulSMul Λ K] (hb : ChartAxioms Λ) {jj r : ℕ} {G : TorusGrading Λ K jj} {X : PointSpace Λ K} {π : IdealSheaf Λ K}
    {E : Fin r → Subalgebra Λ K} {α : Fin r → ℕ} {B : Subalgebra Λ K} {x : Fin r → K}
    (h : IsLocalEquationChart G X π E α B x) {g : K} (hg : g ∈ B) (hg0 : g ≠ 0) (hinv : G.IsHomogeneous (away B g)) :
    IsLocalEquationChart G X π E α (away B g) x := by
  obtain ⟨hc, -, hX, hx, hπ, hE⟩ := h
  have hs := (hb.away_chart hc hg hg0)
  have hsub : spec (away B g) ⊆ spec B := by rw [hs.2]; exact fun R hR => hR.1
  have hle : B ≤ away B g := fun b hb' => Algebra.subset_adjoin (Or.inl hb')
  exact ⟨hs.1, hinv, hsub.trans hX, fun i => ⟨hle (hx i).1, (hx i).2⟩, fun R hR => hπ R (hsub hR),
    fun R hR => hE R (hsub hR)⟩
end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

theorem pullToExtension_eq_spanIn_image [FaithfulSMul Λ K₁] (hv : VarietyProperties Λ) {X : PointSpace Λ K₁} (hX : IsNormalVariety X) (J : IdealSheaf Λ K₁)
    {R' : Subalgebra Λ K₂} (hR : comapBase (K := K₁) R' ∈ X) (hloc : IsLocalSubalgebra (comapBase (K := K₁) R')) {S : Set K₁}
    (hJ : J (comapBase (K := K₁) R') = spanIn (comapBase (K := K₁) R') S) :
    pullToExtension X J R' = spanIn R' (algebraMap K₁ K₂ '' S) := by
  unfold pullToExtension
  rw [setOf_exists_dominates_mem_eq hv hX hR hloc J, hJ]
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    have hf' : f ∈ Submodule.span (comapBase (K := K₁) R') S := hf
    show _ ∈ Submodule.span R' (algebraMap K₁ K₂ '' S)
    clear hf
    induction hf' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
        have : algebraMap K₁ K₂ (c • a) = (⟨algebraMap K₁ K₂ c, c.2⟩ : R') • algebraMap K₁ K₂ a := by
          simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]
        rw [this]; exact Submodule.smul_mem _ _ ha
  · rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact Submodule.subset_span ⟨s, Submodule.subset_span hs, rfl⟩
end

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁]
  [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂]

structure TorsorHypotheses {jj r N : ℕ} (F₁ : EquivariantBoundaryVariety Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (E : Fin r → Subalgebra Λ K₁)
    (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁) (x : Fin N → Fin r → K₁) (lam : Fin r → K₂)
    (AA₀ : Subalgebra Λ K₂) (G₂ : TorusGrading Λ K₂ (jj + r)) : Prop where
  hb : ChartAxioms Λ
  hv : VarietyProperties Λ
  hg : GradingProperties Λ
  hL : LaurentChartProperties Λ
  chart : IsNormalAffineChart A₁
  X₁ : F₁.X = spec A₁
  snc : ∀ R ∈ F₁.X, IsStrictNormalCrossingsPrincipal (pullback F₁.X F₁.π) R
  dd : IsBoundaryDivisorData F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B x
  ind : AlgebraicIndependent K₁ lam
  top : IntermediateField.adjoin K₁ (Set.range lam) = ⊤
  aa : IsNormalAffineChart AA₀
  spec_eq : spec AA₀ = ⋃ a, spec (laurentChart (B a) (torusFiberCoords (x a) lam))
  pre : ∀ (B' : Subalgebra Λ K₁) (x' : Fin r → K₁), IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B' x' →
    spec (laurentChart B' (torusFiberCoords x' lam)) = {R | R ∈ spec AA₀ ∧ ∀ b ∈ B', algebraMap K₁ K₂ b ∈ R}
  g1 : ∀ (l : Fin jj → ℤ) (f : K₁), f ∈ F₁.G.pc l → algebraMap K₁ K₂ f ∈ G₂.pc (extendWeight jj r l)
  g2 : ∀ i, lam i ∈ G₂.pc (torusWeight jj r i)

variable {jj r N : ℕ} {F₁ : EquivariantBoundaryVariety Λ K₁ jj} {A₁ : Subalgebra Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ}
  {B : Fin N → Subalgebra Λ K₁} {x : Fin N → Fin r → K₁} {lam : Fin r → K₂} {AA₀ : Subalgebra Λ K₂}
  {G₂ : TorusGrading Λ K₂ (jj + r)}

namespace TorsorHypotheses
variable (c : TorsorHypotheses F₁ A₁ E α B x lam AA₀ G₂)
include c

theorem torusFiberCoords_ne_zero {x' : Fin r → K₁} (hx : ∀ i, x' i ≠ 0) (i : Fin r) : torusFiberCoords x' lam i ≠ 0 :=
  div_ne_zero (c.ind.ne_zero i) ((map_ne_zero _).2 (hx i))

theorem isNormalAffineChart_laurentChart_of_isLocalEquationChart {B' : Subalgebra Λ K₁} {x' : Fin r → K₁} (h : IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B' x') :
    IsNormalAffineChart (laurentChart B' (torusFiberCoords x' lam)) ∧
    (∀ R' ∈ spec (laurentChart B' (torusFiberCoords x' lam)), comapBase R' ∈ spec B') ∧
    (∀ R ∈ spec B', ∃ R' ∈ spec (laurentChart B' (torusFiberCoords x' lam)), comapBase R' = R) ∧
    ∀ J : IdealSheaf Λ K₁, (∀ R ∈ spec B', IsStrictNormalCrossingsPrincipal J R) →
      ∀ R' ∈ spec (laurentChart B' (torusFiberCoords x' lam)), IsStrictNormalCrossingsPrincipal (pullToExtension (spec B') J) R' :=
  c.hL K₁ K₂ r (torusFiberCoords x' lam) B' (algebraicIndependent_div_algebraMap c.ind x' (fun i => (h.2.2.2.1 i).2.1))
    (adjoin_range_div_algebraMap_eq_top c.top x' (fun i => (h.2.2.2.1 i).2.1)) h.1

theorem isLocalEquationChart (a : Fin N) : IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α (B a) (x a) := c.dd.2.2.2.1 a

theorem exists_mem_spec_laurentChart {R : Subalgebra Λ K₂} (hR : R ∈ spec AA₀) :
    ∃ a, R ∈ spec (laurentChart (B a) (torusFiberCoords (x a) lam)) := by
  rw [c.spec_eq] at hR; exact Set.mem_iUnion.1 hR

theorem spec_laurentChart_subset (a : Fin N) : spec (laurentChart (B a) (torusFiberCoords (x a) lam)) ⊆ spec AA₀ := by
  rw [c.spec_eq]; exact Set.subset_iUnion (fun a => spec (laurentChart (B a) (torusFiberCoords (x a) lam))) a

theorem coord_mem (i : Fin r) : lam i ∈ AA₀ := by
  refine (c.hb.mem_local).2 (fun R hR => ?_)
  obtain ⟨a, ha⟩ := c.exists_mem_spec_laurentChart hR
  have hle := le_of_mem_spec ha
  have hx0 := ((c.isLocalEquationChart a).2.2.2.1 i).2.1
  have : lam i = torusFiberCoords (x a) lam i * algebraMap K₁ K₂ (x a i) := by
    unfold torusFiberCoords; rw [div_mul_cancel₀]; exact (map_ne_zero _).2 hx0
  rw [this]
  exact hle (mul_mem (mem_laurentChart _ _ i) (algebraMap_mem_laurentChart _ ((c.isLocalEquationChart a).2.2.2.1 i).1))

theorem prod_pow_mem : ∏ i, lam i ^ α i ∈ AA₀ :=
  Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (c.coord_mem i) _)

theorem prod_pow_ne_zero : ∏ i, lam i ^ α i ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (c.ind.ne_zero i))

theorem spec_subset_space_of_isLocalEquationChart {B' : Subalgebra Λ K₁} {x' : Fin r → K₁} (h : IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B' x') :
    spec B' ⊆ F₁.X := c.X₁ ▸ h.2.2.1

theorem pullToExtension_pullback_eq_of_mem_laurentChart {B' : Subalgebra Λ K₁} {x' : Fin r → K₁} (h : IsLocalEquationChart F₁.G (spec A₁) (pullback F₁.X F₁.π) E α B' x')
    {X : PointSpace Λ K₁} (hX : IsNormalVariety X) {R : Subalgebra Λ K₂} (hR : R ∈ spec (laurentChart B' (torusFiberCoords x' lam)))
    (hRX : comapBase (K := K₁) R ∈ X) : pullToExtension X (pullback F₁.X F₁.π) R = spanIn R {∏ i, lam i ^ α i} := by
  have htr : comapBase (K := K₁) R ∈ spec B' := (c.isNormalAffineChart_laurentChart_of_isLocalEquationChart h).2.1 R hR
  have hloc : IsLocalSubalgebra (comapBase (K := K₁) R) := (c.hb.spec_iff.1 htr).1
  have hx0 : ∀ i, x' i ≠ 0 := fun i => (h.2.2.2.1 i).2.1
  rw [pullToExtension_eq_spanIn_singleton c.hv hX _ hRX hloc (h.2.2.2.2.1 _ htr), prod_pow_eq_prod_torusFiberCoords_pow_mul lam x' α hx0]
  have hle := le_of_mem_spec hR
  refine (spanIn_unit_mul ?_ ?_ ?_).symm
  · exact hle (Subalgebra.prod_mem _ (fun i _ => Subalgebra.pow_mem _ (mem_laurentChart _ _ i) _))
  · rw [← Finset.prod_inv_distrib]
    exact hle (Subalgebra.prod_mem _ (fun i _ => by
      rw [← inv_pow]; exact Subalgebra.pow_mem _ (inv_mem_laurentChart _ _ i) _))
  · exact Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (c.torusFiberCoords_ne_zero hx0 i))

end TorsorHypotheses
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
