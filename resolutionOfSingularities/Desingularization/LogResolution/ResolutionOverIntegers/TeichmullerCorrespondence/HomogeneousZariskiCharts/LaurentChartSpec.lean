import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IntersectionChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] {jj r N m : ℕ} {G : TorusGrading Λ K₁ jj}
  {A₁ : Subalgebra Λ K₁} {π : IdealSheaf Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ} {B : Fin N → Subalgebra Λ K₁}
  {x : Fin N → Fin r → K₁} {lam : Fin r → K₂} {f : Fin m → K₁} {c : Fin m → Fin N}

theorem isUnitIn_algebraMap_of_isUnitIn_comapBase {R : Subalgebra Λ K₂} {g : K₁} (h : IsUnitIn (comapBase R) g) : IsUnitIn R (algebraMap K₁ K₂ g) :=
  ⟨h.1, (map_ne_zero _).2 h.2.1, by rw [← map_inv₀]; exact h.2.2⟩

theorem mem_spec_intersectionChart_of_mem_spec_laurentChart [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c)
    {B' : Subalgebra Λ K₁} {x' : Fin r → K₁} (hB' : IsLocalEquationChart G (spec A₁) π E α B' x') {R : Subalgebra Λ K₂}
    (hR : R ∈ spec (laurentChart B' (torusFiberCoords x' lam))) : R ∈ spec (intersectionChart A₁ x lam f c) := by
  have hx' : ∀ i, x' i ≠ 0 := fun i => (hB'.2.2.2.1 i).2.1
  have hD : comapBase R ∈ spec B' :=
    (hL K₁ K₂ r (torusFiberCoords x' lam) B' (algebraicIndependent_div_algebraMap h.ind _ hx') (adjoin_range_div_algebraMap_eq_top h.top _ hx') hB'.1).2.1 R hR
  have hDA : comapBase R ∈ spec A₁ := hB'.2.2.1 hD
  obtain ⟨j, hj⟩ := h.fcov _ hDA
  have hDj : comapBase R ∈ spec (away A₁ (f j)) := (mem_spec_away_iff hb h j).2 ⟨hDA, hj⟩
  have hDc : comapBase R ∈ spec (B (c j)) := h.fsub j hDj
  obtain ⟨T₀, hT₀⟩ := hB'.1.1
  let T : Set K₁ := (T₀ : Set K₁) ∪ Set.range (fun i => x' i / x (c j) i) ∪ Set.range (fun i => x (c j) i / x' i)
  have hTfin : T.Finite := (T₀.finite_toSet.union (Set.finite_range _)).union (Set.finite_range _)
  have hTsub : T ⊆ (comapBase (K := K₁) R : Set K₁) := by
    rintro t ((ht | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact le_of_mem_spec hD (hT₀ ▸ Algebra.subset_adjoin ht)
    · exact div_mem_of_mem_spec hB' (h.isLocalEquationChart (c j)) hD hDc i
    · exact div_mem_of_mem_spec (h.isLocalEquationChart (c j)) hB' hDc hD i
  obtain ⟨g, hg, hgu, hTg⟩ := hb.spread hDj hTfin hTsub
  have hB'W : B' ≤ away (away A₁ (f j)) g := by
    rw [← hT₀]; exact Algebra.adjoin_le fun t ht => hTg (Or.inl (Or.inl ht))
  have hWD : away (away A₁ (f j)) g ≤ comapBase R := away_le (le_of_mem_spec hDj) hgu.2.2
  have hsc : laurentChart (away (away A₁ (f j)) g) (torusFiberCoords x' lam) =
      laurentChart (away (away A₁ (f j)) g) (torusFiberCoords (x (c j)) lam) :=
    laurentChart_torusFiberCoords_eq lam hx' (h.coord_ne_zero _) (fun i => hTg (Or.inl (Or.inr ⟨i, rfl⟩))) (fun i => hTg (Or.inr ⟨i, rfl⟩))
  have hRL : laurentChart (away (away A₁ (f j)) g) (torusFiberCoords x' lam) ≤ R :=
    laurentChart_le (fun b hb' => hWD hb') (fun i => le_of_mem_spec hR (mem_laurentChart _ _ i))
      (fun i => le_of_mem_spec hR (inv_mem_laurentChart _ _ i))
  have hRL' : laurentChart (away (away A₁ (f j)) g) (torusFiberCoords (x (c j)) lam) ≤ R := by rw [← hsc]; exact hRL
  have hCR : laurentChartAway A₁ x lam f c j ≤ R := (laurentChart_mono (le_away (away A₁ (f j)) g) _).trans hRL'
  have hRC : R ∈ spec (laurentChartAway A₁ x lam f c j) := by
    refine mem_spec_of_le_away hb hR hCR (algebraMap_mem_laurentChart _ hg) (isUnitIn_algebraMap_of_isUnitIn_comapBase hgu) ?_
    calc laurentChart B' (torusFiberCoords x' lam) ≤ laurentChart (away (away A₁ (f j)) g) (torusFiberCoords x' lam) :=
          laurentChart_mono hB'W _
      _ = laurentChart (away (away A₁ (f j)) g) (torusFiberCoords (x (c j)) lam) := hsc
      _ = away (laurentChartAway A₁ x lam f c j) (algebraMap K₁ K₂ g) := laurentChart_away _ _ _
  exact (mem_spec_intersectionChart_iff hb hL h).2 ⟨j, hRC⟩

theorem mem_spec_laurentChart_of_mem_spec_intersectionChart [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hL : LaurentChartProperties Λ)
    (h : AffineCoverData G A₁ π E α B x lam f c) {B' : Subalgebra Λ K₁} {x' : Fin r → K₁}
    (hB' : IsLocalEquationChart G (spec A₁) π E α B' x') {R : Subalgebra Λ K₂} (hR : R ∈ spec (intersectionChart A₁ x lam f c))
    (hup : ∀ b ∈ B', algebraMap K₁ K₂ b ∈ R) : R ∈ spec (laurentChart B' (torusFiberCoords x' lam)) := by
  have hx' : ∀ i, x' i ≠ 0 := fun i => (hB'.2.2.2.1 i).2.1
  obtain ⟨j, hRj⟩ := (mem_spec_intersectionChart_iff hb hL h).1 hR
  have hDj : comapBase R ∈ spec (away A₁ (f j)) := (isNormalAffineChart_laurentChartAway hb hL h j).2 R hRj
  have hDA : comapBase R ∈ spec A₁ := ((mem_spec_away_iff hb h j).1 hDj).1
  have hB'D : B' ≤ comapBase R := fun b hb' => hup b hb'
  have hD : comapBase R ∈ spec B' := hv.chart_mem (hv.spec_var h.chart) hB'.2.2.1 hDA hB'D
  have hDc : comapBase R ∈ spec (B (c j)) := h.fsub j hDj
  let T : Set K₁ := {(f j)⁻¹} ∪ Set.range (fun i => x' i / x (c j) i) ∪ Set.range (fun i => x (c j) i / x' i)
  have hTfin : T.Finite := ((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)
  have hTsub : T ⊆ (comapBase (K := K₁) R : Set K₁) := by
    rintro t ((ht | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rw [Set.mem_singleton_iff] at ht; subst ht; exact le_of_mem_spec hDj (inv_mem_away _ _)
    · exact div_mem_of_mem_spec hB' (h.isLocalEquationChart (c j)) hD hDc i
    · exact div_mem_of_mem_spec (h.isLocalEquationChart (c j)) hB' hDc hD i
  obtain ⟨g, hg, hgu, hTg⟩ := hb.spread hD hTfin hTsub
  have hAW : away A₁ (f j) ≤ away B' g :=
    away_le ((le_of_spec_subset hb hB'.2.2.1).trans (le_away _ _)) (hTg (Or.inl (Or.inl (Set.mem_singleton _))))
  have hWD : away B' g ≤ comapBase R := away_le hB'D hgu.2.2
  have hsc : laurentChart (away B' g) (torusFiberCoords (x (c j)) lam) = laurentChart (away B' g) (torusFiberCoords x' lam) :=
    laurentChart_torusFiberCoords_eq lam (h.coord_ne_zero _) hx' (fun i => hTg (Or.inr ⟨i, rfl⟩)) (fun i => hTg (Or.inl (Or.inr ⟨i, rfl⟩)))
  have hRL : laurentChart (away B' g) (torusFiberCoords (x (c j)) lam) ≤ R :=
    laurentChart_le (fun b hb' => hWD hb') (fun i => le_of_mem_spec hRj (mem_laurentChart _ _ i))
      (fun i => le_of_mem_spec hRj (inv_mem_laurentChart _ _ i))
  have hLR : laurentChart B' (torusFiberCoords x' lam) ≤ R :=
    (laurentChart_mono (le_away B' g) _).trans (by rw [← hsc]; exact hRL)
  refine mem_spec_of_le_away hb hRj hLR (algebraMap_mem_laurentChart _ hg) (isUnitIn_algebraMap_of_isUnitIn_comapBase hgu) ?_
  calc laurentChartAway A₁ x lam f c j ≤ laurentChart (away B' g) (torusFiberCoords (x (c j)) lam) := laurentChart_mono hAW _
    _ = laurentChart (away B' g) (torusFiberCoords x' lam) := hsc
    _ = away (laurentChart B' (torusFiberCoords x' lam)) (algebraMap K₁ K₂ g) := laurentChart_away _ _ _

theorem spec_laurentChart_eq [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hL : LaurentChartProperties Λ)
    (h : AffineCoverData G A₁ π E α B x lam f c) {B' : Subalgebra Λ K₁} {x' : Fin r → K₁}
    (hB' : IsLocalEquationChart G (spec A₁) π E α B' x') :
    spec (laurentChart B' (torusFiberCoords x' lam)) =
      {R | R ∈ spec (intersectionChart A₁ x lam f c) ∧ ∀ b ∈ B', algebraMap K₁ K₂ b ∈ R} := by
  ext R
  exact ⟨fun hR => ⟨mem_spec_intersectionChart_of_mem_spec_laurentChart hb hL h hB' hR, fun b hb' => le_of_mem_spec hR (algebraMap_mem_laurentChart _ hb')⟩,
    fun hR => mem_spec_laurentChart_of_mem_spec_intersectionChart hb hv hL h hB' hR.1 hR.2⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
