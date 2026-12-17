import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LaurentChartAway
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Field K₂] [Algebra Λ K₁] [Algebra K₁ K₂] [Algebra Λ K₂]
  [IsScalarTower Λ K₁ K₂]

structure AffineCoverData {jj r N m : ℕ} (G : TorusGrading Λ K₁ jj) (A₁ : Subalgebra Λ K₁) (π : IdealSheaf Λ K₁)
    (E : Fin r → Subalgebra Λ K₁) (α : Fin r → ℕ) (B : Fin N → Subalgebra Λ K₁) (x : Fin N → Fin r → K₁)
    (lam : Fin r → K₂) (f : Fin m → K₁) (c : Fin m → Fin N) : Prop where
  chart : IsNormalAffineChart A₁
  dd : IsBoundaryDivisorData G (spec A₁) π E α B x
  ind : AlgebraicIndependent K₁ lam
  top : IntermediateField.adjoin K₁ (Set.range lam) = ⊤
  fmem : ∀ j, f j ∈ A₁
  fne : ∀ j, f j ≠ 0
  fsub : ∀ j, spec (away A₁ (f j)) ⊆ spec (B (c j))
  fcov : ∀ R ∈ spec A₁, ∃ j, IsUnitIn R (f j)

def laurentChartAway {r N m : ℕ} (A₁ : Subalgebra Λ K₁) (x : Fin N → Fin r → K₁) (lam : Fin r → K₂) (f : Fin m → K₁)
    (c : Fin m → Fin N) (j : Fin m) : Subalgebra Λ K₂ :=
  laurentChart (away A₁ (f j)) (torusFiberCoords (x (c j)) lam)

def intersectionChart {r N m : ℕ} (A₁ : Subalgebra Λ K₁) (x : Fin N → Fin r → K₁) (lam : Fin r → K₂) (f : Fin m → K₁)
    (c : Fin m → Fin N) : Subalgebra Λ K₂ := ⨅ j, laurentChartAway A₁ x lam f c j

variable [FaithfulSMul Λ K₁] [FaithfulSMul Λ K₂] {jj r N m : ℕ} {G : TorusGrading Λ K₁ jj} {A₁ : Subalgebra Λ K₁}
  {π : IdealSheaf Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ} {B : Fin N → Subalgebra Λ K₁}
  {x : Fin N → Fin r → K₁} {lam : Fin r → K₂} {f : Fin m → K₁} {c : Fin m → Fin N}

theorem AffineCoverData.isLocalEquationChart (h : AffineCoverData G A₁ π E α B x lam f c) (a : Fin N) : IsLocalEquationChart G (spec A₁) π E α (B a) (x a) :=
  h.dd.2.2.2.1 a

theorem AffineCoverData.coord_ne_zero (h : AffineCoverData G A₁ π E α B x lam f c) (a : Fin N) (i : Fin r) : x a i ≠ 0 :=
  ((h.isLocalEquationChart a).2.2.2.1 i).2.1

theorem le_of_spec_subset (hb : ChartAxioms Λ) {W : Subalgebra Λ K₁} (hW : spec W ⊆ spec A₁) : A₁ ≤ W :=
  fun _ hy => hb.mem_local.2 fun _ hS => le_of_mem_spec (hW hS) hy

theorem isNormalAffineChart_away_and_spec_eq (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (j : Fin m) :
    IsNormalAffineChart (away A₁ (f j)) ∧ spec (away A₁ (f j)) = {R ∈ spec A₁ | IsUnitIn R (f j)} :=
  hb.away_chart h.chart (h.fmem j) (h.fne j)

theorem mem_spec_away_iff (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (j : Fin m) {R : Subalgebra Λ K₁} :
    R ∈ spec (away A₁ (f j)) ↔ R ∈ spec A₁ ∧ IsUnitIn R (f j) := by
  rw [(isNormalAffineChart_away_and_spec_eq hb h j).2]; rfl

theorem isNormalAffineChart_laurentChartAway [IsNoetherianRing Λ] (hb : ChartAxioms Λ) (hL : LaurentChartProperties Λ) (h : AffineCoverData G A₁ π E α B x lam f c)
    (j : Fin m) : IsNormalAffineChart (laurentChartAway A₁ x lam f c j) ∧
      ∀ R' ∈ spec (laurentChartAway A₁ x lam f c j), comapBase R' ∈ spec (away A₁ (f j)) := by
  have H := hL K₁ K₂ r (torusFiberCoords (x (c j)) lam) (away A₁ (f j)) (algebraicIndependent_div_algebraMap h.ind _ (h.coord_ne_zero (c j)))
    (adjoin_range_div_algebraMap_eq_top h.top _ (h.coord_ne_zero (c j))) (isNormalAffineChart_away_and_spec_eq hb h j).1
  exact ⟨H.1, H.2.1⟩

theorem spec_away_away_subset_inter (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (j k : Fin m) :
    spec (away (away A₁ (f j)) (f k)) ⊆ spec (away A₁ (f j)) ∩ spec (away A₁ (f k)) := by
  intro R hR
  rw [(hb.away_chart (isNormalAffineChart_away_and_spec_eq hb h j).1 (le_away _ _ (h.fmem k)) (h.fne k)).2] at hR
  obtain ⟨hR1, hu⟩ := hR
  exact ⟨hR1, (mem_spec_away_iff hb h k).2 ⟨((mem_spec_away_iff hb h j).1 hR1).1, hu⟩⟩

theorem away_laurentChartAway_comm (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (j k : Fin m) :
    away (laurentChartAway A₁ x lam f c j) (algebraMap K₁ K₂ (f k)) = away (laurentChartAway A₁ x lam f c k) (algebraMap K₁ K₂ (f j)) := by
  unfold laurentChartAway
  rw [← laurentChart_away, ← laurentChart_away, away_comm A₁ (f k) (f j)]
  have h1 : spec (away (away A₁ (f j)) (f k)) ⊆ spec (B (c j)) := fun R hR => h.fsub j (spec_away_away_subset_inter hb h j k hR).1
  have h2 : spec (away (away A₁ (f j)) (f k)) ⊆ spec (B (c k)) := fun R hR => h.fsub k (spec_away_away_subset_inter hb h j k hR).2
  exact laurentChart_torusFiberCoords_eq lam (h.coord_ne_zero _) (h.coord_ne_zero _) (div_mem_of_spec_subset hb (h.isLocalEquationChart (c j)) (h.isLocalEquationChart (c k)) h1 h2)
    (div_mem_of_spec_subset hb (h.isLocalEquationChart (c k)) (h.isLocalEquationChart (c j)) h2 h1)

theorem algebraMap_cover_mem_laurentChartAway (h : AffineCoverData G A₁ π E α B x lam f c) (j k : Fin m) :
    algebraMap K₁ K₂ (f k) ∈ laurentChartAway A₁ x lam f c j :=
  algebraMap_mem_laurentChart _ (le_away _ _ (h.fmem k))

theorem algebraMap_cover_ne_zero (h : AffineCoverData G A₁ π E α B x lam f c) (j : Fin m) : algebraMap K₁ K₂ (f j) ≠ 0 :=
  (map_ne_zero _).2 (h.fne j)

theorem mem_intersectionChart_iff {y : K₂} : y ∈ intersectionChart A₁ x lam f c ↔ ∀ j, y ∈ laurentChartAway A₁ x lam f c j := Algebra.mem_iInf

theorem algebraMap_mem_intersectionChart_of_mem {b : K₁} (hb : b ∈ A₁) : algebraMap K₁ K₂ b ∈ intersectionChart A₁ x lam f c :=
  mem_intersectionChart_iff.2 fun _ => algebraMap_mem_laurentChart _ (le_away _ _ hb)

theorem algebraMap_cover_mem_intersectionChart (h : AffineCoverData G A₁ π E α B x lam f c) (j : Fin m) : algebraMap K₁ K₂ (f j) ∈ intersectionChart A₁ x lam f c :=
  algebraMap_mem_intersectionChart_of_mem (h.fmem j)

theorem laurentChartAway_eq_away_intersectionChart (hb : ChartAxioms Λ) (h : AffineCoverData G A₁ π E α B x lam f c) (j : Fin m) :
    laurentChartAway A₁ x lam f c j = away (intersectionChart A₁ x lam f c) (algebraMap K₁ K₂ (f j)) := by
  apply le_antisymm
  · intro y hy
    have hex : ∀ k, ∃ n, algebraMap K₁ K₂ (f j) ^ n * y ∈ laurentChartAway A₁ x lam f c k := fun k =>
      (hb.mem_away (algebraMap_cover_mem_laurentChartAway h k j) (algebraMap_cover_ne_zero h j)).1 (by rw [← away_laurentChartAway_comm hb h j k]; exact le_away _ _ hy)
    choose n hn using hex
    refine (hb.mem_away (algebraMap_cover_mem_intersectionChart h j) (algebraMap_cover_ne_zero h j)).2 ⟨Finset.univ.sup n, mem_intersectionChart_iff.2 fun k => ?_⟩
    have hle : n k ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ k)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
    exact mul_mem (pow_mem (algebraMap_cover_mem_laurentChartAway h k j) _) (hn k)
  · refine away_le (iInf_le _ j) ?_
    rw [← map_inv₀]
    exact algebraMap_mem_laurentChart _ (inv_mem_away _ _)
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
