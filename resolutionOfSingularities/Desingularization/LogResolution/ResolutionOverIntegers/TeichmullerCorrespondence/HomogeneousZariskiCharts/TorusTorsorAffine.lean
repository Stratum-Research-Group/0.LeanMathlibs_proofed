import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LaurentChartSpec
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian
universe u

section
variable {Λ K₁ : Type u} [CommRing Λ] [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] {jj r N : ℕ}
  {G : TorusGrading Λ K₁ jj} {A₁ : Subalgebra Λ K₁} {π : IdealSheaf Λ K₁} {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ}
  {B : Fin N → Subalgebra Λ K₁} {x : Fin N → Fin r → K₁}

theorem exists_finite_away_cover (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hA : IsNormalAffineChart A₁) (hdd : IsBoundaryDivisorData G (spec A₁) π E α B x) :
    ∃ (m : ℕ) (f : Fin m → K₁) (c : Fin m → Fin N), (∀ j, f j ∈ A₁) ∧ (∀ j, f j ≠ 0) ∧
      (∀ j, spec (away A₁ (f j)) ⊆ spec (B (c j))) ∧ ∀ R ∈ spec A₁, ∃ j, IsUnitIn R (f j) := by
  let T : Set K₁ := {g | g ∈ A₁ ∧ g ≠ 0 ∧ ∃ a, spec (away A₁ g) ⊆ spec (B a)}
  obtain ⟨T', hT'T, hT'fin, hcov⟩ := hb.qc hA (fun g hg => hg.1 : T ⊆ A₁)
  have hex : ∀ R ∈ spec A₁, ∃ g ∈ T, IsUnitIn R g := by
    intro R hR
    obtain ⟨a, ha⟩ := hdd.2.2.2.2 R hR
    have hopen : IsOpenSubspace (spec (B a)) (spec A₁) :=
      ⟨(hdd.2.2.2.1 a).2.2.1, fun R' hR' => ⟨B a, (hdd.2.2.2.1 a).1, hR', subset_rfl⟩⟩
    obtain ⟨g, hg, hgu, hsub⟩ := hv.basis hopen ha hA hR
    exact ⟨g, ⟨hg, hgu.2.1, a, hsub⟩, hgu⟩
  let s := hT'fin.toFinset
  have hmem : ∀ j : Fin s.card, ((s.equivFin.symm j : K₁)) ∈ T := fun j =>
    hT'T (hT'fin.mem_toFinset.1 (s.equivFin.symm j).2)
  refine ⟨s.card, fun j => (s.equivFin.symm j : K₁), fun j => (hmem j).2.2.choose, fun j => (hmem j).1,
    fun j => (hmem j).2.1, fun j => (hmem j).2.2.choose_spec, ?_⟩
  intro R hR
  obtain ⟨g, hg, hgu⟩ := hcov R hR (hex R hR)
  refine ⟨s.equivFin ⟨g, hT'fin.mem_toFinset.2 hg⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hgu
end

theorem torusTorsorIsAffine_of_laurentChartProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hL : LaurentChartProperties Λ) : TorusTorsorIsAffine Λ := by
  intro K₁ _ _ _ K₂ _ _ _ _ _ jj r N G A₁ π E α B x lam hA hdd hind htop
  have hb := chartAxioms_of_isNoetherianRing Λ
  have hv := varietyProperties_of_gradingProperties Λ hb (gradingProperties_of_chartAxioms Λ hb)
  obtain ⟨m, f, c, hfm, hfne, hfsub, hfcov⟩ := exists_finite_away_cover hb hv hA hdd
  have h : AffineCoverData G A₁ π E α B x lam f c := ⟨hA, hdd, hind, htop, hfm, hfne, hfsub, hfcov⟩
  refine ⟨intersectionChart A₁ x lam f c, isNormalAffineChart_intersectionChart hb hL h, ?_, fun B' x' hB' => spec_laurentChart_eq hb hv hL h hB'⟩
  ext R
  constructor
  · intro hR
    obtain ⟨j, hRj⟩ := (mem_spec_intersectionChart_iff hb hL h).1 hR
    have hDA : comapBase R ∈ spec A₁ := ((mem_spec_away_iff hb h j).1 ((isNormalAffineChart_laurentChartAway hb hL h j).2 R hRj)).1
    obtain ⟨a, ha⟩ := hdd.2.2.2.2 _ hDA
    refine Set.mem_iUnion.2 ⟨a, ?_⟩
    rw [spec_laurentChart_eq hb hv hL h (h.isLocalEquationChart a)]
    exact ⟨hR, fun b hb' => le_of_mem_spec ha hb'⟩
  · intro hR
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hR
    rw [spec_laurentChart_eq hb hv hL h (h.isLocalEquationChart a)] at ha
    exact ha.1

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine
