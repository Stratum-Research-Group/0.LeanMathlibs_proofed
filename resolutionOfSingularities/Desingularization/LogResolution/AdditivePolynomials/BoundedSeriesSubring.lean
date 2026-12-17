import Desingularization.LogResolution.AdditivePolynomials.CoefficientFieldTaylor
open MvPowerSeries Topology
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.LogResolution.DeckTransformations.UltrametricSetting p η n n' j)

noncomputable abbrev bddSeriesSubring : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesClosure (substBaseSeries T) (taylorBddOfEmbedding T)

noncomputable def generatedClosedSubring : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_generatedClosedSubring : (generatedClosedSubring T : Set P) = T.adjoinRangeClosure := rfl

lemma mem_ambientField_of_mem_generatedClosedSubring {y : P} (hy : y ∈ generatedClosedSubring T) : y ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring :=
    Subring.closure_le.2 (by
      rintro y (hy | ⟨g, rfl⟩)
      · exact T.le₂ hy
      · exact T.L_le g)
  exact Subring.topologicalClosure_minimal _ h1 T.closed hy

noncomputable def substBaseSeriesToSubring : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* bddSeriesSubring T :=
  RingHom.codRestrict (substBaseSeries T) (bddSeriesSubring T) fun c => Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring_le_imagesClosure _ _ (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_left _ _ c)

lemma coe_substBaseSeriesToSubring (c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : (substBaseSeriesToSubring T c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) = substBaseSeries T c := rfl

section
variable (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)
include hTay

lemma taylorBdd_mem_imagesSubring_of_mem_closure {y : P} (hy : y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) :
    ∃ hK : y ∈ T.KK, taylorBdd T ⟨y, hK⟩ ∈ Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBaseSeries T) (taylorBddOfEmbedding T) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, rfl⟩
    · refine ⟨T.le₂ hx, ?_⟩
      have : taylorBdd T ⟨x, T.le₂ hx⟩ = substBaseSeries T (coeffFieldTaylorBdd T hTay ⟨x, hx⟩) := Subtype.ext (by
        rw [coe_taylorBdd, coe_substBaseSeries, coe_coeffFieldTaylorBdd]; exact taylor_eq_subst_coeffFieldTaylorAmbient T hTay ⟨x, hx⟩)
      rw [this]; exact Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_left _ _ _
    · exact ⟨T.L_le g, Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_right _ _ g⟩
  | zero =>
    refine ⟨T.KK.zero_mem, ?_⟩
    have : (⟨0, T.KK.zero_mem⟩ : T.KK) = 0 := rfl
    rw [this, map_zero]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).zero_mem
  | one =>
    refine ⟨T.KK.one_mem, ?_⟩
    have : (⟨1, T.KK.one_mem⟩ : T.KK) = 1 := rfl
    rw [this, map_one]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).one_mem
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨T.KK.add_mem hx1 hy1, ?_⟩
    have : (⟨x + y, T.KK.add_mem hx1 hy1⟩ : T.KK) = ⟨x, hx1⟩ + ⟨y, hy1⟩ := rfl
    rw [this, map_add]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).add_mem hx2 hy2
  | neg x _ hx =>
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨T.KK.neg_mem hx1, ?_⟩
    have : (⟨-x, T.KK.neg_mem hx1⟩ : T.KK) = -⟨x, hx1⟩ := rfl
    rw [this, map_neg]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).neg_mem hx2
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨T.KK.mul_mem hx1 hy1, ?_⟩
    have : (⟨x * y, T.KK.mul_mem hx1 hy1⟩ : T.KK) = ⟨x, hx1⟩ * ⟨y, hy1⟩ := rfl
    rw [this, map_mul]; exact (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring _ _).mul_mem hx2 hy2

lemma taylorBdd_mem_bddSeriesSubring {y : P} (hy : y ∈ generatedClosedSubring T) : taylorBdd T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T hy⟩ ∈ bddSeriesSubring T := by
  show _ ∈ closure (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBaseSeries T) (taylorBddOfEmbedding T) : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hy' : y ∈ closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P) := hy
  obtain ⟨y', hy'1, hd⟩ := Metric.mem_closure_iff.1 hy' ε hε
  obtain ⟨hK, hR⟩ := taylorBdd_mem_imagesSubring_of_mem_closure T hTay hy'1
  refine ⟨_, hR, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc _ ≤ ‖((⟨y, mem_ambientField_of_mem_generatedClosedSubring T hy⟩ - ⟨y', hK⟩ : T.KK) : P)‖ := norm_taylorBdd_le _ _
    _ = dist y y' := (dist_eq_norm _ _).symm
    _ < ε := hd

noncomputable def taylorToSubring : generatedClosedSubring T →+* bddSeriesSubring T where
  toFun y := ⟨taylorBdd T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩, taylorBdd_mem_bddSeriesSubring T hTay y.2⟩
  map_one' := Subtype.ext (map_one (taylorBdd T))
  map_mul' x y := Subtype.ext (map_mul (taylorBdd T) ⟨x, mem_ambientField_of_mem_generatedClosedSubring T x.2⟩ ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩)
  map_zero' := Subtype.ext (map_zero (taylorBdd T))
  map_add' x y := Subtype.ext (map_add (taylorBdd T) ⟨x, mem_ambientField_of_mem_generatedClosedSubring T x.2⟩ ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩)

lemma coe_taylorToSubring (y : generatedClosedSubring T) : (taylorToSubring T hTay y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) = taylorBdd T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩ := rfl

end

def bigIsometricExtensionSelf (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P where
  Q := P
  big := hBig
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma subst_map_subst_baseSeries {τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P}
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (g : P →+* P) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hst : ∀ i, subst τ (map g (T.st i)) = subst T.st (σ i)) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (map g (subst T.st c)) = subst T.st (subst σ (map g c)) := by
  have hs := hasSubst_baseSeries T
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hsσ : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hsg : HasSubst (fun i => map g (T.st i)) := hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, constantCoeff_baseSeries, map_zero]
  rw [map_subst hs, subst_comp_subst_apply hsg hsτ, subst_comp_subst_apply hsσ hs]
  simp only [hst]

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring
