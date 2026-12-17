import Desingularization.SemistableReduction.LevelSubgroups.CoefficientFieldTaylorMap
open MvPowerSeries Topology
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}
  (T : Desingularization.SemistableReduction.AffinoidFrames.TangentSetting p η n n' j)

noncomputable abbrev substTaylorSubring : Subring (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) := Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesClosure (substBounded T) (baseFieldTaylorBounded T)

noncomputable def generatedClosedSubring : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

lemma coe_generatedClosedSubring : (generatedClosedSubring T : Set P) = T.adjoinClosure := rfl

lemma mem_ambientField_of_mem_generatedClosedSubring {y : P} (hy : y ∈ generatedClosedSubring T) : y ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring :=
    Subring.closure_le.2 (by
      rintro y (hy | ⟨g, rfl⟩)
      · exact T.le₂ hy
      · exact T.L_le g)
  exact Subring.topologicalClosure_minimal _ h1 T.closed hy

noncomputable def boundedToSubstTaylor : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P →+* substTaylorSubring T :=
  RingHom.codRestrict (substBounded T) (substTaylorSubring T) fun c => Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring_le_imagesClosure _ _ (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.mem_imagesSubring_left _ _ c)

lemma coe_boundedToSubstTaylor (c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) P) : (boundedToSubstTaylor T c : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) = substBounded T c := rfl

section
variable (hTay : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p)
include hTay

lemma ambientTaylorBounded_mem_closure_of_mem_closure {y : P} (hy : y ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η)) :
    ∃ hK : y ∈ T.KK, ambientTaylorBounded T ⟨y, hK⟩ ∈ Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBounded T) (baseFieldTaylorBounded T) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨g, rfl⟩
    · refine ⟨T.le₂ hx, ?_⟩
      have : ambientTaylorBounded T ⟨x, T.le₂ hx⟩ = substBounded T (coeffFieldTaylorBounded T hTay ⟨x, hx⟩) := Subtype.ext (by
        rw [coe_ambientTaylorBounded, coe_substBounded, coe_coeffFieldTaylorBounded]; exact taylor_coeffField_eq_subst_toDisc T hTay ⟨x, hx⟩)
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

lemma ambientTaylorBounded_mem_substTaylorSubring {y : P} (hy : y ∈ generatedClosedSubring T) : ambientTaylorBounded T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T hy⟩ ∈ substTaylorSubring T := by
  show _ ∈ closure (Desingularization.PolydiscAutomorphisms.SubstitutionInverse.imagesSubring (substBounded T) (baseFieldTaylorBounded T) : Set (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P))
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  have hy' : y ∈ closure (Subring.closure ((T.K' : Set P) ∪ Set.range η) : Set P) := hy
  obtain ⟨y', hy'1, hd⟩ := Metric.mem_closure_iff.1 hy' ε hε
  obtain ⟨hK, hR⟩ := ambientTaylorBounded_mem_closure_of_mem_closure T hTay hy'1
  refine ⟨_, hR, ?_⟩
  rw [dist_eq_norm, ← map_sub]
  calc _ ≤ ‖((⟨y, mem_ambientField_of_mem_generatedClosedSubring T hy⟩ - ⟨y', hK⟩ : T.KK) : P)‖ := norm_ambientTaylorBounded_le _ _
    _ = dist y y' := (dist_eq_norm _ _).symm
    _ < ε := hd

noncomputable def closedSubringToSubstTaylor : generatedClosedSubring T →+* substTaylorSubring T where
  toFun y := ⟨ambientTaylorBounded T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩, ambientTaylorBounded_mem_substTaylorSubring T hTay y.2⟩
  map_one' := Subtype.ext (map_one (ambientTaylorBounded T))
  map_mul' x y := Subtype.ext (map_mul (ambientTaylorBounded T) ⟨x, mem_ambientField_of_mem_generatedClosedSubring T x.2⟩ ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩)
  map_zero' := Subtype.ext (map_zero (ambientTaylorBounded T))
  map_add' x y := Subtype.ext (map_add (ambientTaylorBounded T) ⟨x, mem_ambientField_of_mem_generatedClosedSubring T x.2⟩ ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩)

lemma coe_closedSubringToSubstTaylor (y : generatedClosedSubring T) : (closedSubringToSubstTaylor T hTay y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n ⊕ Fin n') P) = ambientTaylorBounded T ⟨y, mem_ambientField_of_mem_generatedClosedSubring T y.2⟩ := rfl

end

def reflExtension (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : Desingularization.SemistableReduction.AffinoidFrames.BigIsometricExtension k P where
  Q := P
  big := hBig
  i := AlgHom.id k P
  iso := fun _ => rfl

lemma subst_map_subst_toDisc {τ : Fin n ⊕ Fin n' → MvPowerSeries (Fin n ⊕ Fin n') P}
    (hτ0 : ∀ m, constantCoeff (τ m) = 0) (g : P →+* P) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hσ0 : ∀ i, constantCoeff (σ i) = 0)
    (hst : ∀ i, subst τ (map g (T.st i)) = subst T.st (σ i)) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst τ (map g (subst T.st c)) = subst T.st (subst σ (map g c)) := by
  have hs := hasSubst_toDisc T
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have hsσ : HasSubst σ := hasSubst_of_constantCoeff_zero hσ0
  have hsg : HasSubst (fun i => map g (T.st i)) := hasSubst_of_constantCoeff_zero fun i => by
    rw [constantCoeff_map, constantCoeff_toDisc, map_zero]
  rw [map_subst hs, subst_comp_subst_apply hsg hsτ, subst_comp_subst_apply hsσ hs]
  simp only [hst]

end
end Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring
