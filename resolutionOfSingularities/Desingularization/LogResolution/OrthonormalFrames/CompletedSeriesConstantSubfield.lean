import Desingularization.LogResolution.OrthonormalFrames.ResidueSubfieldReduction
import Desingularization.LogResolution.OrthonormalFrames.BoundedPolynomialCombination
import Desingularization.OrthogonalPBasis.CompletionPBasis
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap UniformSpace

section
variable (m : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

abbrev completedSeriesField := Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField m P)

noncomputable def boundedSeriesToCompletion : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P →+* completedSeriesField m P := (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField m P)).comp (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField m P)

variable {m P}

lemma norm_boundedSeriesToCompletion (f : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) : ‖boundedSeriesToCompletion m P f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) P) := by
  rw [boundedSeriesToCompletion, RingHom.comp_apply, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_toCompletion, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_boundedSeriesToNormedFractionField]

variable (m P)

noncomputable def boundedC : P →+* Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P :=
  (C : P →+* MvPowerSeries (Fin m) P).codRestrict (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a)

noncomputable def completionC : P →+* completedSeriesField m P := (boundedSeriesToCompletion m P).comp (boundedC m P)

noncomputable def completionX (l : Fin m) : completedSeriesField m P := boundedSeriesToCompletion m P ⟨X l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l⟩

noncomputable def constantSubfield : Subfield (completedSeriesField m P) := (completionC m P).fieldRange

variable {m P}

lemma norm_completionC (a : P) : ‖completionC m P a‖ = ‖a‖ := by
  rw [completionC, RingHom.comp_apply, norm_boundedSeriesToCompletion]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

lemma norm_completionX (l : Fin m) : ‖completionX m P l‖ = 1 := by
  rw [completionX, norm_boundedSeriesToCompletion]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l

lemma completionC_mem_constantSubfield (a : P) : completionC m P a ∈ constantSubfield m P := ⟨a, rfl⟩

lemma hasBoundedCoeffs_coe (A : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A : MvPowerSeries (Fin m) P) := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.coe_C]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a
  | add a b ha hb =>
    rw [MvPolynomial.coe_add]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add ha hb
  | mul_X a i ha =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)

lemma boundedSeriesToCompletion_coe (A : MvPolynomial (Fin m) P) :
    boundedSeriesToCompletion m P ⟨A, hasBoundedCoeffs_coe A⟩ = MvPolynomial.eval₂ (completionC m P) (completionX m P) A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact congrArg (boundedSeriesToCompletion m P) (Subtype.ext (MvPolynomial.coe_C a))
  | add a b ha hb =>
    rw [MvPolynomial.eval₂_add, ← ha, ← hb, ← (boundedSeriesToCompletion m P).map_add]
    exact congrArg (boundedSeriesToCompletion m P) (Subtype.ext (MvPolynomial.coe_add a b))
  | mul_X a i ha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← ha, completionX, ← map_mul]
    exact congrArg (boundedSeriesToCompletion m P) (Subtype.ext (by
      show ((a * MvPolynomial.X i : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) = _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
      rfl))

lemma exists_eval₂_constantSubfield_eq_eval₂_completionC {r : ℕ} (A : MvPolynomial (Fin r) P) (x : Fin r → completedSeriesField m P) :
    ∃ A' : MvPolynomial (Fin r) (constantSubfield m P), MvPolynomial.eval₂ (constantSubfield m P).subtype x A' =
      MvPolynomial.eval₂ (completionC m P) x A := by
  let f : P →+* constantSubfield m P := (completionC m P).rangeRestrictField
  refine ⟨MvPolynomial.map f A, ?_⟩
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    rfl
  | add a b ha hb =>
    rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ha,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]

lemma isGaussVariables_completionX : IsGaussVariables (constantSubfield m P) (completionX m P) := by
  refine ⟨fun i => (norm_completionX i).le, fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (completionC m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨A, rfl⟩ := hr
  rw [MvPolynomial.eval_map, ← boundedSeriesToCompletion_coe, norm_boundedSeriesToCompletion, MvPolynomial.coeff_map, norm_completionC]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_coe A) I
  rwa [MvPolynomial.coeff_coe] at this

lemma boundedSeriesToCompletion_mem_tateAlgebra {f : MvPowerSeries (Fin m) P} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    boundedSeriesToCompletion m P ⟨f, hb⟩ ∈ tateAlgebra (constantSubfield m P) (completionX m P) := by
  classical
  rw [← SetLike.mem_coe, coe_tateAlgebra_eq_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S, hS⟩ := (hr (ε / 2) (by positivity)).exists_finset
  set A : MvPolynomial (Fin m) P := ∑ I ∈ S, MvPolynomial.monomial I (coeff I f) with hA
  obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq_eval₂_completionC A (completionX m P)
  refine ⟨_, ⟨A', rfl⟩, ?_⟩
  rw [MvPolynomial.coe_eval₂Hom, hA', ← boundedSeriesToCompletion_coe, dist_eq_norm, ← (boundedSeriesToCompletion m P).map_sub, norm_boundedSeriesToCompletion]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun J => ?_) (half_lt_self hε)
  show ‖coeff J (f - (A : MvPowerSeries (Fin m) P))‖ ≤ ε / 2
  rw [map_sub, MvPolynomial.coeff_coe, hA, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hJ
  · simp
    positivity
  · rw [sub_zero]
    exact le_of_lt (not_le.1 fun h => hJ ((hS J).2 h))

lemma isometry_completionC : Isometry (completionC m P) :=
  Isometry.of_dist_eq fun a b => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_completionC]

lemma isClosed_constantSubfield [CompleteSpace P] : IsClosed (constantSubfield m P : Set (completedSeriesField m P)) := by
  have : (constantSubfield m P : Set (completedSeriesField m P)) = Set.range (completionC m P) := by ext; simp [constantSubfield]
  rw [this]
  exact ((isometry_completionC (m := m) (P := P)).isUniformInducing.isComplete_range).isClosed

lemma exists_mem_constantSubfield_norm_eq (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ constantSubfield m P, ‖x‖ = r := fun r hr => by
  obtain ⟨a, ha⟩ := hP r hr
  exact ⟨_, completionC_mem_constantSubfield a, by rw [norm_completionC, ha]⟩

end

section

lemma sphericallyComplete_of_isometry_of_surjective {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A → B)
    (he : Isometry e) (hs : Function.Surjective e) (hA : Desingularization.AbsorbingWords.SphericallyComplete A) :
    Desingularization.AbsorbingWords.SphericallyComplete B := by
  intro S hS hpair
  let S' : Set (A × ℝ) := {q | (e q.1, q.2) ∈ S}
  have hS' : S'.Nonempty := by
    obtain ⟨⟨b, r⟩, hb⟩ := hS
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨(a, r), hb⟩
  have hpair' : ∀ a ∈ S', ∀ b ∈ S',
      (Metric.closedBall a.1 a.2 ∩ Metric.closedBall b.1 b.2).Nonempty := by
    intro q hq q' hq'
    obtain ⟨z, hz1, hz2⟩ := hpair _ hq _ hq'
    obtain ⟨a, rfl⟩ := hs z
    refine ⟨a, ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz1 ⊢
      rwa [← he.dist_eq]
    · rw [Metric.mem_closedBall] at hz2 ⊢
      rwa [← he.dist_eq]
  obtain ⟨a, ha⟩ := hA S' hS' hpair'
  refine ⟨e a, ?_⟩
  simp only [Set.mem_iInter] at ha ⊢
  intro s hs'
  obtain ⟨a0, ha0⟩ := hs s.1
  have := ha (a0, s.2) (by show (e a0, s.2) ∈ S; rw [ha0]; exact hs')
  rw [Metric.mem_closedBall] at this ⊢
  rw [← ha0, he.dist_eq]
  exact this

lemma card_normResidueField_le_of_norm_map_eq {A B : Type u} [NormedField A] [IsUltrametricDist A] [NormedField B]
    [IsUltrametricDist B] (f : A →+* B) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField A) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField B) := by
  let g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers A →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers B :=
    (f.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers A).subtype).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers B) fun x => by
      rw [RingHom.comp_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers, hf]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2
  have : IsLocalHom g := ⟨fun a ha => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff] at ha ⊢
    have : ((g a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers B) : B) = f a := rfl
    rwa [this, hf] at ha⟩
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map g).injective

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def subfieldImage (K' : Subfield P) : Subfield (completedSeriesField m P) := K'.map (completionC m P)

lemma subfieldImage_le_constantSubfield (K' : Subfield P) : subfieldImage (m := m) K' ≤ constantSubfield m P := by
  rintro _ ⟨a, -, rfl⟩
  exact completionC_mem_constantSubfield a

lemma completionC_mem_subfieldImage {K' : Subfield P} {a : P} (ha : a ∈ K') : completionC m P a ∈ subfieldImage (m := m) K' :=
  ⟨a, ha, rfl⟩

lemma sphericallyComplete_subfieldImage {K' : Subfield P} (h : Desingularization.AbsorbingWords.SphericallyComplete K') :
    Desingularization.AbsorbingWords.SphericallyComplete (subfieldImage (m := m) K') := by
  refine sphericallyComplete_of_isometry_of_surjective (fun x : K' => (⟨completionC m P x, completionC_mem_subfieldImage x.2⟩ : subfieldImage (m := m) K')) ?_ ?_ h
  · refine Isometry.of_dist_eq fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (isometry_completionC (m := m) (P := P)).dist_eq a b
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

lemma isMaximalValuedField_constantSubfield [IsAlgClosed P] (hs : Desingularization.AbsorbingWords.SphericallyComplete P)
    (ho : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    FiberSystems.IsMaximalValuedField (constantSubfield m P) := by
  let f : P →+* constantSubfield m P := (completionC m P).rangeRestrictField
  have hf : Function.Bijective f := ⟨f.injective, by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩⟩
  refine ⟨IsAlgClosed.of_ringEquiv P (constantSubfield m P) (RingEquiv.ofBijective f hf), ?_, ?_⟩
  · refine sphericallyComplete_of_isometry_of_surjective f ?_ hf.2 hs
    refine Isometry.of_dist_eq fun a b => ?_
    rw [Subtype.dist_eq]
    exact (isometry_completionC (m := m) (P := P)).dist_eq a b
  · intro r hr
    obtain ⟨a, ha⟩ := ho r hr
    exact ⟨f a, by show ‖completionC m P a‖ = r; rw [norm_completionC, ha]⟩

lemma card_normResidueField_le_constantSubfield : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (constantSubfield m P)) :=
  card_normResidueField_le_of_norm_map_eq ((completionC m P).rangeRestrictField : P →+* constantSubfield m P) fun x => norm_completionC x

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
