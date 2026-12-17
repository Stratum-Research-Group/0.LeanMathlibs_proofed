import Desingularization.SemistableReduction.InitialFrames.IntegralSeries
import Desingularization.SemistableReduction.InitialFrames.IntegralCombinationApprox
import Desingularization.OrthogonalPBasis.CompletionPBasis
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AffinoidFrames.TateClosure Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap UniformSpace

section
variable (m : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

abbrev completedField := Completion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField m P)

noncomputable def boundedToCompletion : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P →+* completedField m P := (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.toCompletion (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.BoundedSeriesNormedFractionField m P)).comp (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesToNormedFractionField m P)

variable {m P}

lemma norm_boundedToCompletion (f : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) : ‖boundedToCompletion m P f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Fin m) P) := by
  rw [boundedToCompletion, RingHom.comp_apply, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_toCompletion, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_boundedSeriesToNormedFractionField]

variable (m P)

noncomputable def boundedConst : P →+* Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P :=
  (C : P →+* MvPowerSeries (Fin m) P).codRestrict (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.boundedSeriesSubring m P) (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a)

noncomputable def completedConst : P →+* completedField m P := (boundedToCompletion m P).comp (boundedConst m P)

noncomputable def completedVar (l : Fin m) : completedField m P := boundedToCompletion m P ⟨X l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l⟩

noncomputable def constantSubfield : Subfield (completedField m P) := (completedConst m P).fieldRange

variable {m P}

lemma norm_completedConst (a : P) : ‖completedConst m P a‖ = ‖a‖ := by
  rw [completedConst, RingHom.comp_apply, norm_boundedToCompletion]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

lemma norm_completedVar (l : Fin m) : ‖completedVar m P l‖ = 1 := by
  rw [completedVar, norm_boundedToCompletion]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l

lemma completedConst_mem_constantSubfield (a : P) : completedConst m P a ∈ constantSubfield m P := ⟨a, rfl⟩

lemma isBounded_coe (A : MvPolynomial (Fin m) P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A : MvPowerSeries (Fin m) P) := by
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

lemma boundedToCompletion_coe (A : MvPolynomial (Fin m) P) :
    boundedToCompletion m P ⟨A, isBounded_coe A⟩ = MvPolynomial.eval₂ (completedConst m P) (completedVar m P) A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact congrArg (boundedToCompletion m P) (Subtype.ext (MvPolynomial.coe_C a))
  | add a b ha hb =>
    rw [MvPolynomial.eval₂_add, ← ha, ← hb, ← RingHom.map_add]
    exact congrArg (boundedToCompletion m P) (Subtype.ext (MvPolynomial.coe_add a b))
  | mul_X a i ha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← ha, completedVar, ← map_mul]
    exact congrArg (boundedToCompletion m P) (Subtype.ext (by
      show ((a * MvPolynomial.X i : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) = _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]
      rfl))

lemma exists_eval₂_constantSubfield_eq {r : ℕ} (A : MvPolynomial (Fin r) P) (x : Fin r → completedField m P) :
    ∃ A' : MvPolynomial (Fin r) (constantSubfield m P), MvPolynomial.eval₂ (constantSubfield m P).subtype x A' =
      MvPolynomial.eval₂ (completedConst m P) x A := by
  let f : P →+* constantSubfield m P := (completedConst m P).rangeRestrictField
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

lemma isGaussVariables_completedVar : IsGaussVariables (constantSubfield m P) (completedVar m P) := by
  refine ⟨fun i => (norm_completedVar i).le, fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (completedConst m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨A, rfl⟩ := hr
  rw [MvPolynomial.eval_map, ← boundedToCompletion_coe, norm_boundedToCompletion, MvPolynomial.coeff_map, norm_completedConst]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBounded_coe A) I
  rwa [MvPolynomial.coeff_coe] at this

lemma boundedToCompletion_mem_tateClosure {f : MvPowerSeries (Fin m) P} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    boundedToCompletion m P ⟨f, hb⟩ ∈ tateClosure (constantSubfield m P) (completedVar m P) := by
  classical
  rw [← SetLike.mem_coe, coe_tateClosure_eq_closure, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S, hS⟩ := (hr (ε / 2) (by positivity)).exists_finset
  set A : MvPolynomial (Fin m) P := ∑ I ∈ S, MvPolynomial.monomial I (coeff I f) with hA
  obtain ⟨A', hA'⟩ := exists_eval₂_constantSubfield_eq A (completedVar m P)
  refine ⟨_, ⟨A', rfl⟩, ?_⟩
  rw [MvPolynomial.coe_eval₂Hom, hA', ← boundedToCompletion_coe, dist_eq_norm, ← RingHom.map_sub, norm_boundedToCompletion]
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

lemma isometry_completedConst : Isometry (completedConst m P) :=
  Isometry.of_dist_eq fun a b => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_completedConst]

lemma isClosed_constantSubfield [CompleteSpace P] : IsClosed (constantSubfield m P : Set (completedField m P)) := by
  have : (constantSubfield m P : Set (completedField m P)) = Set.range (completedConst m P) := by ext; simp [constantSubfield]
  rw [this]
  exact ((isometry_completedConst (m := m) (P := P)).isUniformInducing.isComplete_range).isClosed

lemma exists_mem_constantSubfield_norm_eq (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ constantSubfield m P, ‖x‖ = r := fun r hr => by
  obtain ⟨a, ha⟩ := hP r hr
  exact ⟨_, completedConst_mem_constantSubfield a, by rw [norm_completedConst, ha]⟩

end

section

lemma sphericallyComplete_of_isometry_surjective {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A → B)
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

lemma card_residueField_le_of_norm_eq {A B : Type u} [NormedField A] [IsUltrametricDist A] [NormedField B]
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

noncomputable def subfieldToCompletion (K' : Subfield P) : Subfield (completedField m P) := K'.map (completedConst m P)

lemma subfieldToCompletion_le_constantSubfield (K' : Subfield P) : subfieldToCompletion (m := m) K' ≤ constantSubfield m P := by
  rintro _ ⟨a, -, rfl⟩
  exact completedConst_mem_constantSubfield a

lemma completedConst_mem_subfieldToCompletion {K' : Subfield P} {a : P} (ha : a ∈ K') : completedConst m P a ∈ subfieldToCompletion (m := m) K' :=
  ⟨a, ha, rfl⟩

lemma sphericallyComplete_subfieldToCompletion {K' : Subfield P} (h : Desingularization.AbsorbingWords.SphericallyComplete K') :
    Desingularization.AbsorbingWords.SphericallyComplete (subfieldToCompletion (m := m) K') := by
  refine sphericallyComplete_of_isometry_surjective (fun x : K' => (⟨completedConst m P x, completedConst_mem_subfieldToCompletion x.2⟩ : subfieldToCompletion (m := m) K')) ?_ ?_ h
  · refine Isometry.of_dist_eq fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (isometry_completedConst (m := m) (P := P)).dist_eq a b
  · rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

lemma isMaximalValuedField_constantSubfield [IsAlgClosed P] (hs : Desingularization.AbsorbingWords.SphericallyComplete P)
    (ho : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    UniversalPolydiscs.IsMaximalValuedField (constantSubfield m P) := by
  let f : P →+* constantSubfield m P := (completedConst m P).rangeRestrictField
  have hf : Function.Bijective f := ⟨f.injective, by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩⟩
  refine ⟨IsAlgClosed.of_ringEquiv P (constantSubfield m P) (RingEquiv.ofBijective f hf), ?_, ?_⟩
  · refine sphericallyComplete_of_isometry_surjective f ?_ hf.2 hs
    refine Isometry.of_dist_eq fun a b => ?_
    rw [Subtype.dist_eq]
    exact (isometry_completedConst (m := m) (P := P)).dist_eq a b
  · intro r hr
    obtain ⟨a, ha⟩ := ho r hr
    exact ⟨f a, by show ‖completedConst m P a‖ = r; rw [norm_completedConst, ha]⟩

lemma card_residueField_le_constantSubfield : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField (constantSubfield m P)) :=
  card_residueField_le_of_norm_eq ((completedConst m P).rangeRestrictField : P →+* constantSubfield m P) fun x => norm_completedConst x

end

end Desingularization.SemistableReduction.AffinoidFrames.CompletedCompositum
