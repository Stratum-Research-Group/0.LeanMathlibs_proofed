import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PowerBounded
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.GoodReduction
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.CompletionCharP
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder UniformSpace

section
variable (m : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

abbrev hullAlgebra := Completion (splittingField m P)

noncomputable def comparisonHom : boundedSubring m P →+* hullAlgebra m P := (completionMap (splittingField m P)).comp (inverseMap m P)

variable {m P}

lemma norm_comparisonMap (f : boundedSubring m P) : ‖comparisonHom m P f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : MvPowerSeries (Fin m) P) := by
  rw [comparisonHom, RingHom.comp_apply, norm_coeffMap, norm_inverseMap]

variable (m P)
noncomputable def constant : P →+* boundedSubring m P :=
  (C : P →+* MvPowerSeries (Fin m) P).codRestrict (boundedSubring m P) (fun a => SeriesComposition.hasBoundedCoeffs_C a)
noncomputable def hullCoeff : P →+* hullAlgebra m P := (comparisonHom m P).comp (constant m P)
noncomputable def hullVariable (l : Fin m) : hullAlgebra m P := comparisonHom m P ⟨X l, SeriesComposition.hasBoundedCoeffs_X l⟩
noncomputable def hullPolynomial : Subfield (hullAlgebra m P) := (hullCoeff m P).fieldRange
variable {m P}

lemma norm_algebraMap (a : P) : ‖hullCoeff m P a‖ = ‖a‖ := by
  rw [hullCoeff, RingHom.comp_apply, norm_comparisonMap]; exact SeriesComposition.supNorm_C a

lemma norm_X (l : Fin m) : ‖hullVariable m P l‖ = 1 := by rw [hullVariable, norm_comparisonMap]; exact SeriesComposition.supNorm_X l

lemma algebraMap_mem_pointIdeal (a : P) : hullCoeff m P a ∈ hullPolynomial m P := ⟨a, rfl⟩

lemma isBounded_coe (A : MvPolynomial (Fin m) P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (A : MvPowerSeries (Fin m) P) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact SeriesComposition.hasBoundedCoeffs_C a
  | add a b ha hb => rw [MvPolynomial.coe_add]; exact SeriesComposition.hasBoundedCoeffs_add ha hb
  | mul_X a i ha =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact SeriesComposition.hasBoundedCoeffs_mul ha (SeriesComposition.hasBoundedCoeffs_X i)

lemma comparisonMap_coe (A : MvPolynomial (Fin m) P) :
    comparisonHom m P ⟨A, isBounded_coe A⟩ = MvPolynomial.eval₂ (hullCoeff m P) (hullVariable m P) A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.eval₂_C]
    exact congrArg (comparisonHom m P) (Subtype.ext (MvPolynomial.coe_C a))
  | add a b ha hb =>
    rw [MvPolynomial.eval₂_add, ← ha, ← hb, ← RingHom.map_add]
    exact congrArg (comparisonHom m P) (Subtype.ext (MvPolynomial.coe_add a b))
  | mul_X a i ha =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← ha, hullVariable, ← map_mul]
    exact congrArg (comparisonHom m P) (Subtype.ext (by
      show ((a * MvPolynomial.X i : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) = _
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; rfl))

lemma eval₂_algebraMap_mem_subalgebra {r : ℕ} (A : MvPolynomial (Fin r) P) (x : Fin r → hullAlgebra m P) :
    ∃ A' : MvPolynomial (Fin r) (hullPolynomial m P), MvPolynomial.eval₂ (hullPolynomial m P).subtype x A' =
      MvPolynomial.eval₂ (hullCoeff m P) x A := by
  let f : P →+* hullPolynomial m P := (hullCoeff m P).rangeRestrictField
  refine ⟨MvPolynomial.map f A, ?_⟩
  induction A using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]; rfl
  | add a b ha hb => rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ha, hb]
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.map_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ha,
      MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]

lemma gaussNorm_X : GaussLemma (hullPolynomial m P) (hullVariable m P) := by
  refine ⟨fun i => (norm_X i).le, fun G hG I => ?_⟩
  have hr : G ∈ Set.range (MvPolynomial.map (hullCoeff m P)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro z hz
    obtain ⟨J, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hz
    exact hG J
  obtain ⟨A, rfl⟩ := hr
  rw [MvPolynomial.eval_map, ← comparisonMap_coe, norm_comparisonMap, MvPolynomial.coeff_map, norm_algebraMap]
  have := SeriesComposition.norm_coeff_le_supNorm (isBounded_coe A) I
  rwa [MvPolynomial.coeff_coe] at this

lemma comparisonMap_mem_tateAlgebra {f : MvPowerSeries (Fin m) P} (hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    comparisonHom m P ⟨f, hb⟩ ∈ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.MinimalTateAlgebra.tateAlgebra (hullPolynomial m P) (hullVariable m P) := by
  classical
  rw [← SetLike.mem_coe, coe_tateAlgebra, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨S, hS⟩ := (hr (ε / 2) (by positivity)).exists_finset
  set A : MvPolynomial (Fin m) P := ∑ I ∈ S, MvPolynomial.monomial I (coeff I f) with hA
  obtain ⟨A', hA'⟩ := eval₂_algebraMap_mem_subalgebra A (hullVariable m P)
  refine ⟨_, ⟨A', rfl⟩, ?_⟩
  rw [MvPolynomial.coe_eval₂Hom, hA', ← comparisonMap_coe, dist_eq_norm, ← RingHom.map_sub, norm_comparisonMap]
  refine lt_of_le_of_lt (SeriesComposition.supNorm_le (by positivity) fun J => ?_) (half_lt_self hε)
  show ‖coeff J (f - (A : MvPowerSeries (Fin m) P))‖ ≤ ε / 2
  rw [map_sub, MvPolynomial.coeff_coe, hA, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hJ
  · simp; positivity
  · rw [sub_zero]; exact le_of_lt (not_le.1 fun h => hJ ((hS J).2 h))

lemma isometry_algebraMap : Isometry (hullCoeff m P) :=
  Isometry.of_dist_eq fun a b => by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_algebraMap]

lemma isClosed_pointIdeal [CompleteSpace P] : IsClosed (hullPolynomial m P : Set (hullAlgebra m P)) := by
  have : (hullPolynomial m P : Set (hullAlgebra m P)) = Set.range (hullCoeff m P) := by ext; simp [hullPolynomial]
  rw [this]
  exact ((isometry_algebraMap (m := m) (P := P)).isUniformInducing.isComplete_range).isClosed

lemma surjective_quotient_pointIdeal (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∀ r : ℝ, 0 ≤ r → ∃ x ∈ hullPolynomial m P, ‖x‖ = r := fun r hr => by
  obtain ⟨a, ha⟩ := hP r hr
  exact ⟨_, algebraMap_mem_pointIdeal a, by rw [norm_algebraMap, ha]⟩
end

section

lemma isSphericallyComplete_of_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A → B)
    (he : Isometry e) (hs : Function.Surjective e) (hA : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete A) :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete B := by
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
    · rw [Metric.mem_closedBall] at hz1 ⊢; rwa [← he.dist_eq]
    · rw [Metric.mem_closedBall] at hz2 ⊢; rwa [← he.dist_eq]
  obtain ⟨a, ha⟩ := hA S' hS' hpair'
  refine ⟨e a, ?_⟩
  simp only [Set.mem_iInter] at ha ⊢
  intro s hs'
  obtain ⟨a0, ha0⟩ := hs s.1
  have := ha (a0, s.2) (by show (e a0, s.2) ∈ S; rw [ha0]; exact hs')
  rw [Metric.mem_closedBall] at this ⊢
  rw [← ha0, he.dist_eq]; exact this

lemma card_residue_le {A B : Type u} [NormedField A] [IsUltrametricDist A] [NormedField B]
    [IsUltrametricDist B] (f : A →+* B) (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (residue A) ≤ Cardinal.mk (residue B) := by
  let g : SeriesComposition.stalk A →+* SeriesComposition.stalk B :=
    (f.comp (SeriesComposition.stalk A).subtype).codRestrict (SeriesComposition.stalk B) fun x => by
      rw [RingHom.comp_apply, SeriesComposition.mem_integers, hf]; exact SeriesComposition.mem_integers.1 x.2
  have : IsLocalHom g := ⟨fun a ha => by
    rw [SeriesComposition.isUnit_integers_iff] at ha ⊢
    have : ((g a : SeriesComposition.stalk B) : B) = f a := rfl
    rwa [this, hf] at ha⟩
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map g).injective

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def hullField (K' : Subfield P) : Subfield (hullAlgebra m P) := K'.map (hullCoeff m P)

lemma ker_le_pointIdeal (K' : Subfield P) : hullField (m := m) K' ≤ hullPolynomial m P := by
  rintro _ ⟨a, -, rfl⟩; exact algebraMap_mem_pointIdeal a

lemma algebraMap_mem_ker {K' : Subfield P} {a : P} (ha : a ∈ K') : hullCoeff m P a ∈ hullField (m := m) K' :=
  ⟨a, ha, rfl⟩

lemma isSphericallyComplete_ker {K' : Subfield P} (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K') :
    Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete (hullField (m := m) K') := by
  refine isSphericallyComplete_of_isometry (fun x : K' => (⟨hullCoeff m P x, algebraMap_mem_ker x.2⟩ : hullField (m := m) K')) ?_ ?_ h
  · refine Isometry.of_dist_eq fun a b => ?_
    rw [Subtype.dist_eq, Subtype.dist_eq]
    exact (isometry_algebraMap (m := m) (P := P)).dist_eq a b
  · rintro ⟨_, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩

lemma isMaximallyComplete_hullPolynomial [IsAlgClosed P] (hs : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P)
    (ho : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    HullDynamics.IsMaximallyComplete (hullPolynomial m P) := by
  let f : P →+* hullPolynomial m P := (hullCoeff m P).rangeRestrictField
  have hf : Function.Bijective f := ⟨f.injective, by rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩⟩
  refine ⟨IsAlgClosed.of_ringEquiv P (hullPolynomial m P) (RingEquiv.ofBijective f hf), ?_, ?_⟩
  · refine isSphericallyComplete_of_isometry f ?_ hf.2 hs
    refine Isometry.of_dist_eq fun a b => ?_
    rw [Subtype.dist_eq]
    exact (isometry_algebraMap (m := m) (P := P)).dist_eq a b
  · intro r hr
    obtain ⟨a, ha⟩ := ho r hr
    exact ⟨f a, by show ‖hullCoeff m P a‖ = r; rw [norm_algebraMap, ha]⟩

lemma card_residue_pointIdeal : Cardinal.mk (residue P) ≤ Cardinal.mk (residue (hullPolynomial m P)) :=
  card_residue_le ((hullCoeff m P).rangeRestrictField : P →+* hullPolynomial m P) fun x => norm_algebraMap x

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.AffinoidHull
