import Desingularization.SemistableReduction.PthRootSeries.BoundedEvaluation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
open Desingularization.NonarchimedeanAnalysis (HasBoundedCoeffs supNorm IsOrthonormalPBasis)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition
open PowerSeries (coeff C X)

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A] (ψ : A →+* PowerSeries A)
  (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖)

noncomputable def boundedTwist (s : A) (hs1 : ‖s‖ ≤ 1) : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A →+* _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A :=
  ((twistHom (rescaledMap ψ s)).comp (_root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A).subtype).codRestrict (_root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A)
    (fun f => (isBounded_twist_and_supNorm_le (rescaledMap ψ s) (norm_coeff_rescaledMap_le ψ hle hs1) f.2).1)

lemma coe_boundedTwist (s : A) (hs1 : ‖s‖ ≤ 1) (f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) :
    ((boundedTwist ψ hle s hs1 f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) = twist (rescaledMap ψ s) f := rfl

lemma supNorm_boundedTwist_le (s : A) (hs1 : ‖s‖ ≤ 1) (f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((boundedTwist ψ hle s hs1 f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A) :=
  (isBounded_twist_and_supNorm_le (rescaledMap ψ s) (norm_coeff_rescaledMap_le ψ hle hs1) f.2).2

lemma coe_boundedTwist_boundedC (s : A) (hs1 : ‖s‖ ≤ 1) (a : A) :
    ((boundedTwist ψ hle s hs1 (boundedC A a) : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) = rescaledMap ψ s a := by
  rw [coe_boundedTwist]
  exact twist_C _ a

lemma boundedTwist_boundedX (s : A) (hs1 : ‖s‖ ≤ 1) : boundedTwist ψ hle s hs1 (boundedX A) = boundedX A :=
  Subtype.ext (twistHom_X (rescaledMap ψ s))

variable (hconst : ∀ x, coeff 0 (ψ x) = x)
  (hiter : ∀ x l m, coeff l (ψ (coeff m (ψ x))) = ((l + m).choose l : A) * coeff (l + m) (ψ x))
include hconst hiter

lemma boundedTwist_boundedTwist_of_add_eq_zero {s t : A} (hs1 : ‖s‖ ≤ 1) (ht1 : ‖t‖ ≤ 1) (hs : ψ s = C s) (hst : s + t = 0)
    (f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : boundedTwist ψ hle t ht1 (boundedTwist ψ hle s hs1 f) = f :=
  Subtype.ext (twist_twist_of_add_eq_zero ψ hconst hiter hs hst f)

theorem isometry_and_surjective_boundedTwist_neg_one :
    (∀ f, Desingularization.NonarchimedeanAnalysis.supNorm ((boundedTwist ψ hle (-1) (by simp) f : _root_.Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing.boundedSeries A) : PowerSeries A) = Desingularization.NonarchimedeanAnalysis.supNorm (f : PowerSeries A)) ∧
    Function.Surjective (boundedTwist ψ hle (-1) (by simp)) := by
  have hm : ψ (-1) = C (-1) := by rw [map_neg, map_one, map_neg, map_one]
  have h1 : ψ 1 = C 1 := by rw [map_one, map_one]
  have inv1 : ∀ f, boundedTwist ψ hle 1 (by simp) (boundedTwist ψ hle (-1) (by simp) f) = f :=
    boundedTwist_boundedTwist_of_add_eq_zero ψ hle hconst hiter (by simp) (by simp) hm (by ring)
  have inv2 : ∀ f, boundedTwist ψ hle (-1) (by simp) (boundedTwist ψ hle 1 (by simp) f) = f :=
    boundedTwist_boundedTwist_of_add_eq_zero ψ hle hconst hiter (by simp) (by simp) h1 (by ring)
  refine ⟨fun f => le_antisymm (supNorm_boundedTwist_le ψ hle _ _ f) ?_, fun f => ⟨_, inv2 f⟩⟩
  conv_lhs => rw [← inv1 f]
  exact supNorm_boundedTwist_le ψ hle _ _ _
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {R : Type u} [CommRing R] (ρ : R →+* Q)

def closedFieldOfImage : Subfield Q := (Subfield.closure (Set.range ρ)).topologicalClosure

lemma isClosed_closedFieldOfImage : IsClosed (closedFieldOfImage ρ : Set Q) := Subfield.isClosed_topologicalClosure _

lemma mem_closedFieldOfImage (f : R) : ρ f ∈ closedFieldOfImage ρ :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨f, rfl⟩)

lemma exists_norm_sub_div_lt_of_mem_closedFieldOfImage (x : Q) (hx : x ∈ closedFieldOfImage ρ) (ε : ℝ) (hε : 0 < ε) : ∃ f g, ‖x - ρ f / ρ g‖ < ε := by
  have hx' : x ∈ closure (Subfield.closure (Set.range ρ) : Set Q) := hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ε hε
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  have hR : Subring.closure (Set.range ρ) = ρ.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hR] at ha hb
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  exact ⟨f, g, by rw [← dist_eq_norm]; exact hxy⟩

lemma closedFieldOfImage_le (N : Subfield Q) (hN : IsClosed (N : Set Q)) (h : ∀ f, ρ f ∈ N) : closedFieldOfImage ρ ≤ N := by
  intro x hx
  have hx' : x ∈ closure (Subfield.closure (Set.range ρ) : Set Q) := hx
  refine closure_minimal (fun y hy => ?_) hN hx'
  exact (Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact h f)) hy
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BoundedFractionRing
