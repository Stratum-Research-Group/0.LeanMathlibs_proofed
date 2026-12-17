import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.BoundedVariableEvaluation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsBounded supNorm IsOrthogonalBasis)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition
open PowerSeries (coeff C X)

section
variable {A : Type u} [NormedField A] [IsUltrametricDist A] (ψ : A →+* PowerSeries A)
  (hle : ∀ x m, ‖coeff m (ψ x)‖ ≤ ‖x‖)

noncomputable def theta (s : A) (hs1 : ‖s‖ ≤ 1) : IsBoundedSeries A →+* IsBoundedSeries A :=
  ((twistHom (seriesSubstitution ψ s)).comp (IsBoundedSeries A).subtype).codRestrict (IsBoundedSeries A)
    (fun f => (hasBoundedCoeffs_twist (seriesSubstitution ψ s) (psiSeries_le ψ hle hs1) f.2).1)

lemma thetaHom_coe (s : A) (hs1 : ‖s‖ ≤ 1) (f : IsBoundedSeries A) :
    ((theta ψ hle s hs1 f : IsBoundedSeries A) : PowerSeries A) = twist (seriesSubstitution ψ s) f := rfl

lemma thetaHom_le (s : A) (hs1 : ‖s‖ ≤ 1) (f : IsBoundedSeries A) :
    supNorm ((theta ψ hle s hs1 f : IsBoundedSeries A) : PowerSeries A) ≤ supNorm (f : PowerSeries A) :=
  (hasBoundedCoeffs_twist (seriesSubstitution ψ s) (psiSeries_le ψ hle hs1) f.2).2

lemma thetaHom_constant (s : A) (hs1 : ‖s‖ ≤ 1) (a : A) :
    ((theta ψ hle s hs1 (seriesCoeff A a) : IsBoundedSeries A) : PowerSeries A) = seriesSubstitution ψ s a := by
  rw [thetaHom_coe]
  exact twist_C _ a

lemma thetaHom_boundedX (s : A) (hs1 : ‖s‖ ≤ 1) : theta ψ hle s hs1 (basePoint A) = basePoint A :=
  Subtype.ext (twistHom_X (seriesSubstitution ψ s))

variable (hconst : ∀ x, coeff 0 (ψ x) = x)
  (hiter : ∀ x l m, coeff l (ψ (coeff m (ψ x))) = ((l + m).choose l : A) * coeff (l + m) (ψ x))
include hconst hiter

lemma thetaHom_inv {s t : A} (hs1 : ‖s‖ ≤ 1) (ht1 : ‖t‖ ≤ 1) (hs : ψ s = C s) (hst : s + t = 0)
    (f : IsBoundedSeries A) : theta ψ hle t ht1 (theta ψ hle s hs1 f) = f :=
  Subtype.ext (twist_twist ψ hconst hiter hs hst f)

theorem theta_spec :
    (∀ f, supNorm ((theta ψ hle (-1) (by simp) f : IsBoundedSeries A) : PowerSeries A) = supNorm (f : PowerSeries A)) ∧
    Function.Surjective (theta ψ hle (-1) (by simp)) := by
  have hm : ψ (-1) = C (-1) := by rw [map_neg, map_one, map_neg, map_one]
  have h1 : ψ 1 = C 1 := by rw [map_one, map_one]
  have inv1 : ∀ f, theta ψ hle 1 (by simp) (theta ψ hle (-1) (by simp) f) = f :=
    thetaHom_inv ψ hle hconst hiter (by simp) (by simp) hm (by ring)
  have inv2 : ∀ f, theta ψ hle (-1) (by simp) (theta ψ hle 1 (by simp) f) = f :=
    thetaHom_inv ψ hle hconst hiter (by simp) (by simp) h1 (by ring)
  refine ⟨fun f => le_antisymm (thetaHom_le ψ hle _ _ f) ?_, fun f => ⟨_, inv2 f⟩⟩
  conv_lhs => rw [← inv1 f]
  exact thetaHom_le ψ hle _ _ _
end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {R : Type u} [CommRing R] (ρ : R →+* Q)

def residueFieldClosure : Subfield Q := (Subfield.closure (Set.range ρ)).topologicalClosure

lemma isClosed_completedSubfield : IsClosed (residueFieldClosure ρ : Set Q) := Subfield.isClosed_topologicalClosure _

lemma mem_completedSubfield (f : R) : ρ f ∈ residueFieldClosure ρ :=
  Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨f, rfl⟩)

lemma dense_completedSubfield (x : Q) (hx : x ∈ residueFieldClosure ρ) (ε : ℝ) (hε : 0 < ε) : ∃ f g, ‖x - ρ f / ρ g‖ < ε := by
  have hx' : x ∈ closure (Subfield.closure (Set.range ρ) : Set Q) := hx
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx' ε hε
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hy
  have hR : Subring.closure (Set.range ρ) = ρ.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hR] at ha hb
  obtain ⟨f, rfl⟩ := ha
  obtain ⟨g, rfl⟩ := hb
  exact ⟨f, g, by rw [← dist_eq_norm]; exact hxy⟩

lemma completedSubfield_le (N : Subfield Q) (hN : IsClosed (N : Set Q)) (h : ∀ f, ρ f ∈ N) : residueFieldClosure ρ ≤ N := by
  intro x hx
  have hx' : x ∈ closure (Subfield.closure (Set.range ρ) : Set Q) := hx
  refine closure_minimal (fun y hy => ?_) hN hx'
  exact (Subfield.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact h f)) hy
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.CompletedSubfield
