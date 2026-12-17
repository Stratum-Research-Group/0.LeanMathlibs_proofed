import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HomogeneousProductNormEstimates
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GradedLayers
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type} (Kj : Subfield Q)

instance instIsUltrametricDistSubfield (K : Subfield Q) : IsUltrametricDist K :=
  ⟨fun x y z => by simpa [Subtype.dist_eq] using IsUltrametricDist.dist_triangle_max (x : Q) y z⟩

def boundedSubalgebra : Subalgebra Kj (MvPowerSeries σ Kj) where
  carrier := {f | IsBounded f}
  mul_mem' := hasBoundedCoeffs_mul
  add_mem' := hasBoundedCoeffs_add
  algebraMap_mem' c := by
    show IsBounded _
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact hasBoundedCoeffs_C c

variable {Kj} (KKj : Subfield Q) (ζ : {f : MvPowerSeries σ Kj // IsBounded f} → KKj)

def basisAtZero (hadd : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
    (hC : ∀ (c : Kj) f, f.1 = C c → (ζ f : Q) = c) : boundedSubalgebra (σ := σ) Kj →ₐ[Kj] Q where
  toFun f := (ζ ⟨f.1, f.2⟩ : Q)
  map_one' := by
    have := hC 1 ⟨1, hasBoundedCoeffs_one⟩ (by simp)
    simpa using this
  map_mul' f g := by
    have := hmul ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f * g).1, (f * g).2⟩ rfl
    simp only [this, Subfield.coe_mul]
  map_zero' := by
    have := hC 0 ⟨0, hasBoundedCoeffs_zero⟩ (by simp)
    simpa using this
  map_add' f g := by
    have := hadd ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f + g).1, (f + g).2⟩ rfl
    simp only [this, Subfield.coe_add]
  commutes' c := by
    have := hC c ⟨(algebraMap Kj (boundedSubalgebra (σ := σ) Kj) c).1, (algebraMap Kj (boundedSubalgebra (σ := σ) Kj) c).2⟩ (by
      show algebraMap Kj (MvPowerSeries σ Kj) c = _
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply])
    exact this

lemma integralElement_apply (hadd : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g)
    (hC : ∀ (c : Kj) f, f.1 = C c → (ζ f : Q) = c) (f : boundedSubalgebra (σ := σ) Kj) :
    basisAtZero KKj ζ hadd hmul hC f = (ζ ⟨f.1, f.2⟩ : Q) := rfl

lemma supNorm_map_sub (f : MvPowerSeries σ Kj) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPowerSeries.map Kj.subtype f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  congr 1

lemma coe_aeval_of_hasBoundedCoeffs (P : MvPolynomial (Fin 2) Kj) (x : Fin 2 → boundedSubalgebra (σ := σ) Kj) :
    ((MvPolynomial.aeval x P : boundedSubalgebra (σ := σ) Kj) : MvPowerSeries σ Kj) =
      MvPolynomial.aeval (fun i => (x i : MvPowerSeries σ Kj)) P := by
  have := MvPolynomial.comp_aeval_apply (R := Kj) (boundedSubalgebra (σ := σ) Kj).val (f := x) P
  simpa using this.symm

lemma map_aeval_hom (F : Polynomial Kj) (d : ℕ) (a b : MvPowerSeries σ Kj) :
    MvPowerSeries.map Kj.subtype (MvPolynomial.aeval ![a, b] (F.homogenize d)) =
      MvPolynomial.aeval ![MvPowerSeries.map Kj.subtype a, MvPowerSeries.map Kj.subtype b]
        ((F.map Kj.subtype).homogenize d) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, Polynomial.homogenize_map,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  · ext c : 1
    simp [MvPowerSeries.algebraMap_apply]
  · funext i; fin_cases i <;> rfl

variable [IsAlgClosed Q]

lemma exists_split_of_hom (F : Polynomial Q) (hm : F.Monic) (a b : MvPowerSeries σ Q) :
    MvPolynomial.aeval ![a, b] (F.homogenize F.natDegree) =
      (F.roots.map fun z => a - MvPowerSeries.C z * b).prod := by
  have h1 := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    IsAlgClosed.card_roots_eq_natDegree
  have h2 := isHomogeneous_prod F.roots
  rw [h1, IsAlgClosed.card_roots_eq_natDegree] at h2
  rw [h2, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [MvPowerSeries.algebraMap_apply]

omit [IsAlgClosed Q] in
lemma hasBoundedCoeffs_map_sub {f : MvPowerSeries σ Kj} (hf : IsBounded f) : IsBounded (MvPowerSeries.map Kj.subtype f) := by
  obtain ⟨M, h⟩ := hf
  exact ⟨M, fun I => by simpa [MvPowerSeries.coeff_map] using h I⟩

omit [IsAlgClosed Q] in
lemma norm_coeff_le_of_far (z : Q) (hz : ∀ c ∈ Kj, 1 ≤ ‖z - c‖) (a b : MvPowerSeries σ Kj) (ha : IsBounded a)
    (hb : IsBounded b) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPowerSeries.map Kj.subtype b) ≤
      Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPowerSeries.map Kj.subtype a - MvPowerSeries.C z * MvPowerSeries.map Kj.subtype b) := by
  have hB : IsBounded (MvPowerSeries.map Kj.subtype a - MvPowerSeries.C z * MvPowerSeries.map Kj.subtype b) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_map_sub ha) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C z) (hasBoundedCoeffs_map_sub hb))
  refine supNorm_le (supNorm_nonneg _) fun I => le_trans ?_ (norm_coeff_le_supNorm hB I)
  rw [map_sub, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
  set β : Kj := MvPowerSeries.coeff I b
  set α : Kj := MvPowerSeries.coeff I a
  rcases eq_or_ne β 0 with h0 | h0
  · simp [h0]
  have hβ : (β : Q) ≠ 0 := by simpa using h0
  have hmem : (α : Q) / β ∈ Kj := Kj.div_mem α.2 β.2
  have : (Kj.subtype α : Q) - z * Kj.subtype β = -(β : Q) * (z - α / β) := by
    simp only [Subfield.coe_subtype]; field_simp; ring
  rw [this, norm_mul, norm_neg]
  simp only [Subfield.coe_subtype]
  calc ‖(β : Q)‖ = ‖(β : Q)‖ * 1 := (mul_one _).symm
    _ ≤ _ := by gcongr; exact hz _ hmem

omit [IsAlgClosed Q] in
lemma le_supNorm_prod [LinearOrder σ] [Finite σ] (a b : MvPowerSeries σ Q) (ha : IsBounded a) (hb : IsBounded b)
    (hb1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm b = 1) (s : Multiset Q) (hfar : ∀ z ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm b ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (a - MvPowerSeries.C z * b)) :
    IsBounded (s.map fun z => a - MvPowerSeries.C z * b).prod ∧
      1 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (s.map fun z => a - MvPowerSeries.C z * b).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [hasBoundedCoeffs_one, supNorm_one]
  | cons z t ih =>
    obtain ⟨h1, h2⟩ := ih fun z' hz' => hfar z' (Multiset.mem_cons_of_mem hz')
    have hz : IsBounded (a - MvPowerSeries.C z * b) := hasBoundedCoeffs_sub ha (hasBoundedCoeffs_mul (hasBoundedCoeffs_C z) hb)
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨hasBoundedCoeffs_mul hz h1, ?_⟩
    rw [supNorm_mul hz h1]
    have := hfar z (Multiset.mem_cons_self z t)
    rw [hb1] at this
    exact one_le_mul_of_one_le_of_one_le this h2

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.GradedLayers
