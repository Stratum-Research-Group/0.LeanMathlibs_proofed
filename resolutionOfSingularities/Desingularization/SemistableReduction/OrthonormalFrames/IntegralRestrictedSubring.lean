import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PowerSeriesModels
import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionAdditivity
import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionMultiplicativity
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def residueOrZero (x : E) : Desingularization.NonarchimedeanAnalysis.NormResidueField E :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

lemma residueOrZero_coe (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) : residueOrZero (x : E) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) x := by
  rw [residueOrZero, dif_pos (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2)]

lemma residueOrZero_add {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOrZero (x + y) = residueOrZero x + residueOrZero y := by
  have := residueOrZero_coe (⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ + ⟨y, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hy⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
  rw [map_add, ← residueOrZero_coe, ← residueOrZero_coe] at this; exact this

lemma residueOrZero_mul {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOrZero (x * y) = residueOrZero x * residueOrZero y := by
  have := residueOrZero_coe (⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ * ⟨y, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hy⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
  rw [map_mul, ← residueOrZero_coe, ← residueOrZero_coe] at this; exact this

lemma residueOrZero_neg (x : E) : residueOrZero (-x) = - residueOrZero x := by
  by_cases hx : ‖x‖ ≤ 1
  · have := residueOrZero_coe (-⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
    rw [map_neg, ← residueOrZero_coe] at this; exact this
  · have hx' : ¬ ‖-x‖ ≤ 1 := by rwa [norm_neg]
    simp [residueOrZero, hx, hx']

lemma residueOrZero_sub {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOrZero (x - y) = residueOrZero x - residueOrZero y := by
  rw [sub_eq_add_neg, residueOrZero_add hx (by rwa [norm_neg]), residueOrZero_neg, sub_eq_add_neg]

lemma residueOrZero_zero : residueOrZero (0 : E) = 0 := by
  have := residueOrZero_coe (0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E); rw [map_zero] at this; exact this

lemma residueOrZero_one : residueOrZero (1 : E) = 1 := by
  have := residueOrZero_coe (1 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E); rw [map_one] at this; exact this

lemma residueOrZero_eq_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residueOrZero x = 0 ↔ ‖x‖ < 1 := by
  have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)
  rw [← residueOrZero_coe] at h
  constructor
  · intro h0; exact lt_of_le_of_ne hx fun h1 => h.2 h1 h0
  · intro hlt; by_contra h0; exact absurd (h.1 h0) (ne_of_lt hlt)

lemma residueOrZero_eq_zero_of_norm_lt_one {x : E} (hx : ‖x‖ < 1) : residueOrZero x = 0 := (residueOrZero_eq_zero_iff hx.le).2 hx

lemma residueOrZero_of_not_norm_le_one {x : E} (hx : ¬ ‖x‖ ≤ 1) : residueOrZero x = 0 := by simp [residueOrZero, hx]

lemma norm_eq_one_of_residueOrZero_ne_zero {x : E} (h : residueOrZero x ≠ 0) : ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · exact le_antisymm hx (not_lt.1 fun hlt => h ((residueOrZero_eq_zero_iff hx).2 hlt))
  · exact absurd (residueOrZero_of_not_norm_le_one hx) h

lemma residueOrZero_eq_of_norm_sub_lt_one {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residueOrZero x = residueOrZero y := by
  have := residueOrZero_eq_zero_of_norm_lt_one h
  rw [residueOrZero_sub hx hy, sub_eq_zero] at this; exact this

lemma exists_residueOrZero_eq (z : Desingularization.NonarchimedeanAnalysis.NormResidueField E) : ∃ x : E, ‖x‖ ≤ 1 ∧ residueOrZero x = z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2, residueOrZero_coe x⟩

lemma residueOrZero_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueOrZero (∑ i ∈ s, f i) = ∑ i ∈ s, residueOrZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueOrZero_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residueOrZero_add (hf a (Finset.mem_insert_self _ _)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma residueOrZero_ne_zero_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : residueOrZero x ≠ 0 := by
  intro h; rw [residueOrZero_eq_zero_iff hx.le] at h; exact absurd hx (ne_of_lt h)

end

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma coeffsNormLeOne_mul [DecidableEq σ] {f g : MvPowerSeries σ E} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) :=
  fun I => by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

def integralRestrictedSubring (σ : Type) (E : Type u) [NormedField E] [IsUltrametricDist E] : Subring (MvPowerSeries σ E) where
  carrier := {f | CoeffsNormLeOne f ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted f}
  mul_mem' {f g} hf hg := by classical exact ⟨coeffsNormLeOne_mul hf.1 hg.1, isRestricted_mul hf.2 hg.2⟩
  one_mem' := ⟨fun I => by
      classical
      rw [coeff_one]; split_ifs <;> simp, by simpa using Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C (σ := σ) (1 : E)⟩
  add_mem' {f g} hf hg := ⟨fun I => by
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf.1 I) (hg.1 I)),
    isRestricted_add hf.2 hg.2⟩
  zero_mem' := ⟨fun I => by simp, isRestr_zero⟩
  neg_mem' {f} hf := ⟨fun I => by rw [map_neg, norm_neg]; exact hf.1 I, isRestricted_neg hf.2⟩

lemma mem_integralRestrictedSubring_iff {f : MvPowerSeries σ E} : f ∈ integralRestrictedSubring σ E ↔ CoeffsNormLeOne f ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted f := Iff.rfl

lemma C_mem_integralRestrictedSubring {c : E} (hc : ‖c‖ ≤ 1) : (C c : MvPowerSeries σ E) ∈ integralRestrictedSubring σ E := by
  classical
  refine ⟨fun I => ?_, Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C c⟩
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma X_mem_integralRestrictedSubring (l : σ) : (X l : MvPowerSeries σ E) ∈ integralRestrictedSubring σ E := by
  classical
  refine ⟨fun I => ?_, ?_⟩
  · rw [coeff_X]; split_ifs <;> simp
  · intro δ hδ
    apply (Set.finite_singleton (Finsupp.single l 1)).subset
    intro I hI
    simp only [Set.mem_setOf_eq, coeff_X] at hI
    by_contra h
    rw [Set.mem_singleton_iff] at h
    rw [if_neg h, norm_zero] at hI; linarith

lemma smul_mem_integralRestrictedSubring {c : E} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) :
    c • f ∈ integralRestrictedSubring σ E := by
  rw [smul_eq_C_mul]; exact (integralRestrictedSubring σ E).mul_mem (C_mem_integralRestrictedSubring hc) hf

lemma supNorm_le_one_of_mem_integralRestrictedSubring {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf.1

lemma mem_integralRestrictedSubring_of_supNorm_le_one {f : MvPowerSeries σ E} (hr : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hb : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) : f ∈ integralRestrictedSubring σ E :=
  ⟨fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_of_isRestr hr) I).trans hb, hr⟩

lemma finite_setOf_residueOrZero_coeff_ne_zero {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    {I : σ →₀ ℕ | residueOrZero (coeff I f) ≠ 0}.Finite :=
  (hf 1 one_pos).subset fun I hI => (norm_eq_one_of_residueOrZero_ne_zero hI).ge

noncomputable def reduction (f : MvPowerSeries σ E) : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E) :=
  open Classical in
  if h : Desingularization.NonarchimedeanAnalysis.IsRestricted f then AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun I => residueOrZero (coeff I f)) (finite_setOf_residueOrZero_coeff_ne_zero h)) else 0

lemma coeff_reduction {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (I : σ →₀ ℕ) :
    (reduction f).coeff I = residueOrZero (coeff I f) := by
  classical
  rw [reduction, dif_pos hf]; rfl

lemma reduction_add {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) (hg : g ∈ integralRestrictedSubring σ E) :
    reduction (f + g) = reduction f + reduction g := by
  ext I
  rw [MvPolynomial.coeff_add_apply, coeff_reduction ((integralRestrictedSubring σ E).add_mem hf hg).2, coeff_reduction hf.2, coeff_reduction hg.2,
    map_add, residueOrZero_add (hf.1 I) (hg.1 I)]

lemma reduction_neg {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) : reduction (-f) = - reduction f := by
  ext I
  rw [MvPolynomial.coeff_neg, coeff_reduction ((integralRestrictedSubring σ E).neg_mem hf).2, coeff_reduction hf.2, map_neg, residueOrZero_neg]

lemma reduction_sub {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) (hg : g ∈ integralRestrictedSubring σ E) :
    reduction (f - g) = reduction f - reduction g := by
  rw [sub_eq_add_neg, reduction_add hf ((integralRestrictedSubring σ E).neg_mem hg), reduction_neg hg, sub_eq_add_neg]

lemma reduction_mul {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) (hg : g ∈ integralRestrictedSubring σ E) :
    reduction (f * g) = reduction f * reduction g := by
  classical
  ext I
  rw [MvPolynomial.coeff_mul, coeff_reduction ((integralRestrictedSubring σ E).mul_mem hf hg).2, coeff_mul,
    residueOrZero_sum _ _ fun x _ => by rw [norm_mul]; exact mul_le_one₀ (hf.1 _) (norm_nonneg _) (hg.1 _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [residueOrZero_mul (hf.1 _) (hg.1 _), coeff_reduction hf.2, coeff_reduction hg.2]

lemma reduction_C {c : E} (hc : ‖c‖ ≤ 1) : reduction (C c : MvPowerSeries σ E) = MvPolynomial.C (residueOrZero c) := by
  classical
  ext I
  rw [coeff_reduction (Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.isRestricted_C c), MvPolynomial.coeff_C, coeff_C]
  by_cases h : I = 0
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h), residueOrZero_zero]

lemma reduction_one : reduction (1 : MvPowerSeries σ E) = 1 := by
  have := reduction_C (σ := σ) (c := (1 : E)) (by simp); rwa [map_one, residueOrZero_one, map_one] at this

lemma reduction_zero : reduction (0 : MvPowerSeries σ E) = 0 := by
  have := reduction_C (σ := σ) (c := (0 : E)) (by simp); rwa [map_zero, residueOrZero_zero, map_zero] at this

lemma reduction_X (l : σ) : reduction (X l : MvPowerSeries σ E) = MvPolynomial.X l := by
  classical
  ext I
  rw [coeff_reduction (X_mem_integralRestrictedSubring l).2, MvPolynomial.coeff_X, coeff_X]
  split_ifs with h1 h2 h2
  · exact residueOrZero_one
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact residueOrZero_zero

lemma reduction_smul {c : E} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) :
    reduction (c • f) = MvPolynomial.C (residueOrZero c) * reduction f := by
  rw [smul_eq_C_mul, reduction_mul (C_mem_integralRestrictedSubring hc) hf, reduction_C hc]

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ E) (hf : ∀ i ∈ s, f i ∈ integralRestrictedSubring σ E) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add (hf a (Finset.mem_insert_self _ _))
      ((integralRestrictedSubring σ E).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma reduction_eq_zero_iff {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) : reduction f = 0 ↔ Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  constructor
  · intro h0
    have hlt : ∀ I, ‖coeff I f‖ < 1 := fun I => by
      have := congrArg (MvPolynomial.coeff I) h0
      rw [coeff_reduction hf.2, MvPolynomial.coeff_zero_apply] at this
      exact (residueOrZero_eq_zero_iff (hf.1 I)).1 this
    set F := (hf.2 (1 / 2) (by norm_num)).toFinset
    set t : ℝ≥0 := F.sup fun I => ‖coeff I f‖₊
    have ht : t < 1 := by
      rw [Finset.sup_lt_iff (by norm_num)]
      intro I _; rw [← NNReal.coe_lt_coe]; simpa using hlt I
    have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (le_max_of_le_right (by norm_num)) fun I => ?_)
      (max_lt ht' (by norm_num : (1 / 2 : ℝ) < 1))
    by_cases hI : I ∈ F
    · have : ‖coeff I f‖₊ ≤ t := Finset.le_sup (f := fun I => ‖coeff I f‖₊) hI
      exact le_max_of_le_left (by exact_mod_cast this)
    · have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
      exact le_max_of_le_right (not_le.1 this).le
  · intro h
    ext I
    rw [coeff_reduction hf.2, MvPolynomial.coeff_zero_apply]
    exact residueOrZero_eq_zero_of_norm_lt_one ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (isBdd_of_isRestr hf.2) I).trans_lt h)

lemma reduction_congr_of_supNorm_sub_lt_one {f g : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) (hg : g ∈ integralRestrictedSubring σ E) (h : Desingularization.NonarchimedeanAnalysis.supNorm (f - g) < 1) :
    reduction f = reduction g := by
  rw [← sub_eq_zero, ← reduction_sub hf hg, reduction_eq_zero_iff ((integralRestrictedSubring σ E).sub_mem hf hg)]; exact h

noncomputable def reductionRingHom : integralRestrictedSubring σ E →+* MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E) where
  toFun f := reduction (f : MvPowerSeries σ E)
  map_one' := reduction_one
  map_mul' f g := reduction_mul f.2 g.2
  map_zero' := reduction_zero
  map_add' f g := reduction_add f.2 g.2

lemma reductionRingHom_apply (f : integralRestrictedSubring σ E) : reductionRingHom f = reduction (f : MvPowerSeries σ E) := rfl

lemma isRestricted_coe (G : MvPolynomial σ E) : Desingularization.NonarchimedeanAnalysis.IsRestricted (G : MvPowerSeries σ E) := by
  intro δ hδ
  apply (G.support.finite_toSet).subset
  intro I hI
  simp only [Set.mem_setOf_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0; rw [h0, norm_zero] at hI; linarith

def HasIntegralCoeffs (G : MvPolynomial σ E) : Prop := ∀ I, ‖G.coeff I‖ ≤ 1

lemma coe_mem_integralRestrictedSubring {G : MvPolynomial σ E} (hG : HasIntegralCoeffs G) : (G : MvPowerSeries σ E) ∈ integralRestrictedSubring σ E :=
  ⟨fun I => by rw [MvPolynomial.coeff_coe]; exact hG I, isRestricted_coe G⟩

lemma hasIntegralCoeffs_map_subtype (G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) : HasIntegralCoeffs (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G) := fun I => by
  rw [MvPolynomial.coeff_map]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (G.coeff I).2

lemma reduction_coe_map_subtype (G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) :
    reduction ((MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G : MvPolynomial σ E) : MvPowerSeries σ E) =
      MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) G := by
  ext I
  rw [coeff_reduction (isRestricted_coe _), MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact residueOrZero_coe _

lemma exists_map_subtype_eq_of_hasIntegralCoeffs {G : MvPolynomial σ E} (hG : HasIntegralCoeffs G) :
    ∃ G' : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype G' = G := by
  have : G ∈ Set.range (MvPolynomial.map (σ := σ) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hG I)⟩, rfl⟩
  obtain ⟨G', hG'⟩ := this; exact ⟨G', hG'⟩

lemma exists_map_residue_eq (x : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) :
    ∃ G : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E), MvPolynomial.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E)) G = x :=
  MvPolynomial.map_surjective _ IsLocalRing.residue_surjective x

end

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F] [IsUltrametricDist F]
  (i : E →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

noncomputable def valuationRingMap : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F where
  toFun x := residueOrZero (i x)
  map_one' := by rw [OneMemClass.coe_one, map_one, residueOrZero_one]
  map_mul' x y := by
    rw [MulMemClass.coe_mul, map_mul, residueOrZero_mul (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2) (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 y.2)]
  map_zero' := by rw [ZeroMemClass.coe_zero, map_zero, residueOrZero_zero]
  map_add' x y := by
    rw [AddMemClass.coe_add, map_add, residueOrZero_add (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2) (by rw [hi]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 y.2)]

lemma maximalIdeal_le_ker_valuationRingMap : IsLocalRing.maximalIdeal (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers E) ≤ RingHom.ker (valuationRingMap i hi) := by
  intro x hx
  rw [RingHom.mem_ker]
  have h1 : ‖(x : E)‖ ≠ 1 := fun h => hx ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff x).2 h)
  show residueOrZero (i x) = 0
  exact residueOrZero_eq_zero_of_norm_lt_one (by rw [hi]; exact lt_of_le_of_ne (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2) h1)

noncomputable def residueFieldMap : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F := Ideal.Quotient.lift _ (valuationRingMap i hi) (maximalIdeal_le_ker_valuationRingMap i hi)

lemma residueFieldMap_residueOrZero (x : E) : residueFieldMap i hi (residueOrZero x) = residueOrZero (i x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [residueOrZero, dif_pos hx]
    exact Ideal.Quotient.lift_mk _ _ _
  · rw [residueOrZero_of_not_norm_le_one hx, map_zero, residueOrZero_of_not_norm_le_one (by rwa [hi])]

lemma isRestricted_map {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (map i f) :=
  fun δ hδ => by simpa [coeff_map, hi] using hf δ hδ

lemma reduction_map {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    reduction (map i f) = MvPolynomial.map (residueFieldMap i hi) (reduction f) := by
  ext I
  rw [coeff_reduction (isRestricted_map i hi hf), MvPolynomial.coeff_map, coeff_reduction hf, coeff_map, residueFieldMap_residueOrZero]

lemma map_mem_integralRestrictedSubring {σ : Type} {f : MvPowerSeries σ E} (hf : f ∈ integralRestrictedSubring σ E) : map i f ∈ integralRestrictedSubring σ F :=
  ⟨fun I => by rw [coeff_map, hi]; exact hf.1 I, isRestricted_map i hi hf.2⟩

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
