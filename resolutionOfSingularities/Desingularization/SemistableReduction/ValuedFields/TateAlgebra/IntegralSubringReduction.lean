import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfiniteResidueField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RootCharts
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictedSeriesBounds
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PolynomialSubmodule
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def residueClass (x : E) : residue E :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue (stalk E) ⟨x, mem_integers.2 h⟩ else 0

lemma residueCoeff_def (x : stalk E) : residueClass (x : E) = IsLocalRing.residue (stalk E) x := by
  rw [residueClass, dif_pos (mem_integers.1 x.2)]

lemma residueCoeff_add {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueClass (x + y) = residueClass x + residueClass y := by
  have := residueCoeff_def (⟨x, mem_integers.2 hx⟩ + ⟨y, mem_integers.2 hy⟩ : stalk E)
  rw [_root_.map_add, ← residueCoeff_def, ← residueCoeff_def] at this
  exact this

lemma residueCoeff_mul {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueClass (x * y) = residueClass x * residueClass y := by
  have := residueCoeff_def (⟨x, mem_integers.2 hx⟩ * ⟨y, mem_integers.2 hy⟩ : stalk E)
  rw [_root_.map_mul, ← residueCoeff_def, ← residueCoeff_def] at this
  exact this

lemma residueCoeff_neg (x : E) : residueClass (-x) = - residueClass x := by
  by_cases hx : ‖x‖ ≤ 1
  · have := residueCoeff_def (-⟨x, mem_integers.2 hx⟩ : stalk E)
    rw [map_neg, ← residueCoeff_def] at this
    exact this
  · have hx' : ¬ ‖-x‖ ≤ 1 := by rwa [norm_neg]
    simp [residueClass, hx, hx']

lemma residueCoeff_sub {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueClass (x - y) = residueClass x - residueClass y := by
  rw [sub_eq_add_neg, residueCoeff_add hx (by rwa [norm_neg]), residueCoeff_neg, sub_eq_add_neg]

lemma residueCoeff_zero : residueClass (0 : E) = 0 := by
  have := residueCoeff_def (0 : stalk E)
  rw [_root_.map_zero] at this
  exact this

lemma residueCoeff_one : residueClass (1 : E) = 1 := by
  have := residueCoeff_def (1 : stalk E)
  rw [map_one] at this
  exact this

lemma residueCoeff_eq_zero_iff {x : E} (hx : ‖x‖ ≤ 1) : residueClass x = 0 ↔ ‖x‖ < 1 := by
  have h := residue_ne_zero_iff (⟨x, mem_integers.2 hx⟩ : stalk E)
  rw [← residueCoeff_def] at h
  constructor
  · intro h0
    exact lt_of_le_of_ne hx fun h1 => h.2 h1 h0
  · intro hlt
    by_contra h0
    exact absurd (h.1 h0) (ne_of_lt hlt)

lemma residueCoeff_eq_zero_of_lt {x : E} (hx : ‖x‖ < 1) : residueClass x = 0 := (residueCoeff_eq_zero_iff hx.le).2 hx

lemma residueCoeff_of_not_le {x : E} (hx : ¬ ‖x‖ ≤ 1) : residueClass x = 0 := by simp [residueClass, hx]

lemma gaussNorm_eq_one_of_residueCoeff_ne_zero {x : E} (h : residueClass x ≠ 0) : ‖x‖ = 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · exact le_antisymm hx (not_lt.1 fun hlt => h ((residueCoeff_eq_zero_iff hx).2 hlt))
  · exact absurd (residueCoeff_of_not_le hx) h

lemma residueCoeff_congr {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residueClass x = residueClass y := by
  have := residueCoeff_eq_zero_of_lt h
  rw [residueCoeff_sub hx hy, sub_eq_zero] at this
  exact this

lemma residueCoeff_surjective (z : residue E) : ∃ x : E, ‖x‖ ≤ 1 ∧ residueClass x = z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, mem_integers.1 x.2, residueCoeff_def x⟩

lemma residueCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueClass (∑ i ∈ s, f i) = ∑ i ∈ s, residueClass (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueCoeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residueCoeff_add (hf a (Finset.mem_insert_self _ _)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      fun i hi => hf i (Finset.mem_insert_of_mem hi)

lemma residueCoeff_ne_zero {x : E} (hx : ‖x‖ = 1) : residueClass x ≠ 0 := by
  intro h
  rw [residueCoeff_eq_zero_iff hx.le] at h
  exact absurd hx (ne_of_lt h)

end

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma isIntegral_mul [DecidableEq σ] {f g : MvPowerSeries σ E} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f * g) :=
  fun I => by simpa using norm_coeff_mul_le zero_le_one zero_le_one hf hg I

def integerRing (σ : Type) (E : Type u) [NormedField E] [IsUltrametricDist E] : Subring (MvPowerSeries σ E) where
  carrier := {f | IntegralityCondition f ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f}
  mul_mem' {f g} hf hg := by classical exact ⟨isIntegral_mul hf.1 hg.1, isRestricted_mul hf.2 hg.2⟩
  one_mem' := ⟨fun I => by
      classical
      rw [coeff_one]; split_ifs <;> simp, by simpa using Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C (σ := σ) (1 : E)⟩
  add_mem' {f g} hf hg := ⟨fun I => by
      rw [_root_.map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf.1 I) (hg.1 I)),
    isRestricted_add hf.2 hg.2⟩
  zero_mem' := ⟨fun I => by simp, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_zero⟩
  neg_mem' {f} hf := ⟨fun I => by rw [map_neg, norm_neg]; exact hf.1 I, isRestricted_neg hf.2⟩

lemma mem_integralSubring {f : MvPowerSeries σ E} : f ∈ integerRing σ E ↔ IntegralityCondition f ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f := Iff.rfl

lemma C_mem_integralSubring {c : E} (hc : ‖c‖ ≤ 1) : (C c : MvPowerSeries σ E) ∈ integerRing σ E := by
  classical
  refine ⟨fun I => ?_, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C c⟩
  rw [coeff_C]
  split_ifs <;> simp [hc]

lemma X_mem_integralSubring (l : σ) : (X l : MvPowerSeries σ E) ∈ integerRing σ E := by
  classical
  refine ⟨fun I => ?_, ?_⟩
  · rw [coeff_X]
    split_ifs <;> simp
  · intro δ hδ
    apply (Set.finite_singleton (Finsupp.single l 1)).subset
    intro I hI
    simp only [Set.mem_setOf_eq, coeff_X] at hI
    by_contra h
    rw [Set.mem_singleton_iff] at h
    rw [if_neg h, norm_zero] at hI
    linarith

lemma smul_mem_integralSubring {c : E} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) :
    c • f ∈ integerRing σ E := by
  rw [smul_eq_C_mul]
  exact (integerRing σ E).mul_mem (C_mem_integralSubring hc) hf

lemma gaussNorm_le_one_of_mem {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) : supNorm f ≤ 1 :=
  supNorm_le zero_le_one hf.1

lemma mem_integralSubring_of_norm_le_one {f : MvPowerSeries σ E} (hr : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hb : supNorm f ≤ 1) : f ∈ integerRing σ E :=
  ⟨fun I => (norm_coeff_le_supNorm (isBounded_of_isRestricted hr) I).trans hb, hr⟩

lemma finite_support_reduction {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    {I : σ →₀ ℕ | residueClass (coeff I f) ≠ 0}.Finite :=
  (hf 1 one_pos).subset fun I hI => (gaussNorm_eq_one_of_residueCoeff_ne_zero hI).ge

noncomputable def reduction (f : MvPowerSeries σ E) : MvPolynomial σ (residue E) :=
  open Classical in
  if h : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f then AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun I => residueClass (coeff I f)) (finite_support_reduction h)) else 0

lemma coeff_reduction {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (I : σ →₀ ℕ) :
    (reduction f).coeff I = residueClass (coeff I f) := by
  classical
  rw [reduction, dif_pos hf]
  rfl

lemma reduction_add {f g : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) (hg : g ∈ integerRing σ E) :
    reduction (f + g) = reduction f + reduction g := by
  ext I
  rw [MvPolynomial.coeff_add_apply, coeff_reduction ((integerRing σ E).add_mem hf hg).2, coeff_reduction hf.2, coeff_reduction hg.2,
    _root_.map_add, residueCoeff_add (hf.1 I) (hg.1 I)]

lemma reduction_neg {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) : reduction (-f) = - reduction f := by
  ext I
  rw [MvPolynomial.coeff_neg, coeff_reduction ((integerRing σ E).neg_mem hf).2, coeff_reduction hf.2, map_neg, residueCoeff_neg]

lemma reduction_sub {f g : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) (hg : g ∈ integerRing σ E) :
    reduction (f - g) = reduction f - reduction g := by
  rw [sub_eq_add_neg, reduction_add hf ((integerRing σ E).neg_mem hg), reduction_neg hg, sub_eq_add_neg]

lemma reduction_mul {f g : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) (hg : g ∈ integerRing σ E) :
    reduction (f * g) = reduction f * reduction g := by
  classical
  ext I
  rw [MvPolynomial.coeff_mul, coeff_reduction ((integerRing σ E).mul_mem hf hg).2, coeff_mul,
    residueCoeff_sum _ _ fun x _ => by rw [norm_mul]; exact mul_le_one₀ (hf.1 _) (norm_nonneg _) (hg.1 _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [residueCoeff_mul (hf.1 _) (hg.1 _), coeff_reduction hf.2, coeff_reduction hg.2]

lemma reduction_C {c : E} (hc : ‖c‖ ≤ 1) : reduction (C c : MvPowerSeries σ E) = MvPolynomial.C (residueClass c) := by
  classical
  ext I
  rw [coeff_reduction (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.isRestricted_C c), MvPolynomial.coeff_C, coeff_C]
  by_cases h : I = 0
  · subst h
    simp
  · rw [if_neg h, if_neg (Ne.symm h), residueCoeff_zero]

lemma reduction_one : reduction (1 : MvPowerSeries σ E) = 1 := by
  have := reduction_C (σ := σ) (c := (1 : E)) (by simp)
  rwa [map_one, residueCoeff_one, map_one] at this

lemma reduction_zero : reduction (0 : MvPowerSeries σ E) = 0 := by
  have := reduction_C (σ := σ) (c := (0 : E)) (by simp)
  rwa [_root_.map_zero, residueCoeff_zero, _root_.map_zero] at this

lemma reduction_X (l : σ) : reduction (X l : MvPowerSeries σ E) = MvPolynomial.X l := by
  classical
  ext I
  rw [coeff_reduction (X_mem_integralSubring l).2, MvPolynomial.coeff_X, coeff_X]
  split_ifs with h1 h2 h2
  · exact residueCoeff_one
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact residueCoeff_zero

lemma reduction_smul {c : E} (hc : ‖c‖ ≤ 1) {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) :
    reduction (c • f) = MvPolynomial.C (residueClass c) * reduction f := by
  rw [smul_eq_C_mul, reduction_mul (C_mem_integralSubring hc) hf, reduction_C hc]

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ E) (hf : ∀ i ∈ s, f i ∈ integerRing σ E) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reduction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, reduction_add (hf a (Finset.mem_insert_self _ _))
      ((integerRing σ E).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma reduction_eq_zero_iff {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) : reduction f = 0 ↔ supNorm f < 1 := by
  constructor
  · intro h0
    have hlt : ∀ I, ‖coeff I f‖ < 1 := fun I => by
      have := congrArg (MvPolynomial.coeff I) h0
      rw [coeff_reduction hf.2, MvPolynomial.coeff_zero_apply] at this
      exact (residueCoeff_eq_zero_iff (hf.1 I)).1 this
    set F := (hf.2 (1 / 2) (by norm_num)).toFinset
    set t : ℝ≥0 := F.sup fun I => ‖coeff I f‖₊
    have ht : t < 1 := by
      rw [Finset.sup_lt_iff (by norm_num)]
      intro I _
      rw [← NNReal.coe_lt_coe]
      simpa using hlt I
    have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
    refine lt_of_le_of_lt (supNorm_le (le_max_of_le_right (by norm_num)) fun I => ?_)
      (max_lt ht' (by norm_num : (1 / 2 : ℝ) < 1))
    by_cases hI : I ∈ F
    · have : ‖coeff I f‖₊ ≤ t := Finset.le_sup (f := fun I => ‖coeff I f‖₊) hI
      exact le_max_of_le_left (by exact_mod_cast this)
    · have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
      exact le_max_of_le_right (not_le.1 this).le
  · intro h
    ext I
    rw [coeff_reduction hf.2, MvPolynomial.coeff_zero_apply]
    exact residueCoeff_eq_zero_of_lt ((norm_coeff_le_supNorm (isBounded_of_isRestricted hf.2) I).trans_lt h)

lemma reduction_congr {f g : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) (hg : g ∈ integerRing σ E) (h : supNorm (f - g) < 1) :
    reduction f = reduction g := by
  rw [← sub_eq_zero, ← reduction_sub hf hg, reduction_eq_zero_iff ((integerRing σ E).sub_mem hf hg)]
  exact h

noncomputable def reductionHom : integerRing σ E →+* MvPolynomial σ (residue E) where
  toFun f := reduction (f : MvPowerSeries σ E)
  map_one' := reduction_one
  map_mul' f g := reduction_mul f.2 g.2
  map_zero' := reduction_zero
  map_add' f g := reduction_add f.2 g.2

lemma reductionHom_apply (f : integerRing σ E) : reductionHom f = reduction (f : MvPowerSeries σ E) := rfl

lemma isRestricted_coe (G : MvPolynomial σ E) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (G : MvPowerSeries σ E) := by
  intro δ hδ
  apply (G.support.finite_toSet).subset
  intro I hI
  simp only [Set.mem_setOf_eq, MvPolynomial.coeff_coe] at hI
  rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
  intro h0
  rw [h0, norm_zero] at hI
  linarith

def integralPart (G : MvPolynomial σ E) : Prop := ∀ I, ‖G.coeff I‖ ≤ 1

lemma coe_mem_integralSubring {G : MvPolynomial σ E} (hG : integralPart G) : (G : MvPowerSeries σ E) ∈ integerRing σ E :=
  ⟨fun I => by rw [MvPolynomial.coeff_coe]; exact hG I, isRestricted_coe G⟩

lemma isIntegralPolynomial_map (G : MvPolynomial σ (stalk E)) : integralPart (MvPolynomial.map (stalk E).subtype G) := fun I => by
  rw [MvPolynomial.coeff_map]
  exact mem_integers.1 (G.coeff I).2

lemma reduction_coe_map (G : MvPolynomial σ (stalk E)) :
    reduction ((MvPolynomial.map (stalk E).subtype G : MvPolynomial σ E) : MvPowerSeries σ E) =
      MvPolynomial.map (IsLocalRing.residue (stalk E)) G := by
  ext I
  rw [coeff_reduction (isRestricted_coe _), MvPolynomial.coeff_coe, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact residueCoeff_def _

lemma exists_lift_valuationRing {G : MvPolynomial σ E} (hG : integralPart G) :
    ∃ G' : MvPolynomial σ (stalk E), MvPolynomial.map (stalk E).subtype G' = G := by
  have : G ∈ Set.range (MvPolynomial.map (σ := σ) (stalk E).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, mem_integers.2 (hG I)⟩, rfl⟩
  obtain ⟨G', hG'⟩ := this
  exact ⟨G', hG'⟩

lemma exists_lift (x : MvPolynomial σ (residue E)) :
    ∃ G : MvPolynomial σ (stalk E), MvPolynomial.map (IsLocalRing.residue (stalk E)) G = x :=
  MvPolynomial.map_surjective _ IsLocalRing.residue_surjective x

end

section
variable {E F : Type u} [NormedField E] [IsUltrametricDist E] [NormedField F] [IsUltrametricDist F]
  (i : E →+* F) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

noncomputable def orderIndex : stalk E →+* residue F where
  toFun x := residueClass (i x)
  map_one' := by rw [OneMemClass.coe_one, map_one, residueCoeff_one]
  map_mul' x y := by
    rw [MulMemClass.coe_mul, _root_.map_mul, residueCoeff_mul (by rw [hi]; exact mem_integers.1 x.2) (by rw [hi]; exact mem_integers.1 y.2)]
  map_zero' := by rw [ZeroMemClass.coe_zero, _root_.map_zero, residueCoeff_zero]
  map_add' x y := by
    rw [AddMemClass.coe_add, _root_.map_add, residueCoeff_add (by rw [hi]; exact mem_integers.1 x.2) (by rw [hi]; exact mem_integers.1 y.2)]

lemma ker_reduction : IsLocalRing.maximalIdeal (stalk E) ≤ RingHom.ker (orderIndex i hi) := by
  intro x hx
  rw [RingHom.mem_ker]
  have h1 : ‖(x : E)‖ ≠ 1 := fun h => hx ((isUnit_integers_iff x).2 h)
  show residueClass (i x) = 0
  exact residueCoeff_eq_zero_of_lt (by rw [hi]; exact lt_of_le_of_ne (mem_integers.1 x.2) h1)

noncomputable def residueMap : residue E →+* residue F := Ideal.Quotient.lift _ (orderIndex i hi) (ker_reduction i hi)

lemma map_residueCoeff (x : E) : residueMap i hi (residueClass x) = residueClass (i x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [residueClass, dif_pos hx]
    exact Ideal.Quotient.lift_mk _ _ _
  · rw [residueCoeff_of_not_le hx, _root_.map_zero, residueCoeff_of_not_le (by rwa [hi])]

lemma isRestricted_map {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (map i f) :=
  fun δ hδ => by simpa [coeff_map, hi] using hf δ hδ

lemma reduction_map {σ : Type} {f : MvPowerSeries σ E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) :
    reduction (map i f) = MvPolynomial.map (residueMap i hi) (reduction f) := by
  ext I
  rw [coeff_reduction (isRestricted_map i hi hf), MvPolynomial.coeff_map, coeff_reduction hf, coeff_map, map_residueCoeff]

lemma map_mem_integralSubring {σ : Type} {f : MvPowerSeries σ E} (hf : f ∈ integerRing σ E) : map i f ∈ integerRing σ F :=
  ⟨fun I => by rw [coeff_map, hi]; exact hf.1 I, isRestricted_map i hi hf.2⟩

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
