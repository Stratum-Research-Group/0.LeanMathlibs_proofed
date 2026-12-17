import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.IntegralJacobian
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def ballSet (N : Subfield P) : Subring P where
  carrier := {y | y ∈ N ∧ ‖y‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨N.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨N.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨N.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨N.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨N.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_zero : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (0 : MvPowerSeries σ P) := fun ε hε => by
  convert Set.finite_empty using 1; ext I; simp [not_le.2 hε]

lemma isRestricted_add {f g : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f + g) :=
  fun ε hε => ((hf ε hε).union (hg ε hε)).subset fun I hI => by
    simp only [Set.mem_setOf_eq, map_add] at hI
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at h
    exact absurd ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)) (not_lt.2 hI)

lemma isRestricted_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul]; exact isRestricted_zero ε hε
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine (hf (ε / ‖c‖) (div_pos hε hc')).subset fun I hI => ?_
  simp only [Set.mem_setOf_eq, map_smul, smul_eq_mul, norm_mul] at hI ⊢
  rw [div_le_iff₀ hc']; linarith

lemma isRestricted_sub_C {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (c : P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (f - C c) := by
  classical
  intro ε hε
  refine ((hf ε hε).union (Set.finite_singleton 0)).subset fun I hI => ?_
  by_cases h0 : I = 0
  · exact Or.inr h0
  · left
    have hI' : ε ≤ ‖coeff I f - coeff I (C c)‖ := hI
    rwa [coeff_C, if_neg h0, sub_zero] at hI'

lemma supNorm_lt_one {f : MvPowerSeries σ P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) : supNorm f < 1 := by
  classical
  set S := (hf (1 / 2) (by norm_num)).toFinset
  by_cases hS : S.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := S.exists_max_image (fun I => ‖coeff I f‖) hS
    refine lt_of_le_of_lt (supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (by positivity) fun I => ?_)
      (max_lt (by norm_num) (h I₀))
    by_cases hI : I ∈ S
    · exact le_max_of_le_right (hI₀ I hI)
    · have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h' => hI ((Set.Finite.mem_toFinset _).2 h')
      exact le_max_of_le_left (not_le.1 this).le
  · refine lt_of_le_of_lt (supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    have : I ∉ S := fun hI => hS ⟨I, hI⟩
    have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h' => this ((Set.Finite.mem_toFinset _).2 h')
    exact (not_le.1 this).le

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def liftIntegers (f : series m P) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : MvPowerSeries (Fin m) (stalk P) :=
  fun I => ⟨coeff I f, mem_integers.2 (hf I)⟩

lemma map_liftIntegers (f : series m P) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : MvPowerSeries.map (stalk P).subtype (liftIntegers f hf) = f := by
  ext I; rfl

lemma mem_integers_iff {f : series m P} : f ∈ integralSubring m P ↔ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f := Iff.rfl

noncomputable def liftHom : integralSubring m P →+* MvPowerSeries (Fin m) (stalk P) where
  toFun f := liftIntegers f.1 (mem_integers_iff.1 f.2)
  map_one' := by
    ext I
    show coeff I (1 : series m P) = ((coeff I (1 : MvPowerSeries (Fin m) (stalk P)) : stalk P) : P)
    rw [coeff_one, coeff_one]; split_ifs <;> rfl
  map_mul' f g := by
    ext I
    show coeff I (f.1 * g.1) = ((coeff I (liftIntegers f.1 (mem_integers_iff.1 f.2) * liftIntegers g.1 (mem_integers_iff.1 g.2)) : stalk P) : P)
    have e := (MvPowerSeries.map (stalk P).subtype).map_mul (liftIntegers f.1 (mem_integers_iff.1 f.2)) (liftIntegers g.1 (mem_integers_iff.1 g.2))
    rw [map_liftIntegers, map_liftIntegers] at e
    rw [show ((coeff I (liftIntegers f.1 (mem_integers_iff.1 f.2) * liftIntegers g.1 (mem_integers_iff.1 g.2)) : stalk P) : P) =
      coeff I (MvPowerSeries.map (stalk P).subtype (liftIntegers f.1 (mem_integers_iff.1 f.2) * liftIntegers g.1 (mem_integers_iff.1 g.2))) by rw [coeff_map]; rfl, e]
  map_zero' := by
    ext I
    show coeff I (0 : series m P) = ((coeff I (0 : MvPowerSeries (Fin m) (stalk P)) : stalk P) : P)
    simp
  map_add' f g := by
    ext I
    show coeff I (f.1 + g.1) = ((coeff I (liftIntegers f.1 (mem_integers_iff.1 f.2) + liftIntegers g.1 (mem_integers_iff.1 g.2)) : stalk P) : P)
    rw [map_add]; rfl

noncomputable def reductionHom : integralSubring m P →+* MvPowerSeries (Fin m) (residue P) :=
  (MvPowerSeries.map (IsLocalRing.residue (stalk P))).comp liftHom

lemma coeff_reductionHom (f : integralSubring m P) (I : Fin m →₀ ℕ) :
    coeff I (reductionHom f) = IsLocalRing.residue (stalk P) ⟨coeff I f.1, mem_integers.2 (f.2 I)⟩ := by
  simp only [reductionHom, RingHom.coe_comp, Function.comp_apply, coeff_map]; rfl

lemma residue_eq_zero_iff (x : stalk P) : IsLocalRing.residue (stalk P) x = 0 ↔ ‖(x : P)‖ < 1 := by
  have h1 : ‖(x : P)‖ ≤ 1 := mem_integers.1 x.2
  rw [← not_iff_not, ← ne_eq, residue_ne_zero_iff, not_lt]
  exact ⟨fun h => h.symm ▸ le_rfl, fun h => le_antisymm h1 h⟩

noncomputable abbrev constant (σ R : Type*) [CommRing R] : Subring (MvPowerSeries σ R) :=
  (C : R →+* MvPowerSeries σ R).range

lemma reductionHom_mem_constants_iff (f : integralSubring m P) :
    reductionHom f ∈ constant (Fin m) (residue P) ↔ ∀ I, I ≠ 0 → ‖coeff I f.1‖ < 1 := by
  classical
  constructor
  · rintro ⟨r, hr⟩ I hI
    have := congrArg (coeff I) hr
    rw [coeff_C, if_neg hI, coeff_reductionHom] at this
    exact (residue_eq_zero_iff _).1 this.symm
  · intro h
    refine ⟨IsLocalRing.residue (stalk P) ⟨coeff 0 f.1, mem_integers.2 (f.2 0)⟩, ?_⟩
    ext I
    rw [coeff_C, coeff_reductionHom]
    split_ifs with hI
    · subst hI; rfl
    · exact ((residue_eq_zero_iff _).2 (h I hI)).symm

end

section
variable {σ : Type*} {R : Type*} [Field R]

lemma isField_constants : IsField (constant σ R) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg (fun x : constant σ R => constantCoeff (x : MvPowerSeries σ R)) h
    simp at this⟩
  mul_comm a b := mul_comm a b
  mul_inv_cancel {a} ha := by
    obtain ⟨x, r, hr⟩ := a
    have hr0 : r ≠ 0 := by
      rintro rfl; apply ha; apply Subtype.ext; simp [← hr]
    refine ⟨⟨C r⁻¹, r⁻¹, rfl⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_one]
    rw [← hr, ← map_mul, mul_inv_cancel₀ hr0, map_one]

lemma isIntegrallyClosed_constants [IsAlgClosed R] (d : MvPowerSeries σ R) (hd : _root_.IsIntegral (constant σ R) d) :
    d ∈ constant σ R := by
  have : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  obtain ⟨q, hqm, hq⟩ := hd
  let φ : constant σ R →+* R := (constantCoeff (σ := σ) (R := R)).comp (constant σ R).subtype
  have hφ : ∀ x : constant σ R, C (φ x) = (x : MvPowerSeries σ R) := by
    rintro ⟨_, r, rfl⟩; simp [φ]
  have hint : _root_.IsIntegral R d := by
    refine ⟨q.map φ, hqm.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hq using 2
    refine RingHom.ext fun x => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact hφ x
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible R (minpoly.irreducible hint)
  obtain ⟨r, hr⟩ := minpoly.mem_range_of_degree_eq_one R d hdeg
  refine ⟨r, ?_⟩
  rw [← hr, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius
