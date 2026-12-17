import Desingularization.CompleteValuedFields.IntegralSeries
import Desingularization.LogResolution.IsometricExtensions.NormResidueField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralSeriesReduction

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def unitBallSubring (N : Subfield P) : Subring P where
  carrier := {y | y ∈ N ∧ ‖y‖ ≤ 1}
  mul_mem' {a b} ha hb := ⟨N.mul_mem ha.1 hb.1, by rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
  one_mem' := ⟨N.one_mem, by simp⟩
  add_mem' {a b} ha hb := ⟨N.add_mem ha.1 hb.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨N.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨N.neg_mem ha.1, by rw [norm_neg]; exact ha.2⟩

end

section
variable {σ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isRestricted_zero : Desingularization.NonarchimedeanAnalysis.IsRestricted (0 : MvPowerSeries σ P) := fun ε hε => by
  convert Set.finite_empty using 1; ext I; simp [not_le.2 hε]

lemma isRestricted_add {f g : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f + g) :=
  fun ε hε => ((hf ε hε).union (hg ε hε)).subset fun I hI => by
    simp only [Set.mem_setOf_eq, map_add] at hI
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at h
    exact absurd ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h.1 h.2)) (not_lt.2 hI)

lemma isRestricted_smul (c : P) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (c • f) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul]; exact isRestricted_zero ε hε
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  refine (hf (ε / ‖c‖) (div_pos hε hc')).subset fun I hI => ?_
  simp only [Set.mem_setOf_eq, map_smul, smul_eq_mul, norm_mul] at hI ⊢
  rw [div_le_iff₀ hc']; linarith

lemma isRestricted_sub_C {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (c : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (f - C c) := by
  classical
  intro ε hε
  refine ((hf ε hε).union (Set.finite_singleton 0)).subset fun I hI => ?_
  by_cases h0 : I = 0
  · exact Or.inr h0
  · left
    have hI' : ε ≤ ‖coeff I f - coeff I (C c)‖ := hI
    rwa [coeff_C, if_neg h0, sub_zero] at hI'

lemma supNorm_lt_one {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) : Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  classical
  set S := (hf (1 / 2) (by norm_num)).toFinset
  by_cases hS : S.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := S.exists_max_image (fun I => ‖coeff I f‖) hS
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (by positivity) fun I => ?_)
      (max_lt (by norm_num) (h I₀))
    by_cases hI : I ∈ S
    · exact le_max_of_le_right (hI₀ I hI)
    · have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h' => hI ((Set.Finite.mem_toFinset _).2 h')
      exact le_max_of_le_left (not_le.1 this).le
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    have : I ∉ S := fun hI => hS ⟨I, hI⟩
    have : ¬ (1 / 2 ≤ ‖coeff I f‖) := fun h' => this ((Set.Finite.mem_toFinset _).2 h')
    exact (not_le.1 this).le

end

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def liftIntegral (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun I => ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hf I)⟩

lemma map_subtype_liftIntegral (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (liftIntegral f hf) = f := by
  ext I; rfl

lemma mem_integralSeries_iff {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} : f ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m P ↔ Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f := Iff.rfl

noncomputable def integralSeriesRingHom : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m P →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) where
  toFun f := liftIntegral f.1 (mem_integralSeries_iff.1 f.2)
  map_one' := by
    ext I
    show coeff I (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = ((coeff I (1 : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)
    rw [coeff_one, coeff_one]; split_ifs <;> rfl
  map_mul' f g := by
    ext I
    show coeff I (f.1 * g.1) = ((coeff I (liftIntegral f.1 (mem_integralSeries_iff.1 f.2) * liftIntegral g.1 (mem_integralSeries_iff.1 g.2)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)
    have e := (MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype).map_mul (liftIntegral f.1 (mem_integralSeries_iff.1 f.2)) (liftIntegral g.1 (mem_integralSeries_iff.1 g.2))
    rw [map_subtype_liftIntegral, map_subtype_liftIntegral] at e
    rw [show ((coeff I (liftIntegral f.1 (mem_integralSeries_iff.1 f.2) * liftIntegral g.1 (mem_integralSeries_iff.1 g.2)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) =
      coeff I (MvPowerSeries.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype (liftIntegral f.1 (mem_integralSeries_iff.1 f.2) * liftIntegral g.1 (mem_integralSeries_iff.1 g.2))) by rw [coeff_map]; rfl, e]
  map_zero' := by
    ext I
    show coeff I (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = ((coeff I (0 : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)
    simp
  map_add' f g := by
    ext I
    show coeff I (f.1 + g.1) = ((coeff I (liftIntegral f.1 (mem_integralSeries_iff.1 f.2) + liftIntegral g.1 (mem_integralSeries_iff.1 g.2)) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)
    rw [map_add]; rfl

noncomputable def integralSeriesReduction : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m P →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  (MvPowerSeries.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))).comp integralSeriesRingHom

lemma coeff_integralSeriesReduction (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m P) (I : Fin m →₀ ℕ) :
    coeff I (integralSeriesReduction f) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) ⟨coeff I f.1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (f.2 I)⟩ := by
  simp only [integralSeriesReduction, RingHom.coe_comp, Function.comp_apply, coeff_map]; rfl

lemma residue_eq_zero_iff_norm_lt_one (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) x = 0 ↔ ‖(x : P)‖ < 1 := by
  have h1 : ‖(x : P)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2
  rw [← not_iff_not, ← ne_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one, not_lt]
  exact ⟨fun h => h.symm ▸ le_rfl, fun h => le_antisymm h1 h⟩

noncomputable abbrev constantsSubring (σ R : Type*) [CommRing R] : Subring (MvPowerSeries σ R) :=
  (C : R →+* MvPowerSeries σ R).range

lemma integralSeriesReduction_mem_constantsSubring_iff (f : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries m P) :
    integralSeriesReduction f ∈ constantsSubring (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ↔ ∀ I, I ≠ 0 → ‖coeff I f.1‖ < 1 := by
  classical
  constructor
  · rintro ⟨r, hr⟩ I hI
    have := congrArg (coeff I) hr
    rw [coeff_C, if_neg hI, coeff_integralSeriesReduction] at this
    exact (residue_eq_zero_iff_norm_lt_one _).1 this.symm
  · intro h
    refine ⟨IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) ⟨coeff 0 f.1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (f.2 0)⟩, ?_⟩
    ext I
    rw [coeff_C, coeff_integralSeriesReduction]
    split_ifs with hI
    · subst hI; rfl
    · exact ((residue_eq_zero_iff_norm_lt_one _).2 (h I hI)).symm

end

section
variable {σ : Type*} {R : Type*} [Field R]

lemma isField_constantsSubring : IsField (constantsSubring σ R) where
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg (fun x : constantsSubring σ R => constantCoeff (x : MvPowerSeries σ R)) h
    simp at this⟩
  mul_comm a b := mul_comm a b
  mul_inv_cancel {a} ha := by
    obtain ⟨x, r, hr⟩ := a
    have hr0 : r ≠ 0 := by
      rintro rfl; apply ha; apply Subtype.ext; simp [← hr]
    refine ⟨⟨C r⁻¹, r⁻¹, rfl⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_one]
    rw [← hr, ← map_mul, mul_inv_cancel₀ hr0, map_one]

lemma mem_constantsSubring_of_isIntegral [IsAlgClosed R] (d : MvPowerSeries σ R) (hd : IsIntegral (constantsSubring σ R) d) :
    d ∈ constantsSubring σ R := by
  have : IsDomain (MvPowerSeries σ R) := NoZeroDivisors.to_isDomain _
  obtain ⟨q, hqm, hq⟩ := hd
  let φ : constantsSubring σ R →+* R := (constantCoeff (σ := σ) (R := R)).comp (constantsSubring σ R).subtype
  have hφ : ∀ x : constantsSubring σ R, C (φ x) = (x : MvPowerSeries σ R) := by
    rintro ⟨_, r, rfl⟩; simp [φ]
  have hint : IsIntegral R d := by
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

end Desingularization.LogResolution.AdditivePolynomials.IntegralSeriesReduction
