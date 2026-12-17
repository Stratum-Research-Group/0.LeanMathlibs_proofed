import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.InvariantFlags
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

noncomputable def coeffIdeal : stalk E →+* integerRing σ E :=
  (MvPowerSeries.C.comp (stalk E).subtype).codRestrict (integerRing σ E) fun c => C_mem_integralSubring (mem_integers.1 c.2)

theorem reduction_aeval {k' : ℕ} (y : Fin k' → MvPowerSeries σ E) (hy : ∀ l, y l ∈ integerRing σ E)
    (G : MvPolynomial (Fin k') (stalk E)) :
    MvPolynomial.aeval y (MvPolynomial.map (stalk E).subtype G) ∈ integerRing σ E ∧
      reduction (MvPolynomial.aeval y (MvPolynomial.map (stalk E).subtype G)) =
        MvPolynomial.aeval (fun l => reduction (y l)) (MvPolynomial.map (IsLocalRing.residue (stalk E)) G) := by
  set yI : Fin k' → integerRing σ E := fun l => ⟨y l, hy l⟩
  set e := MvPolynomial.eval₂ (coeffIdeal (σ := σ)) yI G
  have he : (e : MvPowerSeries σ E) = MvPolynomial.aeval y (MvPolynomial.map (stalk E).subtype G) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    show (integerRing σ E).subtype e = _
    rw [MvPolynomial.hom_eval₂]; rfl
  refine ⟨he ▸ e.2, ?_⟩
  rw [← he, ← reductionHom_apply, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.algebraMap_eq]
  show reduction (C (c : E)) = _
  rw [reduction_C (mem_integers.1 c.2), residueCoeff_def]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : LiftedReductionData p η n n' j m)

def residueFieldOf : Prop :=
  (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
  (∀ x, IsBounded (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x)

variable {T}

lemma residue_eta (h : K) : T.restriction ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h

variable (hR : residueFieldOf T)
include hR

noncomputable def residueAlgebra : T.KK →+ MvPowerSeries (Fin m) P :=
  AddMonoidHom.mk' T.restriction fun x y => (hR.1 x y).1

lemma residue_linearCombination {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ T.K') (v : Fin r → T.KK) :
    T.restriction (∑ s, ⟨c s, T.le₂ (hc s)⟩ * v s) = ∑ s, c s • T.restriction (v s) := by
  have := _root_.map_sum (residueAlgebra hR) (fun s => (⟨c s, T.le₂ (hc s)⟩ : T.KK) * v s) Finset.univ
  simp only [residueAlgebra, AddMonoidHom.mk'_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [(hR.1 _ _).2, hR.2.2.1 ⟨c s, T.le₂ (hc s)⟩ (hc s), smul_eq_C_mul]

lemma supNorm_linearCombination {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ T.K') (v : Fin r → T.KK) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • T.restriction (v s)) = ‖∑ s, c s * (v s : P)‖ := by
  rw [← residue_linearCombination hR c hc v, (hR.2.1 _).2.2]
  have e : ((∑ s, (⟨c s, T.le₂ (hc s)⟩ : T.KK) * v s : T.KK) : P) = ∑ s, c s * (v s : P) := by simp
  rw [← e]; rfl

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : LiftedReductionData p η n n' j m}
  {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

noncomputable def fractionFieldElement (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ∑ l, ⟨A a l, T.le₂ (hA a l)⟩ * ⟨η (h l), T.L_le (h l)⟩

lemma residue_generator (hR : residueFieldOf T) (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) :
    T.restriction (fractionFieldElement h A hA a) = T.coordinate h A a := by
  rw [fractionFieldElement, residue_linearCombination hR (A a) (hA a) (fun l => ⟨η (h l), T.L_le (h l)⟩), LiftedReductionData.coordinate]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [residue_eta]

lemma coe_generator (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) :
    (fractionFieldElement h A hA a : P) = ∑ l, A a l * η (h l) := by
  simp [fractionFieldElement]

lemma generator_isRestricted (a : Fin M) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.coordinate h A a) :=
  isRestricted_sum _ _ fun l _ => isRestricted_smul _ (T.H.restr _)

theorem generator_mem_ideal (hR : residueFieldOf T) (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) : T.coordinate h A a ∈ integerRing (Fin m) P := by
  refine mem_integralSubring_of_norm_le_one (generator_isRestricted h A a) ?_
  rw [← residue_generator h A hR hWeightFrame.mem a, (hR.2.1 _).2.2]
  show ‖(fractionFieldElement h A hWeightFrame.mem a : P)‖ ≤ 1
  rw [coe_generator]
  exact hWeightFrame.le a

lemma smul_mem {S : Set (MvPowerSeries (Fin m) P)} {c : P} (hc : c ∈ T.K')
    {v : MvPowerSeries (Fin m) P} (hv : v ∈ Submodule.span T.K' S) : c • v ∈ Submodule.span T.K' S :=
  Submodule.smul_mem _ (⟨c, hc⟩ : T.K') hv

theorem exists_mem_span (hWeightFrame : IsWeightFrame T.toReductionSetting h A) (a : Fin M) :
    T.H.ex ⟨h a, trivial⟩ ∈ Submodule.span T.K' (Set.range (T.coordinate h A)) := by
  classical
  set S := Submodule.span T.K' (Set.range (T.coordinate h A))
  have key : ∀ N, ∀ a : Fin M, (a : ℕ) = N → T.H.ex ⟨h a, trivial⟩ ∈ S := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro a ha
      have hrest : T.coordinate h A a - A a a • T.H.ex ⟨h a, trivial⟩ ∈ S := by
        rw [LiftedReductionData.coordinate, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), add_sub_cancel_left]
        refine Submodule.sum_mem _ fun l hl => ?_
        rcases lt_trichotomy l a with hla | hla | hla
        · exact smul_mem (hWeightFrame.mem a l) (ih l (ha ▸ hla) l rfl)
        · exact absurd hla (Finset.ne_of_mem_erase hl)
        · rw [hWeightFrame.tri a l hla, zero_smul]; exact Submodule.zero_mem _
      have h1 : A a a • T.H.ex ⟨h a, trivial⟩ ∈ S := by
        have := Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self a)) hrest
        rwa [sub_sub_cancel] at this
      have h2 := smul_mem (T.K'.inv_mem (hWeightFrame.mem a a)) h1
      rwa [smul_smul, inv_mul_cancel₀ (hWeightFrame.diag a).2, one_smul] at h2
  exact key _ a rfl

theorem exists_frame (hR : residueFieldOf T) (hWeightFrame : IsWeightFrame T.toReductionSetting h A) {y : MvPowerSeries (Fin m) P}
    (hy : y ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩)) (hyI : IntegralityCondition y) :
    ∃ e : Fin M → P, (∀ b, e b ∈ T.K' ∧ ‖e b‖ ≤ 1) ∧ y = ∑ b, e b • T.coordinate h A b := by
  have hle : Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ≤
      Submodule.span T.K' (Set.range (T.coordinate h A)) := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact exists_mem_span h A hWeightFrame a
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 (hle hy)
  have he' : y = ∑ b, (e b : P) • T.coordinate h A b := by rw [← he]; rfl
  refine ⟨fun b => e b, fun b => ⟨(e b).2, ?_⟩, he'⟩
  have h1 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm y ≤ 1 := supNorm_le zero_le_one hyI
  have h2 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm y = ‖∑ b, (e b : P) * ∑ l, A b l * η (h l)‖ := by
    rw [he']
    have := supNorm_linearCombination hR (fun b => (e b : P)) (fun b => (e b).2) (fractionFieldElement h A hWeightFrame.mem)
    simp only [residue_generator h A hR hWeightFrame.mem, coe_generator] at this
    exact this
  exact (hWeightFrame.orth (fun b => (e b : P)) (fun b => (e b).2) b).trans (h2 ▸ h1)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem mem_neighborhood (g : Q ≃+* Q) (hg : ∀ a, ‖g a‖ = ‖a‖) {M : ℕ} (B : Matrix (Fin M) (Fin M) Q)
    (hB : B.det ≠ 0) (hW : DimensionThree.LiesWithin B (B.map g.symm) 1) :
    (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g (B a l) = ∑ b, U a b * B b l) ∧
    (∃ U : Matrix (Fin M) (Fin M) Q, (∀ a b, ‖U a b‖ ≤ 1) ∧ ∀ a l, g.symm (B a l) = ∑ b, U a b * B b l) := by
  set N := B.map g.symm
  have hN : N.det ≠ 0 := by
    rw [show N = (g.symm : Q →+* Q).mapMatrix B from rfl, ← RingHom.map_det]
    simpa using hB
  refine ⟨⟨(B * N⁻¹).map g, fun a b => ?_, fun a l => ?_⟩, ⟨N * B⁻¹, fun a b => (hW a b).2, fun a l => ?_⟩⟩
  · rw [Matrix.map_apply, hg]; exact (hW a b).1
  · have h1 : B * N⁻¹ * N = B := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hN)
    have h2 : (B * N⁻¹ * N).map (g : Q →+* Q) = B.map (g : Q →+* Q) := by rw [h1]
    rw [Matrix.map_mul] at h2
    have h3 : N.map (g : Q →+* Q) = B := by
      ext a l; show g (g.symm (B a l)) = B a l; exact g.apply_symm_apply _
    rw [h3] at h2
    have := congrFun (congrFun h2 a) l
    rw [Matrix.mul_apply] at this
    simpa using this.symm
  · have h1 : N * B⁻¹ * B = N := Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hB)
    have := congrFun (congrFun h1 a) l
    rw [Matrix.mul_apply] at this
    rw [this]; rfl

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
