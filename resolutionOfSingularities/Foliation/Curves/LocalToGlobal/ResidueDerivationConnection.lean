import Foliation.Curves.LocalToGlobal.DerivationPreservesHenselisation
import Foliation.Curves.LocalToGlobal.TowerDerivationChartExponent
import Foliation.Curves.LocalToGlobal.DerivationBasisStatement
namespace Foliation.Curves.LocalToGlobal end Foliation.Curves.LocalToGlobal

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

section Ev
variable (hS : S.IsStandard)
include hS

theorem residueEval_zero : S.residueEval 0 = 0 := by
  have h := hS.residueEval_add 0 S.strictHenselization.zero_mem 0 S.strictHenselization.zero_mem
  rw [add_zero] at h
  have h2 : S.residueEval 0 + S.residueEval 0 = S.residueEval 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem residueEval_one : S.residueEval 1 = 1 := by
  have := hS.residueEval_algebraMap 1; rwa [map_one, map_one] at this

theorem residueEval_sub {a b : E} (ha : a ∈ S.strictHenselization) (hb : b ∈ S.strictHenselization) : S.residueEval (a - b) = S.residueEval a - S.residueEval b := by
  have h := hS.residueEval_add (a - b) (S.strictHenselization.sub_mem ha hb) b hb
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem residueEval_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.strictHenselization) :
    S.residueEval (∑ i ∈ s, f i) = ∑ i ∈ s, S.residueEval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueEval_zero hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hS.residueEval_add _ (hf i (Finset.mem_insert_self _ _)) _
        (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem residueEval_pow {a : E} (ha : a ∈ S.strictHenselization) (n : ℕ) : S.residueEval (a ^ n) = S.residueEval a ^ n := by
  induction n with
  | zero => simp [residueEval_one hS]
  | succ n ih => rw [pow_succ, hS.residueEval_mul _ (pow_mem ha n) _ ha, ih, pow_succ]

theorem kummerNormalization_le_strictHenselization : S.kummerNormalization ≤ S.strictHenselization := hS.kummerNormalization_le

theorem residueEval_eq_zero_of_not_isUnit (x : S.kummerNormalization) (hx : ¬ IsUnit x) : S.residueEval x = 0 := by
  obtain ⟨hle, hloc, -⟩ := hS.strictHenselization_indEtale
  obtain ⟨inst, hmax⟩ := hS.strictHenselization_henselian
  have : IsLocalRing S.strictHenselization := inst.toIsLocalRing
  have hnu : ¬ IsUnit (Subalgebra.inclusion hle x) := fun hu => hx (hloc.map_nonunit x hu)
  exact (hmax (Subalgebra.inclusion hle x)).1 ((IsLocalRing.mem_maximalIdeal _).2 hnu)

theorem not_isUnit_of_residueEval_eq_zero (x : S.kummerNormalization) (hx : S.residueEval x = 0) : ¬ IsUnit x := by
  rintro ⟨u, rfl⟩
  have h1 : ((u : S.kummerNormalization) : E) * (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization) : E) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h2 := congrArg S.residueEval h1
  rw [hS.residueEval_mul _ (hS.kummerNormalization_le (u : S.kummerNormalization).2) _ (hS.kummerNormalization_le ((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization).2), hx,
    zero_mul, residueEval_one hS] at h2
  exact zero_ne_one h2

theorem isUnit_iff_residueEval_ne_zero (x : S.kummerNormalization) : IsUnit x ↔ S.residueEval x ≠ 0 :=
  ⟨fun hu h0 => not_isUnit_of_residueEval_eq_zero hS x h0 hu, fun h => by
    by_contra hnu; exact h (residueEval_eq_zero_of_not_isUnit hS x hnu)⟩

def regularParamsIdeal (S : StrictHenselianSetting k Ω E) : Ideal S.kummerNormalization := Ideal.span {a | ∃ i, (a : E) = S.regularParams i}

theorem mem_regularParamsIdeal_iff (x : S.kummerNormalization) : x ∈ regularParamsIdeal S ↔ S.residueEval x = 0 := by
  obtain ⟨inst, hspan, -⟩ := hS.kummerNormalization_regular
  unfold regularParamsIdeal
  rw [hspan, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_residueEval_ne_zero hS, not_not]

theorem residueEval_regularParams (i : Fin S.dim) : S.residueEval (S.regularParams i) = 0 := by
  have : (⟨S.regularParams i, hS.regularParams_mem i⟩ : S.kummerNormalization) ∈ regularParamsIdeal S := Ideal.subset_span ⟨i, rfl⟩
  exact (mem_regularParamsIdeal_iff hS _).1 this

theorem inv_mem_kummerNormalization {x : E} (hx : x ∈ S.kummerNormalization) (h : S.residueEval x ≠ 0) : x⁻¹ ∈ S.kummerNormalization := by
  obtain ⟨u, hu⟩ := (isUnit_iff_residueEval_ne_zero hS ⟨x, hx⟩).2 h
  have h1 : x * (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization) : E) = 1 := by
    have := congrArg Subtype.val u.mul_inv; rw [hu] at this; exact this
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact (((u⁻¹ : S.kummerNormalizationˣ) : S.kummerNormalization)).2

theorem localRing_subset_functionField : (S.localRing : Set E) ⊆ S.functionField := by
  intro z hz
  rw [hS.localRing_eq] at hz
  obtain ⟨a, b, -, rfl⟩ := hz
  exact S.functionField.div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)

theorem localRing_le_kummerNormalization : S.localRing ≤ S.kummerNormalization := by
  intro h hh
  have hm : h ∈ (S.kummerNormalization : Set E) := by
    rw [hS.kummerNormalization_eq]
    refine ⟨?_, ?_⟩
    · exact IntermediateField.algebraMap_mem _ (⟨h, localRing_subset_functionField hS hh⟩ : S.functionField)
    · exact isIntegral_algebraMap (x := (⟨h, hh⟩ : S.localRing))
  exact hm

theorem residueCoordLift_mem_localRing_and_inv_mem (p : S.CoordIndex) : S.residueCoordLift p ∈ S.localRing ∧ (S.residueCoordLift p)⁻¹ ∈ S.localRing := by
  obtain ⟨a, b, ha, hb, he⟩ := hS.residueCoordLift_fraction p
  have hO : ∀ z : E, (∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)) → z ∈ S.localRing := by
    intro z hz
    have : z ∈ (S.localRing : Set E) := by rw [hS.localRing_eq]; exact hz
    exact this
  refine ⟨hO _ ⟨a, b, hb, he⟩, hO _ ⟨b, a, ha, ?_⟩⟩
  rw [he, inv_div]

theorem residueEval_residueCoordLift (p : S.CoordIndex) : S.residueEval (S.residueCoordLift p) = S.residueCoord p := by
  rw [hS.residueEval_eq_residueMap _ (residueCoordLift_mem_localRing_and_inv_mem hS p).1, hS.residueMap_residueCoordLift]

theorem residueCoordLift_ne_zero (p : S.CoordIndex) (hp : S.residueCoord p ≠ 0) : S.residueCoordLift p ≠ 0 := by
  intro h0
  apply hp
  rw [← residueEval_residueCoordLift hS p, h0, residueEval_zero hS]

theorem derivCoordCoeff_mem_kummerNormalization (p : S.CoordIndex) : S.derivCoordCoeff p ∈ S.kummerNormalization := by
  have hB := localRing_le_kummerNormalization hS (residueCoordLift_mem_localRing_and_inv_mem hS p).1
  rcases p with i | j | q
  · show S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i ∈ S.kummerNormalization
    rw [div_eq_mul_inv]
    exact S.kummerNormalization.mul_mem (hS.normalizedDerivation_mem _ hB) (localRing_le_kummerNormalization hS (residueCoordLift_mem_localRing_and_inv_mem hS (.inl i)).2)
  · exact hS.normalizedDerivation_mem _ hB
  · exact hS.normalizedDerivation_mem _ hB

end Ev

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

noncomputable def residueDerivationDefect (S : StrictHenselianSetting k Ω E) (h : E) : Ω := S.residueEval (S.normalizedDerivation h) - derivationToFun S.residueDerivation (S.residueEval h)

theorem _root_.Foliation.Curves.LocalToGlobal.coe_toAlgClosureInCompletion_of_mem {K : IntermediateField k Ω} {a : Ω} (ha : a ∈ algClosureInCompletion K) : ((toAlgClosureInCompletion K a : algClosureInCompletion K) : Ω) = a := by
  unfold toAlgClosureInCompletion; rw [dif_pos ha]

theorem towerField_le_relAlgClosure_residueCoord (hS : S.IsStandard) :
    ∀ j, S.extendedTower.stageField S.frame j ≤ relAlgClosure (IntermediateField.adjoin k (Set.range S.residueCoord)) := by
  intro j
  induction j with
  | zero =>
    show relAlgClosure (frameField S.frame) ≤ _
    apply relAlgClosure_mono
    unfold frameField
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨.inr (.inl j), rfl⟩
  | succ j ih =>
    by_cases h : j < S.extendedTower.numBlocks
    · rw [S.extendedTower.L_succ_of_lt S.frame h]
      apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      refine Set.union_subset ih ?_
      rintro _ ⟨t, rfl⟩
      exact le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ ⟨.inr (.inr ⟨⟨j, h⟩, t⟩), rfl⟩)
    · rw [S.extendedTower.L_succ_of_not_lt S.frame h]; exact ih

section PartA
variable (hS : S.IsStandard)
include hS

theorem residueEval_mem_Ka {h : E} (hh : h ∈ S.kummerNormalization) : S.residueEval h ∈ algClosureInCompletion S.residueField := le_relAlgClosure _ (hS.residueEval_mem_residueField h hh)

theorem residueDerivationDefect_add {a b : E} (ha : a ∈ S.kummerNormalization) (hb : b ∈ S.kummerNormalization) : residueDerivationDefect S (a + b) = residueDerivationDefect S a + residueDerivationDefect S b := by
  unfold residueDerivationDefect
  rw [map_add, hS.residueEval_add _ (hS.kummerNormalization_le (hS.normalizedDerivation_mem a ha)) _ (hS.kummerNormalization_le (hS.normalizedDerivation_mem b hb)),
    hS.residueEval_add _ (hS.kummerNormalization_le ha) _ (hS.kummerNormalization_le hb), derivationToFun_add_of_mem _ (residueEval_mem_Ka hS ha) (residueEval_mem_Ka hS hb)]
  ring

theorem residueDerivationDefect_mul {a b : E} (ha : a ∈ S.kummerNormalization) (hb : b ∈ S.kummerNormalization) :
    residueDerivationDefect S (a * b) = S.residueEval a * residueDerivationDefect S b + S.residueEval b * residueDerivationDefect S a := by
  have hA := hS.kummerNormalization_le ha
  have hB := hS.kummerNormalization_le hb
  have hdA := hS.kummerNormalization_le (hS.normalizedDerivation_mem a ha)
  have hdB := hS.kummerNormalization_le (hS.normalizedDerivation_mem b hb)
  unfold residueDerivationDefect
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hS.residueEval_add _ (S.strictHenselization.mul_mem hA hdB) _ (S.strictHenselization.mul_mem hB hdA),
    hS.residueEval_mul _ hA _ hdB, hS.residueEval_mul _ hB _ hdA, hS.residueEval_mul _ hA _ hB, derivationToFun_mul_of_mem _ (residueEval_mem_Ka hS ha) (residueEval_mem_Ka hS hb)]
  ring

theorem residueDerivationDefect_zero : residueDerivationDefect S 0 = 0 := by
  have h := residueDerivationDefect_add hS S.kummerNormalization.zero_mem S.kummerNormalization.zero_mem
  rw [add_zero] at h
  have h2 : residueDerivationDefect S 0 + residueDerivationDefect S 0 = residueDerivationDefect S 0 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem residueDerivationDefect_one : residueDerivationDefect S 1 = 0 := by
  have h := residueDerivationDefect_mul hS S.kummerNormalization.one_mem S.kummerNormalization.one_mem
  rw [mul_one, residueEval_one hS, one_mul] at h
  have h2 : residueDerivationDefect S 1 + residueDerivationDefect S 1 = residueDerivationDefect S 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

theorem residueDerivationDefect_pow {a : E} (ha : a ∈ S.kummerNormalization) (n : ℕ) :
    residueDerivationDefect S (a ^ n) = n * S.residueEval a ^ (n - 1) * residueDerivationDefect S a := by
  induction n with
  | zero => simp [residueDerivationDefect_one hS]
  | succ n ih =>
    rw [pow_succ, residueDerivationDefect_mul hS (pow_mem ha n) ha, ih, residueEval_pow hS (hS.kummerNormalization_le ha)]
    rcases n with _ | n
    · simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      push_cast
      ring

theorem residueDerivationDefect_sum {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, f i ∈ S.kummerNormalization) :
    residueDerivationDefect S (∑ i ∈ s, f i) = ∑ i ∈ s, residueDerivationDefect S (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueDerivationDefect_zero hS]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      residueDerivationDefect_add hS (hf i (Finset.mem_insert_self _ _)) (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem residueDerivationDefect_regularParams (hB : S.NoNonzeroParamResidue) (i : Fin S.dim) : residueDerivationDefect S (S.regularParams i) = 0 := by
  unfold residueDerivationDefect
  rw [residueEval_regularParams hS i, derivationToFun_eq_apply _ (algClosureInCompletion S.residueField).zero_mem]
  have h0 : (⟨0, (algClosureInCompletion S.residueField).zero_mem⟩ : algClosureInCompletion S.residueField) = 0 := rfl
  rw [h0, map_zero, ZeroMemClass.coe_zero, sub_zero]
  by_cases hi : (i : ℕ) < S.numRoots
  · obtain ⟨g, hg, he⟩ := hS.normalizedDerivation_logarithmic i hi
    rw [he, hS.residueEval_mul _ (hS.kummerNormalization_le (hS.regularParams_mem i)) _ (hS.kummerNormalization_le hg), residueEval_regularParams hS i, zero_mul]
  · have : S.derivParamResidue i = 0 := by
      by_contra hne
      exact hB ⟨i, not_lt.1 hi, hne⟩
    exact this

theorem residueDerivationDefect_eq_zero_of_mem_regularParamsIdeal (hB : S.NoNonzeroParamResidue) : ∀ x : S.kummerNormalization, x ∈ regularParamsIdeal S → residueDerivationDefect S x = 0 := by
  intro x hx
  unfold regularParamsIdeal at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi⟩ := hy
    rw [hi]; exact residueDerivationDefect_regularParams hS hB i
  | zero => exact residueDerivationDefect_zero hS
  | add y z _ _ hy hz =>
    show residueDerivationDefect S ((y : E) + (z : E)) = 0
    rw [residueDerivationDefect_add hS y.2 z.2, hy, hz, add_zero]
  | smul r y hy ih =>
    show residueDerivationDefect S ((r : E) * (y : E)) = 0
    rw [residueDerivationDefect_mul hS r.2 y.2, ih, (mem_regularParamsIdeal_iff hS y).1 hy]
    ring

theorem derivationToFun_residueDerivation_residueCoord (hTau : ∀ p, S.IsCoordDerivation p (S.coordDerivation p)) (p' : S.CoordIndex) :
    derivationToFun S.residueDerivation (S.residueCoord p') = S.residueEval (S.derivCoordCoeff p') * (if p'.isLeft then S.residueCoord p' else 1) := by
  rw [derivationToFun_eq_apply _ (residueCoord_mem_Ka hS p')]
  unfold StrictHenselianSetting.residueDerivation
  rw [Local.Derivations.derivation_finset_sum_apply]
  push_cast
  simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
  rw [Finset.sum_eq_single p']
  · rw [hTau p' p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl, if_pos rfl, coe_toAlgClosureInCompletion_of_mem (residueEval_mem_Ka hS (derivCoordCoeff_mem_kummerNormalization hS p'))]
  · intro p _ hp
    rw [hTau p p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl, if_neg hp]; simp
  · simp

theorem residueDerivationDefect_residueCoordLift (hTau : ∀ p, S.IsCoordDerivation p (S.coordDerivation p)) (p : S.CoordIndex) : residueDerivationDefect S (S.residueCoordLift p) = 0 := by
  unfold residueDerivationDefect
  rw [residueEval_residueCoordLift hS p, derivationToFun_residueDerivation_residueCoord hS hTau p]
  rcases p with i | j | q
  · have hne : S.residueCoordLift (.inl i) ≠ 0 := residueCoordLift_ne_zero hS _ ((ChartDerivationExponent.isMonomialFrame_Fr hS).valueCoord_ne_zero i)
    have hfp : S.normalizedDerivation (S.residueCoordLift (.inl i)) = S.derivCoordCoeff (.inl i) * S.residueCoordLift (.inl i) := by
      show S.normalizedDerivation (S.monomialCoordLift i) = S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i * S.monomialCoordLift i
      have hne' : S.monomialCoordLift i ≠ 0 := hne
      rw [div_mul_cancel₀ _ hne']
    rw [hfp, hS.residueEval_mul _ (hS.kummerNormalization_le (derivCoordCoeff_mem_kummerNormalization hS _)) _ (hS.kummerNormalization_le (localRing_le_kummerNormalization hS (residueCoordLift_mem_localRing_and_inv_mem hS _).1)),
      residueEval_residueCoordLift hS]
    simp
  · show S.residueEval (S.derivCoordCoeff (.inr (.inl j))) - _ = 0
    simp
  · show S.residueEval (S.derivCoordCoeff (.inr (.inr q))) - _ = 0
    simp

end PartA

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

def defectKernelResidueField (hS : S.IsStandard) : IntermediateField k Ω where
  carrier := {c | ∃ b ∈ S.kummerNormalization, S.residueEval b = c ∧ residueDerivationDefect S b = 0}
  mul_mem' := by
    rintro _ _ ⟨b1, hb1, rfl, hd1⟩ ⟨b2, hb2, rfl, hd2⟩
    refine ⟨b1 * b2, S.kummerNormalization.mul_mem hb1 hb2, hS.residueEval_mul _ (hS.kummerNormalization_le hb1) _ (hS.kummerNormalization_le hb2), ?_⟩
    rw [residueDerivationDefect_mul hS hb1 hb2, hd1, hd2]; ring
  add_mem' := by
    rintro _ _ ⟨b1, hb1, rfl, hd1⟩ ⟨b2, hb2, rfl, hd2⟩
    refine ⟨b1 + b2, S.kummerNormalization.add_mem hb1 hb2, hS.residueEval_add _ (hS.kummerNormalization_le hb1) _ (hS.kummerNormalization_le hb2), ?_⟩
    rw [residueDerivationDefect_add hS hb1 hb2, hd1, hd2, add_zero]
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap k E c, S.kummerNormalization.algebraMap_mem c, hS.residueEval_algebraMap c, ?_⟩
    unfold residueDerivationDefect
    rw [Derivation.map_algebraMap, residueEval_zero hS, hS.residueEval_algebraMap c, derivationToFun_eq_apply _ ((algClosureInCompletion S.residueField).algebraMap_mem c)]
    have : (⟨algebraMap k Ω c, (algClosureInCompletion S.residueField).algebraMap_mem c⟩ : algClosureInCompletion S.residueField) = algebraMap k (algClosureInCompletion S.residueField) c := rfl
    rw [this, Derivation.map_algebraMap]; simp
  inv_mem' := by
    rintro _ ⟨b, hb, rfl, hd⟩
    by_cases hc : S.residueEval b = 0
    · refine ⟨0, S.kummerNormalization.zero_mem, ?_, residueDerivationDefect_zero hS⟩
      rw [hc, inv_zero, residueEval_zero hS]
    · have hbi := inv_mem_kummerNormalization hS hb hc
      have hb0 : b ≠ 0 := fun h0 => hc (by rw [h0, residueEval_zero hS])
      have h1 : S.residueEval b * S.residueEval b⁻¹ = 1 := by
        rw [← hS.residueEval_mul _ (hS.kummerNormalization_le hb) _ (hS.kummerNormalization_le hbi), mul_inv_cancel₀ hb0, residueEval_one hS]
      refine ⟨b⁻¹, hbi, (eq_inv_of_mul_eq_one_right h1), ?_⟩
      have h2 := residueDerivationDefect_mul hS hb hbi
      rw [mul_inv_cancel₀ hb0, residueDerivationDefect_one hS, hd, mul_zero, add_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left hc

theorem residueEval_normalizedDerivation (hS : S.IsStandard) (hTau : ∀ p, S.IsCoordDerivation p (S.coordDerivation p)) (hB : S.NoNonzeroParamResidue) :
    ∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = derivationToFun S.residueDerivation (S.residueEval h) := by
  have : CharZero k := hS.charZero
  set F0 : IntermediateField k Ω := IntermediateField.adjoin k (Set.range S.residueCoord) with hF0
  have : CharZero F0 := charZero_of_injective_algebraMap (algebraMap k F0).injective
  have hF01 : F0 ≤ defectKernelResidueField hS := by
    rw [hF0, IntermediateField.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    exact ⟨S.residueCoordLift p, localRing_le_kummerNormalization hS (residueCoordLift_mem_localRing_and_inv_mem hS p).1, residueEval_residueCoordLift hS p, residueDerivationDefect_residueCoordLift hS hTau p⟩
  intro h hh
  suffices hD : residueDerivationDefect S h = 0 by unfold residueDerivationDefect at hD; exact sub_eq_zero.1 hD
  have haJ : S.residueEval h ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := by rw [towerTop_eq_Ka hS]; exact residueEval_mem_Ka hS hh
  have ha : S.residueEval h ∈ relAlgClosure F0 := towerField_le_relAlgClosure_residueCoord hS S.extendedTower.numBlocks haJ
  have hint : IsIntegral F0 (S.residueEval h) := (mem_relAlgClosure_iff F0 _).1 ha
  set P := minpoly F0 (S.residueEval h) with hP
  set Q : Polynomial Ω := P.map (algebraMap F0 Ω) with hQ
  have hQ0 : Q.eval (S.residueEval h) = 0 := by rw [hQ, Polynomial.eval_map_algebraMap, hP, minpoly.aeval]
  have hQd : Q.derivative.eval (S.residueEval h) ≠ 0 := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval F0 _)
  have hcoef : ∀ i, ∃ b, b ∈ S.kummerNormalization ∧ S.residueEval b = Q.coeff i ∧ residueDerivationDefect S b = 0 := by
    intro i
    rw [hQ, Polynomial.coeff_map]
    exact hF01 (P.coeff i).2
  choose b hb using hcoef
  set N := Q.natDegree + 1
  set H : E := ∑ i ∈ Finset.range N, b i * h ^ i with hH
  have hmem : ∀ i ∈ Finset.range N, b i * h ^ i ∈ S.kummerNormalization := fun i _ =>
    S.kummerNormalization.mul_mem (hb i).1 (pow_mem hh i)
  have hHm : H ∈ S.kummerNormalization := sum_mem hmem
  have hevH : S.residueEval H = 0 := by
    rw [hH, residueEval_sum hS _ _ (fun i hi => hS.kummerNormalization_le (hmem i hi))]
    rw [← hQ0, Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hS.residueEval_mul _ (hS.kummerNormalization_le (hb i).1) _ (hS.kummerNormalization_le (pow_mem hh i)), (hb i).2.1,
      residueEval_pow hS (hS.kummerNormalization_le hh)]
  have hDH : residueDerivationDefect S H = Q.derivative.eval (S.residueEval h) * residueDerivationDefect S h := by
    rw [hH, residueDerivationDefect_sum hS _ _ hmem, Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [residueDerivationDefect_mul hS (hb i).1 (pow_mem hh i), (hb i).2.2, mul_zero, add_zero, residueDerivationDefect_pow hS hh, (hb i).2.1]
    ring
  have hH0 : residueDerivationDefect S H = 0 := residueDerivationDefect_eq_zero_of_mem_regularParamsIdeal hS hB ⟨H, hHm⟩ ((mem_regularParamsIdeal_iff hS _).2 hevH)
  rw [hDH] at hH0
  exact (mul_eq_zero.1 hH0).resolve_left hQd

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent HenselisationDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem one_mem_coefficientField (hS : S.IsStandard) : (1 : E) ∈ S.liftFieldAlgClosure := ⟨S.strictHenselization.one_mem, isAlgebraic_one⟩

theorem zero_mem_coefficientField : (0 : E) ∈ S.liftFieldAlgClosure := ⟨S.strictHenselization.zero_mem, isAlgebraic_zero⟩

theorem residueEvalInv_spec {a : Ω} (h : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a) : S.residueEvalInv a ∈ S.liftFieldAlgClosure ∧ S.residueEval (S.residueEvalInv a) = a := by
  unfold residueEvalInv; rw [dif_pos h]; exact h.choose_spec

theorem residueEvalInv_residueEval (hinj : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b) {b : E} (hb : b ∈ S.liftFieldAlgClosure) :
    S.residueEvalInv (S.residueEval b) = b := by
  obtain ⟨h1, h2⟩ := residueEvalInv_spec (S := S) ⟨b, hb, rfl⟩
  exact hinj _ h1 _ hb h2

theorem scaledParam_zero (hS : S.IsStandard) (hinj : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b) (j : Fin S.dim) :
    S.scaledParam (fun _ => 0) j = S.regularParams j := by
  unfold scaledParam liftedMonomial
  rw [Local.Derivations.xpow_zero (ChartDerivationExponent.isMonomialFrame_Fr hS)]
  have : S.residueEvalInv 1 = 1 := by
    have := residueEvalInv_residueEval hinj (one_mem_coefficientField hS); rwa [residueEval_one hS] at this
  rw [this, div_one]

theorem residueEval_derivParamExpansionBlock (hS : S.IsStandard) {Ch : ExpansionChoices S} (hCh : Ch.IsValid) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
    (hB : S.NoNonzeroParamResidue) : ∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) → S.residueEval (Ch.derivParamExpansionBlock l l') = S.connectionMatrix l l' := by
  intro l l' hl hl'
  have hinj : ∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b := hL1.2.2.2.2.1
  have hHens := hL1.2.2.2.2.2.2.2
  have hM : ∀ i : Fin S.dim, (fun _ : Fin S.dim => (0 : ℝ)) i ∈ divisibleValueGroup S.residueField := fun _ => zero_mem _
  obtain ⟨θ, hθF, hθω⟩ := (hDer.2.1 _ hM).2.1 l'
  have hθn : ∀ j, θ (S.regularParams j) = if l' = j then 1 else 0 := fun j => by
    rw [← scaledParam_zero hS hinj j]; exact hθω j
  have hθF0 : ∀ f ∈ S.liftFieldAlgClosure, θ f = 0 := by
    intro f hf
    obtain ⟨h1, h2⟩ := hθF f hf
    refine hinj _ h1 _ zero_mem_coefficientField ?_
    rw [h2, ChartDerivationExponent.derivationToFun_zero_derivation, residueEval_zero hS]
  have hOsh : ∀ {x : E}, x ∈ S.kummerNormalization → x ∈ S.strictHenselization := fun hx => hS.kummerNormalization_le hx
  have hn : ∀ j, S.regularParams j ∈ S.strictHenselization := fun j => hOsh (hS.regularParams_mem j)
  have hadj : Algebra.adjoin k S.coefficientFieldAndParams ≤ S.strictHenselization := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨j, rfl⟩)
    · exact hx.1
    · exact hn j
  have hθA : ∀ s ∈ Algebra.adjoin k S.coefficientFieldAndParams, θ s ∈ S.strictHenselization := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨j, rfl⟩
      · rw [hθF0 x hx]; exact S.strictHenselization.zero_mem
      · rw [hθn j]; split_ifs
        · exact S.strictHenselization.one_mem
        · exact S.strictHenselization.zero_mem
    | algebraMap r => rw [Derivation.map_algebraMap]; exact S.strictHenselization.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.strictHenselization.add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact S.strictHenselization.add_mem (S.strictHenselization.mul_mem (hadj hx') hy) (S.strictHenselization.mul_mem (hadj hy') hx)
  have hθO : ∀ x ∈ S.strictHenselization, θ x ∈ S.strictHenselization := derivation_mem_of_isHenselizationAt hHens θ hθA

  have Ladd : ∀ x ∈ S.strictHenselization, ∀ y ∈ S.strictHenselization, S.residueEval (θ (x + y)) = S.residueEval (θ x) + S.residueEval (θ y) := by
    intro x hx y hy; rw [map_add, hS.residueEval_add _ (hθO x hx) _ (hθO y hy)]
  have Lsum : ∀ (ι : Type) (s : Finset ι) (f : ι → E), (∀ i ∈ s, f i ∈ S.strictHenselization) →
      S.residueEval (θ (∑ i ∈ s, f i)) = ∑ i ∈ s, S.residueEval (θ (f i)) := by
    intro ι s f hf
    rw [map_sum, residueEval_sum hS _ _ (fun i hi => hθO _ (hf i hi))]
  have Lite : ∀ (c : Prop) [Decidable c] (x : E), S.residueEval (θ (if c then x else 0)) = if c then S.residueEval (θ x) else 0 := by
    intro c _ x; split_ifs
    · rfl
    · rw [map_zero, residueEval_zero hS]
  have Ln : ∀ (i : Fin S.dim) (v : E), v ∈ S.strictHenselization → S.residueEval (θ (S.regularParams i * v)) = if l' = i then S.residueEval v else 0 := by
    intro i v hv
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hθn i,
      hS.residueEval_add _ (S.strictHenselization.mul_mem (hn i) (hθO v hv)) _ (S.strictHenselization.mul_mem hv (by split_ifs <;> simp)),
      hS.residueEval_mul _ (hn i) _ (hθO v hv), residueEval_regularParams hS i, zero_mul, zero_add]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero, residueEval_zero hS]
  have Lnn : ∀ (i j : Fin S.dim) (v : E), v ∈ S.strictHenselization → S.residueEval (θ (S.regularParams i * S.regularParams j * v)) = 0 := by
    intro i j v hv
    rw [mul_assoc, Ln i _ (S.strictHenselization.mul_mem (hn j) hv), hS.residueEval_mul _ (hn j) _ hv, residueEval_regularParams hS j, zero_mul]
    split_ifs <;> rfl
  have hmemite : ∀ (c : Prop) [Decidable c] (x : E), x ∈ S.strictHenselization → (if c then x else 0) ∈ S.strictHenselization := by
    intro c _ x hx; split_ifs
    · exact hx
    · exact S.strictHenselization.zero_mem
  obtain ⟨cfp, ca, celi, celll, cB⟩ := hCh.coeffs_mem

  have hE0 : S.derivParamResidue l = 0 := by
    by_contra hne; exact hB ⟨l, hl, hne⟩
  have hupE : S.residueEvalInv (S.derivParamResidue l) ∈ S.liftFieldAlgClosure := by
    rw [hE0]; exact (residueEvalInv_spec (S := S) ⟨0, zero_mem_coefficientField, residueEval_zero hS⟩).1
  have hexp := hCh.derivParam_expansion l hl
  have h1 : S.residueEval (θ (S.derivParam l)) = S.residueEval (Ch.derivParamExpansionBlock l l') := by
    have m1 : ∀ m : Fin S.dim, m ∈ Finset.univ → (if S.numRoots ≤ (m : ℕ) then Ch.derivParamExpansionBlock l m * S.regularParams m else 0) ∈ S.strictHenselization :=
      fun m _ => hmemite _ _ (S.strictHenselization.mul_mem (cB l m).1 (hn m))
    have m2 : ∀ i : Fin S.dim, i ∈ Finset.univ → (if (i : ℕ) < S.numRoots then S.regularParams i * Ch.derivParamExpansionLinear l i else 0) ∈ S.strictHenselization :=
      fun i _ => hmemite _ _ (S.strictHenselization.mul_mem (hn i) (celi l i))
    have m3 : ∀ m : Fin S.dim, m ∈ Finset.univ → (∑ m' : Fin S.dim, if S.numRoots ≤ (m : ℕ) ∧ S.numRoots ≤ (m' : ℕ) then
        S.regularParams m * S.regularParams m' * Ch.derivParamExpansionQuadratic l m m' else 0) ∈ S.strictHenselization :=
      fun m _ => sum_mem fun m' _ => hmemite _ _ (S.strictHenselization.mul_mem (S.strictHenselization.mul_mem (hn m) (hn m')) (celll l m m'))
    rw [hexp, Ladd _ (S.strictHenselization.add_mem (S.strictHenselization.add_mem hupE.1 (sum_mem m1)) (sum_mem m2)) _ (sum_mem m3),
      Ladd _ (S.strictHenselization.add_mem hupE.1 (sum_mem m1)) _ (sum_mem m2), Ladd _ hupE.1 _ (sum_mem m1),
      hθF0 _ hupE, residueEval_zero hS, Lsum _ _ _ m1, Lsum _ _ _ m2, Lsum _ _ _ m3]
    have e2 : ∑ i : Fin S.dim, S.residueEval (θ (if (i : ℕ) < S.numRoots then S.regularParams i * Ch.derivParamExpansionLinear l i else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Lite, Ln i _ (celi l i)]
      split_ifs with h1 h2
      · exact absurd (h2 ▸ hl') (not_le.2 h1)
      · rfl
      · rfl
    have e3 : ∑ m : Fin S.dim, S.residueEval (θ (∑ m' : Fin S.dim, if S.numRoots ≤ (m : ℕ) ∧ S.numRoots ≤ (m' : ℕ) then
        S.regularParams m * S.regularParams m' * Ch.derivParamExpansionQuadratic l m m' else 0)) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [Lsum _ _ _ (fun m' _ => hmemite _ _ (S.strictHenselization.mul_mem (S.strictHenselization.mul_mem (hn m) (hn m')) (celll l m m')))]
      refine Finset.sum_eq_zero fun m' _ => ?_
      rw [Lite, Lnn m m' _ (celll l m m')]; simp
    rw [e2, e3, zero_add, add_zero, add_zero]
    have e1 : ∀ m : Fin S.dim, S.residueEval (θ (if S.numRoots ≤ (m : ℕ) then Ch.derivParamExpansionBlock l m * S.regularParams m else 0)) =
        if m = l' then S.residueEval (Ch.derivParamExpansionBlock l l') else 0 := by
      intro m
      rw [Lite, mul_comm, Ln m _ (cB l m).1]
      by_cases hm : m = l'
      · subst hm; simp [hl']
      · have : ¬ l' = m := fun h => hm h.symm
        simp [this, hm]
    simp only [e1]
    rw [Finset.sum_ite_eq']; simp

  obtain ⟨b, hb, g, h, hg, hh, hel⟩ := hS.derivParam_expansion_connectionMatrix hB l hl
  have h2 : S.residueEval (θ (S.derivParam l)) = S.connectionMatrix l l' := by
    have m1 : ∀ m : Fin S.dim, m ∈ Finset.univ → (if S.numRoots ≤ (m : ℕ) then b m * S.regularParams m else 0) ∈ S.strictHenselization :=
      fun m _ => hmemite _ _ (S.strictHenselization.mul_mem (hOsh (hb m).1) (hn m))
    have m2 : ∀ i : Fin S.dim, i ∈ Finset.univ → (if (i : ℕ) < S.numRoots then S.regularParams i * g i else 0) ∈ S.strictHenselization :=
      fun i _ => hmemite _ _ (S.strictHenselization.mul_mem (hn i) (hOsh (hg i)))
    have m3 : ∀ i : Fin S.dim, i ∈ Finset.univ → (∑ j : Fin S.dim, S.regularParams i * S.regularParams j * h i j) ∈ S.strictHenselization :=
      fun i _ => sum_mem fun j _ => S.strictHenselization.mul_mem (S.strictHenselization.mul_mem (hn i) (hn j)) (hOsh (hh i j))
    rw [hel, Ladd _ (S.strictHenselization.add_mem (sum_mem m1) (sum_mem m2)) _ (sum_mem m3),
      Ladd _ (sum_mem m1) _ (sum_mem m2), Lsum _ _ _ m1, Lsum _ _ _ m2, Lsum _ _ _ m3]
    have e2 : ∑ i : Fin S.dim, S.residueEval (θ (if (i : ℕ) < S.numRoots then S.regularParams i * g i else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Lite, Ln i _ (hOsh (hg i))]
      split_ifs with h1 h2
      · exact absurd (h2 ▸ hl') (not_le.2 h1)
      · rfl
      · rfl
    have e3 : ∑ i : Fin S.dim, S.residueEval (θ (∑ j : Fin S.dim, S.regularParams i * S.regularParams j * h i j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Lsum _ _ _ (fun j _ => S.strictHenselization.mul_mem (S.strictHenselization.mul_mem (hn i) (hn j)) (hOsh (hh i j)))]
      exact Finset.sum_eq_zero fun j _ => Lnn i j _ (hOsh (hh i j))
    rw [e2, e3, add_zero, add_zero]
    have e1 : ∀ m : Fin S.dim, S.residueEval (θ (if S.numRoots ≤ (m : ℕ) then b m * S.regularParams m else 0)) =
        if m = l' then S.connectionMatrix l l' else 0 := by
      intro m
      rw [Lite, mul_comm, Ln m _ (hOsh (hb m).1)]
      by_cases hm : m = l'
      · subst hm; simp [hl', (hb m).2]
      · have : ¬ l' = m := fun h => hm h.symm
        simp [this, hm]
    simp only [e1]
    rw [Finset.sum_ite_eq']; simp
  rw [← h1, h2]

end StrictHenselianSetting

open StrictHenselianSetting in

theorem residueDerivationExtension_of_dualDerivationsExist (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hCh : Ch.IsValid) (hL1 : CoefficientFieldLifts S)
    (hDer : DualDerivationsExist S) : ResidueDerivationExtension S Ch :=
  fun hB => ⟨StrictHenselianSetting.residueEval_normalizedDerivation hS hDer.1 hB, StrictHenselianSetting.residueEval_derivParamExpansionBlock hS hCh hL1 hDer hB⟩

end Foliation.Curves.LocalToGlobal
